"""Compile every six-point extension in a fresh directory and check all joint exports.

Requires the pinned Lake project plus leanexport, nanoda_bin and
leanchecker-paranoid. The optional report directory must be new.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1] / "projects" / "lean-k-theory"
CHECKER = HERE.parent / "finite-enlargement" / "lean" / "check_enlargement.py"


MODULES = (
    "Descent", "Patterns", "Tensor", "Cone", "Progression",
    "Coset", "Elimination", "SmallBudget", "Four", "Threshold",
    "Abelian", "Growth", "Residue", "Closed", "Approximation",
    "PatternTransfer", "WitnessTransfer", "Restriction", "Compact", "Specialize",
    "Equivalence", "KernelPrism", "WedgeKernel", "Scalar", "Range",
    "Simultaneous", "Pencil", "PencilWitness", "RankDrop", "StablePencil",
    "Degenerate", "Diagonal", "Components", "Sharp", "TwoCycle",
    "FaceCount", "Retraction", "ThreeCycle", "TopLayer", "GoodPairs",
    "Torus", "WedgeOverlap", "Overlap", "DualOverlap", "Gauge",
    "ImageRange", "RepeatedExterior", "Singleton", "ExteriorCut", "ZeroExterior",
    "MixedFaces", "Relabel", "WitnessRange", "Fresh", "FreshCircuits",
    "CosetColors", "BiColors", "Avoid", "OddFace", "LowTarget",
    "EvenFaces", "PureCut", "FullFaces", "Fourteen", "HighSources",
    "Seven", "Fifteen", "Harmonic", "LowBlock", "Relay",
    "PureFace", "Orbit", "PrivateFace", "OrbitPair", "OrbitTail",
    "PaddedOverlap", "Stages", "StableBounds", "SubgroupLayers", "Thirteen",
    "Survivors", "FullCircuits",
    "AnchorSets", "AnchorFlow", "AnchorDifference", "AnchorTarget",
    "AnchorDiagonal", "AnchorCarrier", "AnchorCore", "AnchorPanels",
    "AnchorPeel", "AnchorRatios", "AnchorOrbit", "AnchorRidges",
    "AnchorGap", "AnchorShort", "AnchorCount", "AnchorBudget",
    "AnchorExterior", "AnchorTop", "AnchorClean", "AnchorBoth",
    "AnchorSupport", "AnchorCircuits", "AnchorTransport", "AnchorLinks",
    "AnchorCharts", "AnchorGauges", "AnchorPaths", "AnchorComponent",
    "AnchorSplit", "AnchorDetection", "AnchorDying", "LoopCircuits",
    "AnchorCocycle", "AnchorStraighten", "AnchorNull", "AnchorTransfer",
    "AnchorVirtual", "GridBasic", "GridSign", "GridDifferential",
    "GridCone", "GridFront", "GridBack", "GridRetract",
    "GridBoundary", "GridSection", "GridSplit", "GridDetect",
    "GridReduced", "GridPower", "GridTwist", "TorusIndex",
    "TorusCompare", "TorusEntries", "TorusWeight", "TorusSubgroup",
    "TorusImage", "TorusExclude", "TorusCircuits", "TorusVirtual",
    "ShearCoinvariants", "ShearOperator", "ShearExtend", "ShearDescent",
    "ShearEquality", "ShearRing", "ShearBlock", "FlagCut",
    "FlagBlocks", "FlagCover", "GridCross", "GridGenerate",
    "PolarSpace", "PolarCross", "PolarPermute", "PolarDouble",
    "PolarReduced", "PolarLaws", "PolarBands", "PolarSpectrum",
    "PolarProject", "PolarCharacter", "PolarAdams", "PolarWeight",
    "PolarTensor", "PolarWedge", "PolarBiadd", "PolarIdentity",
    "PolarExternal", "PolarProduct", "PolarMultiply", "PolarObstruction",
    "PolarLeibniz", "PolarTest", "PolarCircuits", "FibreMean",
    "FibreChain", "FibreLift", "FibreCover", "PolarBlock",
    "PolarBuild", "PolarMinimal", "PolarRoot", "PolarTwist",
    "PolarSpecial", "PolarRootLaw", "PolarLambda", "PolarFinite",
    "PolarWidth", "OneFilter", "OneOperations", "OneTarget",
    "OneIntegral", "OneRank", "OneSource", "SingleCircuits",
    "FrameFaces", "FrameVertical", "FrameDesign", "FrameRows",
    "FrameMean", "FrameHorizontal", "FrameOrbit", "FrameDegree",
    "FrameDescent", "FrameSurjection", "FrameExtend", "FrameInject",
    "FrameVectors", "FrameAvoid", "FrameBasis", "FrameFixers",
    "FrameAction", "FrameAxes", "FrameProjection", "FrameExchange",
    "FrameStability", "FramePadding", "FrameMarginal", "FramePrimitive",
    "FrameEndpoint", "FixedCircuits", "OneShort", "OneFixed",
    "SingleRanks", "ExactBounds", "ExactResidue", "NewtonCopies",
    "NewtonDegree", "NewtonDifference", "NewtonInput", "NewtonPolynomial",
    "NewtonUnpad", "NewtonDual", "NewtonPad", "NewtonWeights",
    "NewtonOutput", "NewtonCircuit", "RankSigns", "RankAverage",
    "RankDifferences", "RankLadder", "RankPrism", "RankCube",
    "RankGeneral", "RankTop", "RankScale", "RankSides",
    "RankReflection", "RankTorus", "RankSpan", "RankSymbol",
    "RankCircuit", "PaintEval", "PaintPalette", "PaintRead",
    "PaintTrace", "PaintFree", "PaintBasis", "PaintTest",
    "PaintScalar", "PaintRecover", "PaintExact", "PaintRank",
    "PaintDual", "PaintRelation", "PaintCircuits", "PaintSingle",
    "RayTransport", "RayOrbit", "RayPair", "RayAscent",
    "RayLines", "RayMarks", "RayCoordinates", "RayBase",
    "RayDiagonal", "RayTriple", "RayTest", "RayRepeat",
    "RayEvaluation", "RayProjective", "RayLists", "RayFilling",
    "RayCircuits", "GridInverse", "PlaneRelative", "PlaneSymmetry",
    "PlaneBegin", "PlaneOrbits", "PlaneTriangle", "PlaneErase",
    "PlaneShear", "PlaneMarks", "PlaneBase", "PlaneLevi",
    "PlanePairs", "PlaneSwap", "PlaneScale", "PlaneLine",
    "PlaneCollinear", "PlaneTriple", "PlaneFour", "PlaneLadder",
    "PlaneIntersection", "PlaneSample", "PlaneFive", "PlanePalette",
    "PlaneConclusion", "PlaneSpan", "PlaneHodge", "PlaneRank",
    "PlaneCircuits", "TwoMixed", "TwoPower", "TwoDiagonal",
    "TwoPure", "TwoChain", "TwoCircuits", "FieldSource",
    "FieldProblem", "FieldCircuit", "FieldClosure", "FieldSquare",
    "FieldCopies", "FieldNewton", "FieldFinite", "TwinField",
    "TwinTransfer", "TwinPair", "TwinSeparate", "TwinRecognition",
    "TwinUniversal", "TwinIndependent", "TwinTensor", "TwinSwap",
    "TwinOdd", "TwinCircuits", "SpreadAvoid", "SpreadSteps",
    "SpreadCode", "SpreadSelect", "SpreadFamily", "SpreadRows",
    "SpreadRelation", "SpreadClosed", "SpreadRank", "PassBox",
    "PassCone", "PassSolve", "PassRelative", "PassSpread",
    "PassMiddle", "PassBand", "PassScale", "PassClimb",
    "PassSeed", "PassSource", "PassFinish", "PassQuotient",
    "PassUnit", "PassLine", "PassAccount", "PassRead",
    "PassProduct", "PassLocally", "SlotPair", "SlotSwap",
    "SlotJoin", "SlotCopies", "SlotCut", "SlotFinite",
    "SlotGrow", "SlotRegular", "SlotGroup", "SlotLane",
    "SlotMobile", "SlotAction", "SlotProject", "SlotSpectrum",
    "SlotIndex", "PoleFraction", "PoleSymbol", "PoleEntry",
    "PoleMatrix", "PoleSpecial", "PoleSplit", "PoleBlock",
    "PoleGamma", "PoleFaces", "PoleShift", "PoleShiftValues",
    "PoleConstant", "PoleDiagonal", "PoleConjugate", "PolePair",
    "PoleDivision", "PoleShiftMark", "PoleTrace", "PoleBound",
    "PoleRestrict", "PoleCoordinates", "PoleReflection", "PoleDetect",
    "PoleCross", "PoleMarginal", "PoleProduct", "PoleInjection",
    "PoleEdge", "EdgeLine", "EdgeCorrect", "EdgeMixed",
    "EdgeSurjection", "EdgeTests", "EdgeExchange", "CoinFractions",
    "CoinMean", "CoinMerge", "CoinDifferential", "CoinMarks",
    "CoinCone", "CoinIntegral", "CoinList", "CoinPair",
    "CoinGroup", "CoinDefect", "CoinBottom", "CoinClimb",
    "CoinBar", "RibbonForms", "RibbonRoute", "RibbonLaw",
    "RibbonClimb", "Catalogue", "CatalogueSlot", "CatalogueSlice",
    "CatalogueStrip", "CatalogueCompose", "CatalogueBand", "BasesSigned",
    "BasesBlocks", "BasesOrbit", "BasesSpace", "BasesSum",
    "BasesMonoid", "BasesLists", "BasesPresent", "BasesDelete",
    "BasesSystem", "BasesEval", "BasesOperations", "BasesMixed",
    "BasesAverage", "BasesMean", "BasesGear", "BasesGearStage",
    "BasesTail", "BasesAssemble", "BasesLift", "BasesNormalize",
    "BasesCorrection", "BasesPrism", "BasesPrismEval", "BasesSeed",
    "BasesEnd", "BasesOrdinary", "BasesEvaluate", "BasesPairing",
    "BasesDual", "ConfigWords", "ConfigForm", "ConfigBoundary",
    "ConfigChain", "ConfigStable", "ConfigPair", "ConfigComparison",
    "ConfigSign", "ConfigSquare", "ConfigOperation", "ConfigHomology",
    "ConfigK", "HornIndex", "HornExchange", "HornCorrection",
    "HornMoore", "HornFraction", "HornClear", "HornFaces",
    "HornWitness", "HornTerminal", "HornPair", "HornDefect",
    "HornEquivalence", "HornLast", "HornOrbit", "HornReverse",
    "HornCriterion", "HornMatrices", "HornPolynomial", "HornSelect",
    "HornSheets", "HornCover", "HornRead", "HornShifts",
    "HornSubgroup", "HornSurvivor", "HornFlag", "HornRelax",
    "HornRoutes", "CofactorIdentity", "CofactorSpan", "CofactorAction",
    "CofactorCover", "CofactorModule", "CofactorFinite", "CofactorFaces",
    "HornColours", "HornFiniteRank", "ConstantDensity", "ConstantLifts",
    "ConstantMinimal", "ConstantSimple", "ConstantAxes", "ConstantCoordinates",
    "ConstantExtraction", "ConstantPeel", "ConstantChange", "ConstantSymbols",
    "ConstantDecomposition", "ConstantTest", "HornConstants", "HornLarge",
    "SheetMatch", "SheetPrism", "SheetPairs", "SheetAverage",
    "SheetPrimitive", "SheetOrigin", "SheetSigned", "SheetLeibniz",
    "SheetBuilt", "HornReduced", "HornFrontier", "CofactorTransversal",
    "CofactorSchreier", "CofactorReach", "CofactorIndex", "CofactorNormal",
    "CofactorPreimage", "CofactorCost", "CoefficientSpace", "CoefficientOps",
    "CoefficientCorner", "CoefficientBuild", "CoefficientDescend", "CoefficientCover",
    "CoefficientObstruction", "HornUnbounded", "HornGrowth", "TraceWords",
    "TracePlateau", "TraceGrowth", "TracePairing", "TraceWindow",
    "TraceFull", "TracePeel", "TraceRoots", "TraceBlocks",
    "TraceEigen", "TraceCriterion", "TraceIntegral", "HornAlphabet",
    "HornSpectrum", "HornField", "TraceSupport", "HornEigenWord",
    "CofactorTransport", "CofactorShift", "CofactorArrows", "CofactorDeterminants",
    "CofactorBoth", "HornAllFaces", "HornWhole", "CoefficientDouble",
    "HornAllRanks", "OrderedPeaks", "OrderedCoordinates", "OrderedSigns",
    "OrderedFilling", "RatioSource", "RatioMoves", "RatioSupport",
    "SegreBlock", "TrilogCoordinates", "TrilogResidue", "TrilogPoles",
    "TrilogOrderCases", "TrilogMinimum", "TrilogIdentity", "TrilogQuotient",
    "TrilogPentagons", "TrilogLogarithms", "TrilogCharacters", "TrilogCohomology",
    "TrilogLine", "JetCost", "JetProduct", "JetFields",
    "JetPrime", "JetCofinal", "JetModels", "JetDenominator",
    "JetOpen", "JetUnit", "JetFinite", "JetPowers",
    "JetTest", "JetExclusion", "JetFiniteTests", "JetContraction",
    "JetLogBound", "IncidenceLayer", "IncidenceTaylor", "IncidenceLift",
    "IncidenceChart", "IncidenceOpen", "IncidenceTest", "WordPaths",
    "WordCube", "WordFaces", "WordCone", "WordBridge",
    "WordNeutral", "WordPerturb", "WordFiltration", "WordTrace",
    "WordClass", "WordBoundary", "WordReach", "WordFinite",
    "WordMixed", "WordSwitch", "WordFlag", "WordConjugacy",
)
ENDPOINTS = 3379


def check_batches(export, out, module, names):
    """Bound the command line on Windows. The same joint module is used throughout."""
    batches, current, size = [], [], 0
    for name in names:
        cost = len(name.encode("utf-16-le")) // 2 + 1
        if cost > 26000:
            raise ValueError(f"theorem name too long for export: {name}")
        if size + cost > 26000:
            batches.append(current)
            current, size = [], 0
        current.append(name)
        size += cost
    if current:
        batches.append(current)
    if not batches or [name for batch in batches for name in batch] != names:
        raise ValueError("invalid export partition")
    for i, batch in enumerate(batches, 1):
        print(f"Checking batch {i}/{len(batches)}", flush=True)
        export(out, module, batch)
    print(f"Checked all {len(names)} theorems across {len(batches)} exports", flush=True)


def inventory():
    files = {p.stem: p for p in HERE.glob("*.lean")}
    if set(files) != set(MODULES) or len(set(MODULES)) != len(MODULES):
        raise ValueError(f"unlisted, repeated or missing modules: {set(files) ^ set(MODULES)}")
    deps, queries, digests, mathlib = {}, {}, [], set()
    for module in MODULES:
        path = files[module]
        data = path.read_bytes()
        source = data.decode("utf-8")
        rel = path.relative_to(HERE.parents[1]).as_posix()
        digests.append(f"{hashlib.sha256(data).hexdigest()}  {rel}\n")
        imports = set(re.findall(r"^import (\S+)", source, re.M))
        mathlib.update(m for m in imports if m.startswith("Mathlib."))
        local = imports & files.keys()
        if local - deps.keys():
            raise ValueError(f"{module} imports later modules: {sorted(local - deps.keys())}")
        deps[module] = local
        ns, = re.findall(r"^namespace (\S+)", source, re.M)
        expected = [ns+"."+s for s in re.findall(r"^theorem (\w+)", source, re.M)]
        printed = [s if "." in s else ns+"."+s
                   for s in re.findall(r"^#print axioms (\S+)", source, re.M)]
        if expected != printed:
            raise ValueError(f"{module} theorem list mismatch")
        queries[module] = printed
    names = [name for group in queries.values() for name in group]
    if len(set(names)) != ENDPOINTS or len(names) != ENDPOINTS:
        raise ValueError(f"expected {ENDPOINTS} distinct theorems")
    return deps, queries, "".join(digests), sorted(mathlib)


def build(src, out, expected):
    cmd = ["lean", "-j2", "-DwarningAsError=true", f"--root={src.parent}",
           "-o", str(out / (src.stem + ".olean")), str(src)]
    result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = result.stdout.decode("utf-8", errors="replace").strip()
    if result.returncode:
        print(output, flush=True)
        result.check_returncode()
    # Do not let a missing, repeated or unexpected compiler report go unnoticed.
    lines = output.splitlines()
    if len(lines) != len(expected) or any(
        not line.startswith(f"'{name}' ") for line, name in zip(lines, expected)
    ):
        raise ValueError(f"{src.name} unexpected axiom output:\n{output}")
    return "\n".join(lines)


def compile_all(out, deps, queries, jobs):
    # Only start a module once all its local imports have compiled successfully.
    pending = dict(deps)
    running, done = {}, {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            for module in list(pending):
                if len(running) >= jobs:
                    break
                if pending[module] <= done.keys():
                    del pending[module]
                    src = HERE / (module + ".lean")
                    running[pool.submit(build, src, out, queries[module])] = module
            if not running:
                raise ValueError(f"cyclic module dependencies: {list(pending)}")
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                module = running.pop(future)
                done[module] = future.result()
                print(f"[{len(done)}/{len(MODULES)}] {module}", flush=True)
    # Completion order varies with scheduling. Export and report order never do.
    return "\n\n".join(f"{m}.lean\n{done[m]}" for m in MODULES) + "\n"


def audit(out, jobs, reports):
    for program in ("lean", "leanexport", "nanoda_bin", "leanchecker-paranoid"):
        if not shutil.which(program):
            raise SystemExit(f"Missing {program} in the Lake environment")
    deps, queries, digests, _ = inventory()
    names = [name for group in queries.values() for name in group]
    os.environ["LEAN_PATH"] = os.pathsep.join([str(out), os.environ["LEAN_PATH"]])
    axioms = compile_all(out, deps, queries, jobs)
    if reports:
        for filename, text in (("axioms.txt", axioms), ("sources.sha256", digests)):
            with (reports / filename).open("xb") as file:
                file.write(text.encode("utf-8"))
    else:
        print(axioms, flush=True)
    joint = out / "SixPointAudit.lean"
    joint.write_text("".join(f"import {m}\n" for m in MODULES), encoding="utf-8")
    build(joint, out, [])
    export = runpy.run_path(str(CHECKER))["export"]
    check_batches(lambda *args: export(*args, in_lake_env=True), out, joint.stem, names)
    if inventory()[2] != digests:
        raise ValueError("Lean sources changed during the audit")
    print("Joint audit complete", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, metavar="N",
                        help="independent Lean tasks to run concurrently (default 1)")
    parser.add_argument("--reports", type=Path, metavar="DIR",
                        help="keep lean.log, axioms.txt and sources.sha256 in a new directory")
    parser.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error("--jobs must be positive")
    reports = options.reports.resolve() if options.reports else None
    os.chdir(PROJECT)
    if options.inside_lake:
        with tempfile.TemporaryDirectory() as work:
            audit(Path(work).resolve(), options.jobs, reports)
        return
    if reports:
        if reports.exists():
            parser.error(f"choose a new report directory, {reports} already exists")
        reports.mkdir(parents=True)
    mathlib = inventory()[3]
    subprocess.run(["lake", "build", "WeightProof", *mathlib], check=True)
    # Enter the pinned Lake environment once for all compilers and both checkers.
    command = ["lake", "env", sys.executable, "-X", "utf8", "-IB",
               str(Path(__file__).resolve()), "--inside-lake", "--jobs", str(options.jobs)]
    if not reports:
        subprocess.run(command, check=True)
        return
    with (reports / "lean.log").open("xb") as log, subprocess.Popen(
        [*command, "--reports", str(reports)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    ) as run:
        for line in run.stdout:
            log.write(line.replace(b"\r\n", b"\n"))
            log.flush()
            print(line.decode("utf-8", errors="replace").rstrip(), flush=True)
        if run.wait():
            raise SystemExit(f"Joint audit failed. See {reports / 'lean.log'}")
    print(f"Reports saved in {reports}")


if __name__ == "__main__":
    main()
