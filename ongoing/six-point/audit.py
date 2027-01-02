"""Build the Lean extension modules and check their joint module in a temporary directory."""

import os
from pathlib import Path
import re
import runpy
import subprocess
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


def main():
    os.chdir(PROJECT)
    sources = {p.stem: p.read_text(encoding="utf-8") for p in HERE.glob("*.lean")}
    if set(sources) != set(MODULES):
        raise ValueError(f"unlisted or missing modules: {set(sources) ^ set(MODULES)}")
    mathlib = sorted({m for src in sources.values()
                      for m in re.findall(r"^import (Mathlib\.\S+)", src, re.M)})
    subprocess.run(["lake", "build", "WeightProof", *mathlib], check=True)
    with tempfile.TemporaryDirectory() as work:
        out = Path(work).resolve()
        os.environ["LEAN_PATH"] = os.pathsep.join([str(out)] + (
            [os.environ["LEAN_PATH"]] if os.getenv("LEAN_PATH") else []))

        def build(src):
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                            f"--root={src.parent}", "-o", str(out / (src.stem+".olean")),
                            str(src)], check=True)

        imports, names = [], []
        for module in MODULES:
            src = HERE / (module + ".lean")
            source = sources[module]
            ns, = re.findall(r"^namespace (\S+)", source, re.M)
            expected = [ns+"."+s for s in re.findall(r"^theorem (\w+)", source, re.M)]
            printed = [s if "." in s else ns+"."+s
                       for s in re.findall(r"^#print axioms (\S+)", source, re.M)]
            if expected != printed:
                raise ValueError(f"{module} theorem list mismatch")
            build(src)
            imports.append(f"import {module}\n")
            names.extend(printed)
        if len(set(names)) != ENDPOINTS or len(names) != ENDPOINTS:
            raise ValueError(f"expected {ENDPOINTS} distinct theorems")
        joint = out / "SixPointAudit.lean"
        joint.write_text("".join(imports), encoding="utf-8")
        build(joint)
        check_export = runpy.run_path(str(CHECKER))["export"]
        check_batches(check_export, out, joint.stem, names)


if __name__ == "__main__":
    main()
