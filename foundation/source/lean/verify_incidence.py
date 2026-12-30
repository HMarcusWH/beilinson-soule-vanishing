"""Check all named project theorems with Lean's paranoid checker and Nanoda.

Run from lean/ after lake build (both default targets):
  python -IB verify_incidence.py OUT
OUT must be a scratch directory outside this checkout. Only Lean 4.35.0's
own checker and export binaries are used. Nanoda's output includes the
statements to make a missing or misnamed export observable.
"""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

names = {
    "Cube": ["closed_boundary", "fill", "fill_punctured", "fill_fresh", "reduce_chain"],
    "Signed": ["signed_exact", "unique"],
    "Rectangle.Test": ["split", "annihilate"],
    "Rectangle": ["cone"],
    "Projective.Edges": ["balanced", "reorder"],
    "Projective.Operators": ["fill"],
    "Affine.Scalar": ["trades"],
    "Affine.Position": ["total", "generate"],
    "Marked": ["sharp_exact", "control", "solution", "no_top_rows"],
    "Cuts": ["lower", "sharp"],
    "Panels.Held": ["decision"],
    "Panels.Omitted": ["decision"],
    "Interchange": ["rectangle", "skew_mul"],
    "Restricted.Times4": ["decision"],
    "Restricted.Times8": ["decision"],
    "FullRows": ["twice", "even", "no_unit"],
    "Star": ["fill", "closed_of_realizes"],
    "Completion": ["exists_totals", "total_sum", "adjacent", "complementary", "complete"],
    "Pentad": ["agree", "unique"],
    "Gluing.Diagram": ["same_residue", "all_iff", "correct", "separate"],
    "Ruling.Grid": ["two_equations", "choose_primitive", "residue", "lift"],
    "RulingLinks": ["exactOne", "exactTwo"],
    "RulingLinks.Schlaefli": ["fillEdge", "fill"],
    "Reflection": ["retained_flip", "one_centre", "three_centres", "faces", "closed", "formula"],
    "CornerPanels.Full": ["decision"],
    "CornerPanels.Dimension": ["decision"],
    "CornerPanels.Drop0": ["decision"],
    "CornerPanels.Drop1": ["decision"],
    "CornerPanels.Drop2": ["decision"],
    "BarWeights": ["sum_cut", "piece", "tensor_bound", "misses", "moments", "polynomial"],
    "WordTests": ["plateau", "spans", "cutoff", "matrix_test"],
    "Trapezoid": ["equal_height", "ratio", "cube_odd", "edge_moment", "quartic",
                  "numer_scale", "q_scale", "involution", "level", "rescale"],
    "PathCone": ["extended", "doubled_involutive", "cancel", "fill", "rotate", "defect"],
    "FreeDiagonal": ["pair_recover", "recover_pair", "natural", "functorial", "on_constant", "on_horizontal"],
    "TorusTest": ["eval_line", "bound", "grid", "polarization", "quad"],
    "Regularity": ["stable", "iter_mul", "remove", "regular"],
    "VirtualShift": ["winding"],
    "VirtualShift.TwoStep": ["lift", "closed", "pull", "exact_iff", "detects", "covers"],
    "Bar.Pivot": ["small", "shorter", "last", "eight"],
    "LastPage": ["two", "outgoing", "incoming", "below"],
    "LastPage.Pages": ["image", "unique", "right", "left", "first_exact", "middle_exact", "last_exact"],
    "OrbitTensor": ["fixed", "visit_pure", "recover", "later", "independent", "dimension",
                    "avg_fixed", "avg_of_fixed", "descend", "sign_pair", "sign_injective"],
    "Angle": ["wholeOrbit", "finitePeriods", "interpolate", "integrate", "symmetrize", "splitting", "primitive4"],
    "Circuit": ["incidence", "form", "torsion", "read", "exact_iff", "exact_of_two"],
    "Circuit.Chains": ["fill_twice", "fill", "pairing", "classify", "boundary_iff",
                       "sharp", "realize", "fill_orbit"],
    "Unshuffle": ["output", "natural", "adams", "machine", "finite", "one", "many", "prism",
                  "gram", "letters", "low", "high", "clifford"],
    "Blocks": ["count", "collision", "cancel", "bound", "vanishes", "truncated"],
    "Spin": ["anticom", "law", "gram", "basisLetters", "weight"],
    "Hankel": ["shift", "realize", "flat", "all_laws", "criterion", "bounded", "sharp", "minimal", "finite_test", "reaches", "cone"],
    "Spectra": ["identity", "replace_nonempty", "one", "scalar"],
    "Six": ["read", "balance", "lift", "ambiguity", "pair_formula", "polarized", "equation", "three_pairs", "Moves.swap1", "Moves.swap3", "reconstruct", "projective_triangle", "pencil_moment", "pencil_closed", "rational_baer", "SymCocycle.integrate_odd", "Halves.solve_odd", "Halves.normalize_diameters", "Halves.residual", "Halves.remaining"],
    "Farey": ["sub_sq", "no_return", "terminal", "boundary", "Window.pivot", "finite_fit", "fit", "normalize", "Mob.cr_act", "quad_ok", "IsFour.delta", "IsFive.sub", "Closed.adjust", "IsFive.symmetries", "five_terms", "delta_fixed", "normalize_projective",
        "Mob.prod_act", "to_projectivities", "from_projectivities", "generate"],
    "Overlap": ["slices", "Inside.annihilate", "split", "tetra", "four", "section_on_range", "invariant_section", "average",
        "frames", "mass", "few", "excess", "slow"],
    "Coordinate": ["Symbol.cell", "Symbol.partial_step", "Symbol.normalize", "Symbol.boundaries",
        "distribute", "expansion", "adjust", "power_change", "product", "each_prefix", "direct_sum",
        "deep", "DS.expand", "DS.mixed", "DS.total", "DS.positive", "Faces.product_ideal",
        "Faces.glue", "Faces.coboundary", "Faces.separate", "Faces.split", "prism"],
    "Cover": ["Pairs.sum_zero", "Triples.cycle", "Partition.vertices", "Partition.edges",
        "sections", "Pairs.lift", "Triples.lift", "axes_basis", "Data.to_flow", "Data.from_flow",
        "Data.reconstruct", "Data.triangles", "Data.single", "Data.all_iff", "coloring"],
    "Depth": ["Pairing.split_identity", "Pairing.two", "Pairing.line", "Pairing.four",
        "Places.ready", "Places.four", "Pairing.pack", "move", "transfer"],
    "Fresh": ["Chart.finite_poles", "Chart.regular", "Chart.difference", "Chart.separate", "Chart.cross",
        "Chart.solve", "Chart.interpolate", "Chart.three", "Chart.finite_bad", "Chart.line_ev",
        "Chart.good_point", "simultaneous", "fresh"],
    "Web": ["moments", "mixed", "detect", "threshold", "critical", "canonical", "reduce", "adjust", "normal",
        "flip_zero", "flip_regular", "flip_involutive", "recover_field", "flip_inj", "recover",
        "cancelXY", "liftDegree", "cancelPower", "affineSlope", "commonChange",
        "chooseSlot", "quadratic", "chartImage", "chartUnit"],
    "Projective.Families": ["scalarConst", "scalarSub", "diagonal", "entries", "upper",
        "lower", "scalarMul", "assemble", "separate", "isolate", "block"],
    "Projective.Sphere": ["expand", "derivative", "sum_tests", "boundary", "normalize"],
    "Cover.LocalMap": ["pairs", "cycle", "triples", "filled", "reflect"],
    "Cover.Data": ["retracted"],
    "Pencil": ["shortest", "survives", "necessary", "sharp", "reads", "minimum", "residual"],
    "Cover.Saturated": ["pair", "correct", "reflect", "shrink", "project"],
    "Moving": ["dd4", "dd5", "replaceOne", "replaceBoundary", "bypass", "two_hubs",
        "star_error", "six_star", "six_triangles", "exact4", "exact5", "transport", "collect",
        "obstruction", "descent", "closedMoves_eq", "minimal", "two_alt", "fixed_iff_two",
        "generators_iff", "terminal_fixed", "terminal_generators", "terminal_universal",
        "localized", "many_anchors", "common_anchor", "fixed_average", "interface", "flip_interface",
        "D3_D4", "join3_mod", "odd3_lift", "relations_eq", "rows_eq", "common_iff_split",
        "common_terminal", "common_fixed", "projective_common", "projective_terminal", "projective_all"],
    "Plane": ["ten_gradient", "restore", "jump_ten", "degree_growth", "two_rulings",
              "one_earlier", "forest", "correct", "five_moves", "local_change"],
    "Plane.Atlas": ["stage_solved", "integrate", "closed"],
    "Plane.Values": ["collapsed", "projected"],
    "Plane.Diagram": ["cycle", "tests", "ascend", "descend"],
    "Plane.Diagram.Change": ["natural", "relative_iff", "detect"],
    "Plane.Node": ["origin", "descends", "axes", "compose"],
    "Plane.Stabilizing": ["pointwise", "same_image", "transitive", "adjust", "regular_node"],
    "Plane.Moment.Panel": ["diagonal", "cross", "pair", "weighted", "left_clear", "right_clear", "three"],
    "Plane.Differences": ["projection", "Third.integrate", "characterize"],
    "Plane.Deletions": ["fixed_primitive", "exact_at", "enlarged"],
    "Names.Action": ["bounded", "span_small", "six", "simultaneous"],
    "PathTurns": ["signs", "parity", "winding"],
    "CyclicCuts": ["move", "derivative"],
    "Bar.Sides": ["closed"],
    "Bar.Wreath": ["transfer_d", "transfer_trans", "transfer_coin"],
    "Bar.Matching": ["finite_fix", "fill_pool", "corrected_cycle", "transferred_cycle",
                     "finite_face", "finite_correction", "compare", "one_simplex"],
    "Bar.Moore": ["balanced", "match_faces", "pair_input"],
    "Growth": ["word_motion", "plateau_of_slow", "linear_of_overlaps", "virtually_cyclic"],
    "Faces": ["stabilizers", "covering"],
    "Bar.Colors": ["pack_ok", "hom_d", "hom_deg", "solves_hom"],
    "Bar.Lines": ["arc_d", "arc_add", "arc_trans"],
    "Bar": ["make_frames", "common", "sparse", "ratios_cycle", "templates",
            "uniform_common", "uniform", "select_solve", "selected", "square_selector",
            "one_relative_simplex"],
}
endpoints = ["BeilinsonSoule."+m+"."+a for m, aa in names.items() for a in aa]


def inventory():
    """Match each source theorem to the compiler's fully qualified name."""
    lib = Path(".lake/build/lib/lean")
    files = sorted(Path(".").glob("*.lean")) + sorted(Path("BeilinsonSoule").rglob("*.lean"))
    files += sorted(Path("..").glob("campaign*/*.lean"))
    imports, rows = {}, {}
    for src in files:
        module = src.stem
        if src.parent.name not in ("", "campaign4", "campaign5", "campaign6"):
            module = src.parent.name + "." + src.stem
        ix = lib / (module.replace(".", "/") + ".ilean")
        data = json.loads(ix.read_text(encoding="utf-8"))
        if data["module"] != module or module in imports:
            raise ValueError(f"Bad or repeated module {module}")
        imports[module] = {m[0] for m in data["directImports"]}
        lines = src.read_text(encoding="utf-8").splitlines()
        # The declarations map can omit an otherwise unused public theorem.
        # The references map still records its definition site in Lean 4.35.
        defs = {n: p[-4:] for n, p in data["decls"].items()}
        for raw, ref in data["references"].items():
            if ref.get("definition"):
                c = json.loads(raw).get("c", {})
                if c.get("m") == module:
                    defs[c["n"]] = ref["definition"][:4]
        found = set()
        for name, (i, j, h, t) in defs.items():
            if not re.search(r"\b(?:theorem|lemma)\s*$", lines[i][:j]):
                continue
            if (i != h or not name.endswith("." + lines[i][j:t]) or
                    name in rows or i in found):
                raise ValueError(f"Check theorem at {src}:{i+1} ({name})")
            found.add(i)
            filename = src.as_posix()
            filename = filename[3:] if filename.startswith("../") else "lean/" + filename
            rows[name] = (module, filename, i+1)
        # All named theorem declarations in this project start on their own line.
        pattern = r"^ *(?:@.* )?(?:(?:noncomputable|private|protected|public) )*(?:theorem|lemma) "
        expected = {i for i, line in enumerate(lines) if re.match(pattern, line)}
        if found != expected:
            raise ValueError(f"Unmatched theorem lines in {src} at {sorted(i+1 for i in found ^ expected)}")
    def closure(root):
        seen, todo = set(), [root]
        while todo:
            mod = todo.pop()
            if mod in seen:
                continue
            seen.add(mod)
            todo.extend(imports[mod] & imports.keys())
        return seen
    first, second = closure("BeilinsonSoule"), closure("BSCountermodel")
    if first & second or first | second != imports.keys():
        raise ValueError(f"Check root coverage {sorted(imports.keys() - first - second)}")
    if missing := set(endpoints) - rows.keys():
        raise ValueError(f"Missing selected endpoints {sorted(missing)}")
    print(f"{len(files)} Lean source files in both roots, {len(rows)} named theorems", flush=True)
    return rows


def export(out, module, names):
    env = ["lake", "env"]
    out.mkdir(exist_ok=True, parents=True)
    file = out/"incidence.ndjson"
    command = env+["leanexport", module, "--"]+names
    print(f"Exporting {module} with {len(names)} theorems", flush=True)
    with file.open("wb") as fd:
        subprocess.run(command, check=True, stdout=fd)
    with file.open("rb") as fd:
        print(file.stat().st_size, hashlib.file_digest(fd, "sha256").hexdigest(), flush=True)
    config, text = out/"nanoda.json", out/"statements.txt"
    data = dict(export_file_path=str(file), permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
                unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                pp_declars=names, pp_output_path=str(text), pp_to_stdout=False,
                pp_options={"proofs": False}, print_success_message=True)
    config.write_text(json.dumps(data, indent=2), encoding="utf-8")
    text.write_text("", encoding="utf-8")
    subprocess.run(env+["nanoda_bin", str(config)], check=True)
    statements = text.read_text(encoding="utf-8")
    printed = re.findall(r"^theorem (\S+)", statements, re.M)
    printed = [k.split(".{")[0] for k in printed]
    if set(printed) != set(names) or len(printed) != len(names):
        raise ValueError(f"{module} missing {sorted(set(names) - set(printed))[:5]} "
                         f"extra {sorted(set(printed) - set(names))[:5]}")
    return statements


def batches(names):
    """Leave room in the Windows command line for Lake and the Lean path."""
    batch = []
    used = 0
    for name in names:
        size = len(name.encode("utf-16-le")) // 2 + 3
        if used + size > 26000 and batch:
            yield batch
            batch = []
            used = 0
        batch.append(name)
        used += size
    if batch:
        yield batch


def check(out):
    # Older notes build just the main target before calling this script.
    subprocess.run(["lake", "build", "BSCountermodel"], check=True, stdout=subprocess.DEVNULL)
    rows = inventory()
    out.mkdir(exist_ok=True, parents=True)
    other = sorted(k for k, (m, _, _) in rows.items() if m == "BSCountermodel")
    main = endpoints + sorted(rows.keys() - set(other) - set(endpoints))
    # These two roots contain independent definitions with the same name.
    c = export(out/"countermodel", "BSCountermodel", other)
    b = "\n".join(export(out/f"main-{i}", "BeilinsonSoule", group)
                  for i, group in enumerate(batches(main), 1))
    (out/"statements.txt").write_text(b+"\n"+c, encoding="utf-8")
    table = ["source\tline\tvisibility\troot\ttheorem"]
    for k in sorted(rows, key=lambda a: rows[a][1:]):
        m, filename, line = rows[k]
        visibility = "private" if k.startswith("_private.") else "public"
        root = m if m == "BSCountermodel" else "BeilinsonSoule"
        table.append(f"{filename}\t{line}\t{visibility}\t{root}\t{k}")
    (out/"theorems.tsv").write_text("\n".join(table)+"\n", encoding="utf-8")
    print(f"Nanoda checked {len(rows)} named endpoints", flush=True)
    command = ["lake", "env", "leanchecker-paranoid"]
    print(*command, flush=True)
    subprocess.run(command, check=True)
    print("paranoid replay succeeded", flush=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
