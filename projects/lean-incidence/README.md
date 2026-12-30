# Finite corrections in a Beilinson–Soulé research problem

30 December 2026 · Research materials for review

This package accompanies a partial result. The all-field vanishing conjecture and the elliptic weight-two case are open here. The geometric arguments are on paper. Lean proves a transfer theorem for all positive-degree rational cycles, the uniform bar filling theorem from normalized homogeneous chains, and the named algebraic and incidence results from their stated hypotheses. The transfer uses one simplex modulo finite subgroups. The degree and support restrictions below apply only to the filling theorem. In the support theorem the number m of words and bar degree n satisfy m < 2^L and n + 1 ≥ 96 L^4 for a positive integer L. It applies to every discrete group. There is no assumed equivalence with motivic cohomology in the Lean proofs.

## Which results are formalized?

The coverage guide in [lean/README.md](lean/README.md) lists the earlier results used here and the hypotheses that remain external. Both targets build together. `checks/theorems.tsv` connects every named theorem to its source file and line. `checks/registry.tsv` cross-references the original 77 claim records, which cover only part of the project. `checks/roadmap.tsv` indexes the earlier roadmap by source and section. These files distinguish the mathematical inputs from their formal counterparts.

## Lean project

Read checks/statements.txt for the exported statements, with all hypotheses.

## Reproducing the Lean checks

Use Lean 4.35.0 with the Mathlib revision in `lean/lake-manifest.json`. Run from the directory containing this README. Use a fresh scratch directory outside the source tree for the export.

```sh
cd lean
lake exe cache get
lake build
python -X utf8 -IB verify_incidence.py ../../check-new
```

The Python driver uses only the standard library. It checks both import closures, runs the Lean paranoid checker and checks all named theorem exports with Nanoda. Only propext, Classical.choice and Quot.sound are permitted. A successful build alone does not run this second check.

