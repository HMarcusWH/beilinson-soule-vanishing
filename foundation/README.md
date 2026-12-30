# Finite corrections in a Beilinson–Soulé research problem

30 December 2026 · Research materials for review

This package accompanies a partial result. The all-field vanishing conjecture and the elliptic weight-two case are open here. The geometric arguments are on paper. Lean proves a transfer theorem for all positive-degree rational cycles, the uniform bar filling theorem from normalized homogeneous chains, and the named algebraic and incidence results from their stated hypotheses. The transfer uses one simplex modulo finite subgroups. The degree and support restrictions below apply only to the filling theorem. In the support theorem the number m of words and bar degree n satisfy m < 2^L and n + 1 ≥ 96 L^4 for a positive integer L. It applies to every discrete group. There is no assumed equivalence with motivic cohomology in the Lean proofs.

## Which results are formalized?

The coverage guide in `source/lean/README.md` lists the earlier results used here and the hypotheses that remain external. Both targets build together. `checks/theorems.tsv` connects every named theorem to its source file and line. `checks/registry.tsv` cross-references the original 77 claim records, which cover only part of the project. `checks/roadmap.tsv` indexes the earlier roadmap by source and section. These files distinguish the mathematical inputs from their formal counterparts.

## Reading order

1. Read the article **Quartic fillings for cubic pencils on elliptic curves**. Sections 3 and 4 treat the signed cube and the explicit five-pencil lift. Sections 7 and 8 give the moving arguments. Section 9 specifies the equation still needed at coincident labels.
2. The companion **Finite lifts for marked cubic fibres on an elliptic curve** gives a conditional paper argument for the first marked test. Section 2 identifies the geometric and homological inputs. Sections 3 through 13 give the calculation. The passage to quartic generation from this first test remains open. See `roadmap/FIRST-TEST.md` and `roadmap/PAIR-COMPLEX.md` for the two equations.
3. In the source tree, see `roadmap/MIXED-LIFTS.md`, `roadmap/GENERIC-TRIPLES.md` and `roadmap/CYCLIC-AUDIT.md`. The finite correction and both dual tests are in `roadmap/mixed-lifts-witness.json`. The coefficient list returned directly by elimination uses seven entries in the dual. A separate six-entry functional is also provided and verified.
4. For the second test, read `roadmap/CLOSED-SWITCHES.md`, `roadmap/SWITCH-PANELS.md`, `roadmap/DEL-PEZZO.md`, `roadmap/POINT-SUMS.md` and `roadmap/COMPANION-DEFECT.md`. These lead to the shape equation in §6 of the last file. The reflected expression is in `roadmap/REFLECTION.md`.
5. For the all-weight support test see `roadmap/BAR-GROWTH.md`, `roadmap/BAR-TENSORS.md`, `roadmap/BAR-INTERSECTIONS.md`, `roadmap/SHORT-EXTENSION.md` and `roadmap/EIGHT-WORDS.md`. The coefficient and support bounds apply only to the stated ranges. Changing the quantifier to all input lengths is an open step.
6. Read **One relative simplex for an arbitrary rational group cycle** and `roadmap/ONE-SIMPLEX.md` for the general transfer and `lean/BeilinsonSoule/BarTransfer.lean` for its Lean endpoint. For the direct all-weight word criterion read `roadmap/FREE-GROUPS.md`, `roadmap/FREE-PATHS.md` and `roadmap/FINITE-FACES.md`. The two-direction reduction is in `roadmap/CIRCLE-CUT.md`, `roadmap/TWO-DIRECTIONS.md` and `roadmap/MATCHING.md`. These are arguments on paper. Lean proves the numerical estimate on product terms, the word test for a supplied linear representation, and five finite split decisions. The general word equation remains open.
7. For the characteristic-zero reduction in weight two see `roadmap/TRAPEZOIDS.md` and `roadmap/trapezoid-witness.json`. The tests cover the indicated finite sets of inputs.
8. The article **Semisimple detection and a rational function test for Beilinson–Soulé vanishing** includes the proposed comparison at the first weight of failure and the calculation one weight higher. See `roadmap/TWO-STRINGS.md`, `roadmap/POLYNOMIAL-TEST.md`, `roadmap/VIRTUAL-CHARACTERS.md` and `roadmap/RATIONAL-FIELDS.md`. The reduction uses the connected derived group of one joint closure. The theorem about triangularizable tuples concerns only a subcomplex. The paper arguments about exact categories, spectral sequences and algebraic groups require independent review.
9. The article **Angular corrections for projective configurations on an elliptic curve** contains the fixed-centre construction, the ambiguity of its correction, and the quartic comparison. See `roadmap/ANGLE-NORMAL.md` for the formulas through length six and `lean/BeilinsonSoule/AngleFour.lean` for the Lean endpoint on the three splittings.
10. For the original forty-vertex graph, `roadmap/CIRCUIT-TORSION.md` proves the seven parity tests. `lean/BeilinsonSoule/CircuitChains.lean` contains the rational and integral filling results and `CircuitOrbit.lean` projects to any compatible finite signed quotient. The chart enumeration and its geometric interpretation are external to Lean.
11. **Signed words and the rank of a filling** develops the rank criterion. `roadmap/GLN.md` documents the complete source scan of constantterm/gln and identifies which arguments transfer. `roadmap/UNSHUFFLE.md` constructs a length-preserving Adams representative. `roadmap/HANKEL.md` gives a finite rank test, exact examples and the uniform question over finite fields. The terminal Lean results include `Spin.weight`, `Unshuffle.prism`, `Hankel.finite_test`, `Hankel.reaches` and `Spectra.scalar`. The general bound is open.
12. For the six-label symmetry and diameter interpolation see `roadmap/SIX-LABELS.md`. The two geometric theorems are on paper. Lean proves the chart identities, the transfer for arbitrary functions, and normalization from an abstract symmetric cocycle. The remaining interpolation is equivalent to the characteristic-zero test in degree zero and weight two under the written comparison.
13. The note `roadmap/FAREY.md` supplies the proof of simultaneous correction on transcendental projective involutions. `Farey.normalize_projective` formalizes the result from the definition of the projective cochains. `roadmap/FOUR-PATCHES.md` establishes the four-subfield result on curves and a version with any number of Galois patches. The comparison with the field groups is on paper. Lean proves the two gluing arguments from their stated hypotheses. The five-wall example is an obstruction for abstract vector spaces.
14. `roadmap/LOCAL-SYMBOLS.md` gives a paper reduction in every weight-two degree to injectivity of the Milnor completion map for one normal crossing ring per field presentation. Nine Lean modules establish its symbol and gluing lemmas, including mixed corrections under their stated hypotheses. `roadmap/COORDINATE-FLAGS.md` gives a formula in every homogeneous degree and the 56 new finite checks.
15. `roadmap/RATIONAL-COVER.md` gives the rational-subfield spectral sequence and the triangle test. `roadmap/PLACE-MOVING.md` gives the four-symbol theorem and movement of cycles with a fixed bound on the number of wedges for each class. The cover and depth modules verify the comparisons from their local hypotheses. The seven additional Taylor and Hermite tests with their controls are under `checks/as-depth`.
16. **Two rational resolutions and moving symbols in weight two** develops the last two items, the two-point example in `roadmap/TWO-POINTS.md` and the three-, four- and five-variable bounds in `roadmap/VARIABLES.md`. The universal equality in degree four and weight two amounts to proving that the image in Corollary 10.3 vanishes. The example of failure of separatedness concerns degree three. Lean proves the common projective choice `Fresh.fresh` from the subfield and width conditions.
17. `roadmap/WEB-RIGIDITY.md` and `roadmap/EXTERIOR-JETS.md` give two proofs of the five-direction classification. The second also gives a strict bound for higher exterior powers. `roadmap/FIVE-REGULAR.md` represents every characteristic-zero degree-four class after extending constants and adjoining variables. `roadmap/WEB-OBSTRUCTION.md` locates the first failed jet of a deformed example. The Web modules prove the algebraic identities, leading bounds, all-order cancellation and integral image test under their displayed hypotheses.
18. **Exterior relations on curves and the homology of projective patches** gives the all-order argument, the comparison with group homology and the graph construction. The integral projection in `roadmap/PROJECTIVE-PATCHES.md` is on paper. Lean proves the block separation, determinant identities and reflection through local retractions with the hypotheses shown. The nonzero torus class maps to zero on the full cover.
19. `roadmap/PENCIL-NETWORK.md` identifies the 450 signed equations with a graph. Lean proves the two sharp cardinal bounds and the two sharp squared norm bounds on the table. `pencil_network.py` checks the table entries against the marked incidence columns. The shortest witness uses six rows. Any nineteen erased rows still leave one.
20. **Two moving letters in a projective configuration complex** and `roadmap/UNPAIRED.md` prove a universal equivalence for any group acting on a nonempty set. Lean proves the two-letter criterion, including the converse, alternation and restriction to group generators. The full fixed-face obstruction in the projective case is still open. `roadmap/UNPAIRED-EXAMPLES.md` includes the 120-column minimum on the specified elliptic example and the 29,160-triangle torus with field-membership witnesses.
21. `roadmap/REGULAR-PATCHES.md` gives a finite test on a prescribed family of regular rational fields. It proves finite dimensionality for each such family. The projection of a filling to Steinberg coefficients under the dimension condition is checked in Lean. There is no uniform bound on the enlargement. The mixed fields containing nonconstant elliptic functions in item 20 are outside this regular family.
22. The manuscript `papers/Plane-models` develops the plane argument of `roadmap/PLANE-SWITCHES.md` and the resolution of `roadmap/RULING-RESOLUTION.md`. This proves the virtually free case of the second marked test on paper. The signed third group homology map in Theorem B3 is still open.
23. Section 5 of `papers/Plane-models` develops the relative criterion in `roadmap/RELATIVE-CENTRES.md`. Theorem C1 passes to the relative group. Theorem C4 uses one common reflection in a threefold tensor. Theorem C5 locates the remaining image in a filtration. It does not show that the image vanishes.
24. `papers/Rational-inertia` and `roadmap/INERTIA.md` calculate the first homology of cubic inertia through the normal derivative. They also give generators in degree two and an enlarged family of relations in degree three. Lean verifies the scalar integration and conditional deletion arguments. The fixed-centre problem remains open.
25. `papers/Simultaneous-lifts` and `roadmap/AFFINE-FAMILIES.md` give a criterion for the five-point problem and two successive enlargements with zero image on the original homology for arbitrarily many parameter copies. Lean verifies the common-lift criterion on the projective line and the bound for permutation-invariant relations. The dimension formulas rely on exact finite computations and a separate argument on paper. Arbitrary supports remain open.
26. See `checks/statements.txt` for Lean's exported theorem statements. The verification concerns those statements, with the displayed parameters and hypotheses. The geometric interpretation, the exhaustive searches and the conjecture are outside the scope of this check.

## Reproducing the Lean checks

Use Lean 4.35.0 with the Mathlib revision in `lean/lake-manifest.json`. Run from the source directory. Use a fresh scratch directory outside the source tree for the export.

```sh
cd lean
lake exe cache get
lake build
python -X utf8 -IB verify_incidence.py ../../check-new
```

The Python driver uses only the standard library. It checks both import closures, runs the Lean paranoid checker and checks all named theorem exports with Nanoda. Only propext, Classical.choice and Quot.sound are permitted. A successful build alone does not run this second check.

## Reproducing the exact arithmetic

Use Python 3.12 with SymPy 1.14.0, mpmath 1.3.0 and python-flint 0.9.0. Assertions must be enabled. Check out [Riemann-Encabulator-2](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/ad6b7a45c85e1c9db1aa1e51b7caf12da0b6ffee) at `ad6b7a45c85e1c9db1aa1e51b7caf12da0b6ffee` beside the source directory. Use the commands in the article and in the notes above. For a first check from the source directory run

```sh
python -X utf8 -IB roadmap/mixed_lifts.py --replay roadmap/mixed-lifts-witness.json
python -X utf8 -IB roadmap/full_rank.py --engine ../Riemann-Encabulator-2 --direct
python -X utf8 -IB roadmap/support_verify.py ../checks/six.tab ../checks/six.json
python -X utf8 -IB roadmap/support_verify.py ../checks/seven.tab ../checks/seven.json
python -X utf8 -IB roadmap/support_verify.py ../checks/eight.tab ../checks/eight.json
```

The last three commands independently verify every listed primitive and both selector identities. They do not prove that the branch search was exhaustive. Compile and run `support_tables.c` as described in the short-support note to reproduce the enumeration. Use fresh output filenames.

### Encabulator release 2.0.0-alpha.11

For the common signed lift, minimum support certificates and scalar checks use [the release at 33286cb3](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/33286cb36dc2f90e27dacb76e0f907ab80747d94) beside the source in a separate directory named RE2-alpha11. The native solver build and the absolute Lean 4.37.1 path for its certificate generator are described in `roadmap/ALPHA11.md`. The tagged output directories under checks hold the input, proofs and receipts. Always regenerate in fresh directories. The project rechecks the generated panel theorems under its own Lean 4.35.0.

```sh
python -X utf8 -IB roadmap/log_periods.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/affine_boxes.py --full --engine ../RE2-alpha11
python -X utf8 -IB roadmap/pair_terms.py --full
python -X utf8 -IB roadmap/diagonal_checks.py --full --engine ../RE2-alpha11
python -X utf8 -IB roadmap/closed_switches.py --engine ../RE2-alpha11 --replay roadmap/closed-switch-witness.json
python -X utf8 -IB roadmap/ruling_complex.py --engine ../RE2-alpha11 --large
python -X utf8 -IB roadmap/sum_identities.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/sum_ranks.py --engine ../RE2-alpha11 --full
python -X utf8 -IB roadmap/reflection.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/trapezoids.py --engine ../RE2-alpha11 --replay roadmap/trapezoid-witness.json
python -X utf8 -IB roadmap/corners.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/path_cuts.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/one_simplex.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/unshuffle.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/hankel_lifts.py --engine ../RE2-alpha11 --solver ../re2-target/release/encabulator-solver --lean PATH_TO_LEAN_4_37_1 --out ../hankel-new
python -X utf8 -IB roadmap/circuit_torsion.py --engine ../RE2-alpha11 --solver ../re2-target/release/encabulator-solver --lean PATH_TO_LEAN_4_37_1 --out ../circuit-new
python -X utf8 -IB roadmap/angle_normal.py --engine ../RE2-alpha11 --solver ../re2-target/release/encabulator-solver --lean PATH_TO_LEAN_4_37_1 --out ../angles-new
python -X utf8 -IB roadmap/virtual_characters.py --engine ../RE2-alpha11 --solver ../re2-target/release/encabulator-solver --out ../pages-new
python -X utf8 -IB roadmap/rational_fields.py --engine ../RE2-alpha11 --solver ../re2-target/release/encabulator-solver --out ../rational-new
```

In the commands with a solver argument adjust the solver path to the executable you built. The angular sweep, cyclic group and circuit decisions also take the Lean 4.37.1 executable. Omit `--solver`, `--lean` and `--out` to skip the filtered examples.

The workflow summary uses the archived revision pinned in the CI workflow. It does not include these additional alpha.11 replays, whose logs are supplied separately.

### New Encabulator integration

For the additional completion controls and chart tests use the procedure in `roadmap/LOCAL-SYMBOLS.md` with the historical alpha.11 binaries. For the new joint flag and page rank comparisons use [revision ac628d3f](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/ac628d3f2a0b1d5677eea024803db377e81c9153) as described in `roadmap/COORDINATE-FLAGS.md`. The source frames, requests and receipts are in `checks/as-coordinates/`. The upstream checks and the application to these particular coordinate complexes are distinct.

The five-direction application uses `checks/as-web1/` at the same revision, with the filtered and integral comparison at [a699fe08](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/a699fe0810e45447ef43ecaf43ae1c18bb50af14) under `checks/bs-obstruction/`. The three web composition proofs and the two registered-family controls use Lean 4.37.1 and upstream sources. They are separate from the 4.35.0 project.

The updated [integrated engine](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/f90f802c2f7c275b2c979cc412bfe827d7e65563) is used in `roadmap/INTEGRATED.md`. Replay the two applications from `checks/cs-pencils/` and `checks/cs-web2/`. The full reference test and its 100 negative controls are in `checks/replay-catalogue.log`. Only the specified finite instances and scopes are tested.

Three further applications of this revision are in `checks/unpaired/`, `checks/elliptic-packets-2/` and `checks/torus-patches/`. Their signed rows, full arithmetic receipts, solutions and separating vectors can be checked using `roadmap/UNPAIRED-EXAMPLES.md`, Section 5. All 52 receipts were reviewed with the native producers disabled. The periodic torus calculation uses one common square block on 4,860 edges and a full reconstruction in Laurent prime coordinates.

### Plane models

For the checks in Section 4 of Plane models use the two scripts `roadmap/plane_switches.py` and `roadmap/ruling_resolution.py` with the same RE2 version as above. Run each with `--engine ../RE2-76 --out ../checks/plane-cases --replay` or the corresponding `ruling-cases` directory. Production commands and exact version information are in the two accompanying notes.

For Section 5 of Plane models run `python -X utf8 -IB roadmap/common_reflection.py --engine ../RE2-76 --out ../checks/reflection-cases --replay`. This reconstructs 80 finite comparisons and checks the negative controls. The 29 nonzero defects occur for groups on which doubling fails to be onto.

A fresh build of [RE2 at revision 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) repeated all five tests for the pencils, the web, the planes, the ruling resolution and the common reflection. All 126 saved files matched byte for byte. The logs prefixed `a12-` record this additional replay. The full installed server was not tested.

For the last table of Rational inertia run `python -X utf8 -IB roadmap/pure_deletion.py --engine ../RE2-77 --out ../checks/pure-cases --replay` with the same revision. The eight finite groups distinguish the relations with a fixed centre from the enlarged family of paired relations.

To check the two successive enlargements run `python -X utf8 -IB roadmap/affine_families.py --engine ../RE2-77 --out ../checks/family-cases --replay`. The program reconstructs the signed affine identifications and verifies 151 saved certificates. It checks each resulting zero-residual lift in exterior coordinates and rejects an altered sign for each certificate.

### External source scan

To replay the independent source scan use the checkout and command in `roadmap/GLN.md`. No part of the 1.24 GB external Lean source tree has been vendored.

## Sources and layout

The source is based on [82de364c](https://github.com/HMarcusWH/beilinson-soule-encabulator/tree/82de364c52b31b5dee701f2e5e9312b6f3e7c33e). The included patch can be applied in a clean checkout at that revision with `git apply --check` followed by `git apply`. The companion source directory already includes these edits. No change was pushed to GitHub. All repo links inside the source are relative to that checkout.

The first article's TeX sources are in `source/roadmap/mixed-paper`. To compile the first article, copy that directory to a scratch location, run `python draw_path.py` with ReportLab installed, then `tectonic --untrusted main.tex`. The ready-to-use figure is also in the checks directory. The companion articles under `papers/` only require the TeX command in their own directory. The supplied checksums cover all package members except the checksum list itself.
