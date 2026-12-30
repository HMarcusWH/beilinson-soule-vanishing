# A cubic bound for norm-one representatives of rational K₄ in weight two

## What the proof establishes

Over every algebraically closed field, the kernel of evaluation in the norm-one presentation has representatives of degree at most three. This uses the comparison and paired-configuration arguments in the two papers in companion/. The proof works in positive characteristic, including two and three. The new pole choices, six words and their denominator tests are in sections 4 and 5 of main.pdf. Section 7 explains what makes the search work on a family of monomial hypersurfaces.

This result reduces the weight-two problem in homological degree four to a question of injectivity for degree at most three. Cubic expressions still need to be cancelled. Lower degrees also require attention, especially negative quadratic products in characteristic different from two. The argument does not give vanishing for arbitrary fields and weights.

## Structural transfers

**How to make a word valid.** The Zeta23 sources [A finite run with explicit hypotheses](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Tropical/Block.lean#L252-L265) and [Retaining the local hypotheses on an obstruction](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Tropical/Block.lean#L302-L314) distinguish a record of what to do from the hypotheses at the successive states. In this application each reordering and change of frame must be justified exactly where it is used. A terminating vector in a lattice alone says nothing about a denominator in the field. The recorded words have a second evolving row, the four integer orders. [Extending a multiplicative additive weight across moves](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Tropical/Separation.lean#L601-L613) and [Transport along powers](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Tropical/Simulation.lean#L605-L617) suggest transporting data multiplicatively while the word changes. The six lists of minima in section 5 implement this idea. The separation into [Encoding finitely many sites](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Tropical/Laws.lean#L440-L456) and [Pulling the weight back to a finite set](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Tropical/Laws.lean#L458-L471) gives a model for using a fixed finite collection of steps even over an infinite field. [The stable ray argument in S5Transfer](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Tropical/Trajectory.lean#L657-L671) and [The same stable ray argument in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Tensor/Tropical/Trajectory.lean#L657-L671) contain the same argument. These two references record a transfer between the source trees and count only once as a mathematical idea. There is no assumption of a stable ray in the present result.

**How to find a word.** [Farey induction](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Geometry/Skein/TorusSlopes/PrimitiveVectors.lean#L305-L319), [Induction for primitive vectors](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Geometry/Skein/TorusSlopes/PrimitiveVectors.lean#L320-L336) and [Primitivity and divisibility in one coordinate](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/ProgressionColoring/PrimitiveVector.lean#L64-L79) in math use a reduction of primitive data. For the four coordinates here a restriction survives, namely the sum modulo three up to sign. In gln see [Transvections over the integers and their images](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/JetContinuation/Frames/Transvections.lean#L8-L25), [Movement in one coordinate](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/JetContinuation/Line/UnimodularInduction.lean#L89-L101), [Conditions for a transvection to preserve a class](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/JetContinuation/Line/UnimodularInduction.lean#L110-L126) and [Unimodular reachability under its move hypotheses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/JetContinuation/Line/UnimodularInduction.lean#L158-L171). An unrestricted integer change of basis would lose precisely this restriction. Section 7 constructs the available moves by reflection, multiplication by a ratio and multiplication by a cube. The proof of the cubic bound uses six particular words because the two-dimensional images might otherwise lie in an exceptional locus. The change-of-coefficients principle in [Moving matrix entries through a homomorphism](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PotentialDiagonalizability/UnbrokenNewtonPolygon/Minors.lean#L76-L90) has a different application here. All exponent updates precede specialization, and the same words apply in each characteristic.

**How to rule out cancellation.** In math compare [Leading terms of a quotient](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/Arc/LeadingTerm.lean#L60-L74), [A common positive gap on a finite set](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis/MassAction/MonomialOrder.lean#L128-L141), [Minimum and integer multiples in tropical expressions](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Unbounded/Four/CurveHeight/TropicalExpressions.lean#L49-L61) and [Comparison with an explicit error](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Unbounded/Four/CurveHeight/TropicalTransfer.lean#L173-L185). A strict order test on a finite list suffices for each rational function. See also the gln arguments [Ultrametric comparison for a finite sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/DifferentialModules/SeriesSubstitution/UltrametricSums.lean#L9-L23), [Strict inequality at every other coefficient](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/DifferentialModules/SeriesSubstitution/UltrametricSums.lean#L83-L100), [The surviving coefficient](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/DifferentialModules/SeriesSubstitution/UltrametricSums.lean#L101-L115) and [Least entries from a filtered list](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PotentialDiagonalizability/UnbrokenNewtonPolygon/LeastEntriesSum.lean#L39-L52). We use integer orders of monomials in two independent variables, with coefficients of the winning terms equal to one or minus one. The Lean proof is phrased using zero and the valuation laws on nonzero elements. The resulting calculation works without a choice of norm on the ground field.

These are structural analogies at the pinned lines. The three repositories supply no premise asserting the nonvanishing of the two rational functions on our particular covers. That input comes from the explicit order tests.

## Reproduction


Use Python 3.12 with Git and local clones of the indicated revisions. Run from the directory containing this file.

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The 24 rows in references.csv pin the Git revisions, paths, line ranges and hashes. SHA256SUMS covers all files in this archive except itself. The source checker reads the specified revisions without changing the clones.

Use [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB routes.py --engine path/to/RE2 --out proofs --replay
```

The script checks the two sets of rational functions by polynomial arithmetic over the integers. It then verifies the signed monomial relations, all 26 changes and the 52 leading terms. Each word has three RE2 certificates. They check a unimodular matrix, solvability of a system with the terminal generator, and inconsistency after that generator is omitted. The path systems use separate formal generators at each step. The negative control concerns those systems only.

The 18 certificates are replayed by the Python checker with both producers disabled. A changed sign must be rejected in each case. For fresh production use a new directory and replace --replay with --native followed by the path of the release encabulator-mcp-native executable. The two logs should be identical.

## Lean


In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build CubicAudit
lake env lean CubicAudit.lean
python -X utf8 -IB check_cubic.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 67 named statements using a closed export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The portable manifest restores the standard Lake packages directory.

* **OrderWitness** proves seven statements about orders and sums with a single leading term.
* **FrameRoute** proves seven statements on the simultaneous transport of a monomial and its order, including both terminal tests.
* **CubicPaths** proves validity, the final exponent row and conditional vanishing for each of the six paths.
* **PoleUnits** proves fourteen identities for products and costs on the two covers.
* **CubicBound** proves four consequences including passage through the kernel and to finite sums.
* **PoleCovers** proves six field identities about the covers and their entries.
* **CoverOrders** proves six order calculations for the entries of the covers.
* **OpenFrame** proves five statements about specialization and the two open-set conclusions with their stated assumptions.

The larger comparison, construction of the open filter, existence of the monomial valuations, frame law in the symbol quotient and general primitive-vector argument of section 7 are on paper. The 67 Lean statements retain the precise hypotheses needed for the parts checked. They do not give an end-to-end Lean theorem about Quillen K-theory.
