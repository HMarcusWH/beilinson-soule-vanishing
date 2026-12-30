# Projective cycles and products of trees

Read [the paper](main.pdf) for the arguments. The full configuration complex of a function field over algebraically closed constants admits an exact sequence with the ordinary quotient of the product of local trees. The map in the middle comes from apartments. Its surjectivity in degree four is open here. The finite-place results and finite word tests give sufficient conditions for particular cycles to bound. The general Beilinson–Soulé conjecture remains open.

## Checks in the three repositories

The following 24 source passages in 13 files concern finite tables, signs and group actions. We use them as methods. The hypotheses on the configuration and tree complexes are proved separately on paper. No rebuild of the three donors is claimed.

### zeta-23-lean

* [Iteration that clears one matched coefficient](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean#L769-L784)
* [Explicit iteration with signed shifts](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean#L809-L829)
* [Extending sums by zero](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean#L830-L842)
* [Compatibility with linear relations](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/New/Selmer/BlocksAndCocycles.lean#L24-L45)
* [A separate row index for an enlarged block](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/New/Selmer/BlocksAndCocycles.lean#L49-L59)
* [Pushing a finite table and retaining its rows](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L101-L117)
* [Summation over a selected fibre](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L118-L146)
* [Computing marked rows and the total separately](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L174-L194)

The table calculation keeps one equation per pair alongside all coefficients of ordered triples. Extending an index set adds zeros until a new word is explicitly assigned a coefficient.

### math

* [Contraction with a chosen extra vertex](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/SheafCohomology/Projective/CechSupportContraction.lean#L128-L151)
* [Cancellation for repeated indices](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/SheafCohomology/Projective/OrderedCechSupportAlternating.lean#L208-L220)
* [Alternation and the face differential](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/SheafCohomology/Projective/OrderedCechSupportAlternating.lean#L295-L311)
* [Preimages supported on prescribed indices](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Comparison/Betti/SupportedCochainContraction.lean#L53-L78)
* [Pullbacks in a sum over a word](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis/MarkovType/IntegerCocycle.lean#L170-L186)
* [Edge routes with the same endpoints](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/GraphConeCW.lean#L268-L283)
* [Lifting a triangular relation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/GraphConeCW.lean#L304-L311)
* [Tracking cocycles on two generators](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis/FreeGroupFactor/RankTwoCoefficients.lean#L507-L536)

We use ordered representatives to avoid accidental stabilizers of alternating triples. The word record transports the coefficient of an inverse letter to the other endpoint. The signed section and prism are also needed at the constant vertex.

### gln

* [Telescoping an alternating face sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/HomologicalAlgebra/AlexanderWhitney/Telescoping.lean#L74-L89)
* [Additive subdivision and repeated entries](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/HomologicalAlgebra/AlexanderWhitney/Telescoping.lean#L90-L106)
* [Signs on disjoint permutation blocks](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Analysis/AlternatingSums/LeibnizRule.lean#L129-L154)
* [Cancellation in a signed permutation sum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Analysis/AlternatingSums/LeibnizRule.lean#L155-L180)
* [Exactness and kernels of coinvariant maps](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HochschildSerre/CoinvariantsSequence.lean#L63-L93)
* [Killing a leading component](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HochschildSerre/TotalComplexFiltration.lean#L296-L317)
* [Returning one step in a filtered complex](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HochschildSerre/TotalComplexFiltration.lean#L318-L346)
* [Passing from kernel containment to a bound on the image](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HochschildSerre/TotalComplexFiltration.lean#L348-L369)

The descent along a tree uses only right exactness at the augmentation. The triple row has a separate freeness argument. The pair row and the point row require computations with the stabilizers.

## Reproduction


Use Python 3.12 with Git and local clones of the indicated revisions. Run from the directory containing this file.

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The 24 rows in references.csv pin the Git revisions, paths, line ranges and hashes. SHA256SUMS covers all files in this archive except itself. The source checker reads the specified revisions without changing the clones.

Use [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB gluing.py --engine path/to/RE2 --out proofs --replay
```

The native producer generated 26 certificates. The Python verifier checks them with native production disabled and rejects a modified matrix each time. For a fresh production use a new directory and replace --replay with --native followed by the path to the release encabulator-mcp-native executable. The two logs should be identical. In proofs/ordered.json the two lists of 30 pentads include the edge matching, words and raw coefficients. Every exponent and weight is exact. The companion directory contains the earlier boundary calculation as a separate archive.

## Lean


In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build LoopAudit
lake env lean LoopAudit.lean
python -X utf8 -IB check_loop.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 90 named statements using a closed export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The portable manifest restores the standard Lake packages directory.

The six Raw modules concern the endpoint calculation. LoopWords and LoopCones cover the group action on coefficients. LoopTree, LoopDouble and LoopRelators cover forest conservation, descending and returning through the double complex, and corrections to a relation matrix. For the scope of each formalization see the statements and the last section of the paper. Neither the global geometric comparison nor Quillen K-theory is formalized in this packet.
