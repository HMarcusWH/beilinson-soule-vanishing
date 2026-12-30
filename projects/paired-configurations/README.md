# Paired configurations and two permutations in weight two

30 December 2026. **main.pdf** proves a fixed-pentad formula and a formula with two permutations for a surjection onto rational weight-two K₄ of every infinite field. The article isolates an obstruction to using only signed changes of frame. It gives a separate three-pair relation and shows why it is useful on an explicit finite family. The general balanced identity in the last section is still open. The directory companion contains the earlier norm-one presentation and the local notes needed for the comparison.

## What transferred from the three repositories

These are source comparisons at the revisions in references.csv. All statements in the attached Lean project were written for this problem. The original source trees were read at the indicated commits. No claim is made of building those projects in full.

### zeta-23-lean

* [Finite sums of external products in Hodge cohomology](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/Hodge/Kunneth.lean#L23-L34) identifies the generators to check for a product. In degree four for a product of projective linear groups the sole mixed term left by rational Künneth is a product of degree-two classes. Each factor lifts through the torus. This uses a separate stabilizer argument.
* [Detection requires a fieldwise basis hypothesis](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/Kunneth/LerayHirschBasis.lean#L35-L48) and [The separate step for projective lines](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/Kunneth/LerayHirschBasis.lean#L93-L102) make the detection hypothesis explicit. The assertion here about a nonempty open uses coning and the stabilizers of short tuples. It would be invalid to invoke fieldwise detection for this purpose without proof.
* [Anti-invariance from a commutator](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/OPICA/Involution.lean#L18-L39) illustrates how to remove the invariant part without losing the target. Here the operator on symbols sends G to half the difference of G and its composite with conjugation. This kills constant inputs while preserving the mixed wedge.
* [Translation in a finite orbit average](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M35OrbitAverageCore.lean#L38-L51) and [Weighting a sum by stabilizers](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/GaloisRep/BaseChange/OrbitClassSum.lean#L128-L144) explain reindexing an actual average with possible stabilizers. Summing all 120 permutations with multiplicity preserves the sign identities, including at configurations with symmetries.

### math

* [Single-tuple boundary](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/FreeCech/TupleAlternatingChainMap.lean#L20-L30) and [Alternation is a chain map](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/FreeCech/TupleAlternatingChainMap.lean#L43-L53) reduce the calculation to a single generator. The separate face identities we need are stronger than chain compatibility. The factor one fifth comes from grouping permutations by the deleted mark.
* [Permuting and deleting a mark](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/FreeCech/TuplePermutationFaces.lean#L39-L48) and [Sign on the surviving tuple](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/FreeCech/TuplePermutationFaces.lean#L49-L61) give the composition law on the surviving indices. [Retraction onto the ordered complex](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/CoefficientCech/AlternatingRetraction.lean#L75-L85) identifies the direction of the section. We take an ordered representative by signed averaging before pairing with a fixed second pentad. Pairing an arbitrary choice of representatives could destroy closedness.
* [Checking a face before averaging](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis/BoundedHochschild/AveragedBarFaces.lean#L17-L33) highlights the equivariance needed before an operation can be averaged. Here the marked face, auxiliary lift for a bad argument and any relabeling must give the same residual operation.
* [Representatives of cohomology on a product](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/AuslanderReiten/Homology/VectorCochainKunneth.lean#L63-L79) and [Passing from the inverse to a linear equivalence](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/AuslanderReiten/Homology/VectorCochainKunneth.lean#L80-L96) distinguish a tensor expression in homology from a representative map of complexes. In our setting naturality of the cross product and the edge map kills the mixed summand. An abstract dimension count would leave the actual projection undetermined.

### gln

* [Tracking the sign of a deleted permutation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Combinatorics/Permutations/SignOfDeletedPermutation.lean#L10-L29) and [Final deleted-permutation identity](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Combinatorics/Permutations/SignOfDeletedPermutation.lean#L58-L62) give the sign of the deleted permutation including the displacement of the omitted mark. This is the sign used for every moved slot. The postcomposition by the transposition makes the induced four-point action even for each of the three odd matchings.
* [An explicit retraction for an exact tensor calculation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/HomologicalAlgebra/PermutationResolutions/TensorExactness.lean#L29-L44) shows the splitting needed to transport a kernel across tensoring. We work over the rationals. The new proof uses surjectivity on degree two and bilinearity to show that all mixed products lie in the image.
* [Compatibility conditions on a product](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/Chains/Kunneth.lean#L131-L146), [Eilenberg-Zilber on the two chain models](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/Chains/KunnethModels.lean#L170-L184) and [The reverse Alexander-Whitney map](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/Chains/KunnethModels.lean#L186-L199) keep track of the maps that recover a product. The actual input here is group homology. We compute its quotient by the image of the torus before separating the two projections.
* [Fixed and moving slots for an involution](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/DiagonalArgument/Boxes/Transfer/Involutions.lean#L161-L172) suggests separating fixed from moving deletions. A fixed deletion in our problem vanishes by balance. A moved deletion gives one of two conjugacy classes, with the sign determined above.
* [Substitution in a pair of line polynomials](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/JetTheory/RankTwo/Mobius.lean#L17-L32) and [Preserving a coprime pair by a determinant](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/HarderNarasimhan/BinaryForms/MobiusSubstitution.lean#L187-L198) motivate keeping one common denominator when changing the interpolation. Factoring the difference of the two quadratics exposes a third pair. The determinant calculation identifies all three pairs on one projective graph.
* [Comparing opposite signs by a shear](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/WittJets/LevelOperators/PlaneCurves/FiberSymmetry.lean#L68-L78) compares signs by changing variables. Here a uniform sign follows by choosing the pole parameter minus one. Conjugation by the first frame then gives arbitrary coordinate signs. The residue argument also identifies the limit of such operations.

## Reproduction


Use Python 3.12 with Git and local clones of the indicated revisions. Run from the directory containing this file.

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The 24 rows in references.csv pin the Git revisions, paths, line ranges and hashes. SHA256SUMS covers all files in this archive except itself. The source checker reads the specified revisions without changing the clones.

Use [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB matchings.py --engine path/to/RE2 --out proofs --replay
```

The script checks every pair of ordered injections from four positions to five. It counts the signed deletions of all permutations. It then builds the indicated finite fields, all admissible quartic sites, the two frame substitutions and the common-pole relations. The final coordinate row is derived in the quadratic extension of the field with seven elements. The field representation used there sends a + b i to a + 7 b for coefficients from zero to six.

Large ranks are reduced by integer elimination before submission. The 31 RE2 certificates are replayed by the Python checker with both producers disabled. A changed sign must be rejected in each case. For fresh production use a new directory and replace --replay with --native followed by the path of the release encabulator-mcp-native executable. The two logs should be identical.

## Lean


In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build PentadAudit
lake env lean PentadAudit.lean
python -X utf8 -IB check_pentad.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 83 named statements using a closed export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The portable manifest restores the standard Lake packages directory.

* **PairedProjection** has six lemmas for mixed products, quotient projections and independence of a lift.
* **FrameDeletion** has nine lemmas for signed rotation, ordered faces and cancellation after pairing.
* **MatchingCounts** has ten checked identities for the actual three permutations and their counts.
* **MatchingFormula** has nine lemmas on realizing a cycle, recovering a class, the boundary, the projections and the unique formal coefficients.
* **PentadExchange** has eight identities for inversion, exchange of the last two marks, a matching face and cancellation under balance.
* **PencilPairs** has eleven identities for the projective graph, its determinant, reconstruction and simultaneous scaling.
* **CommonPole** has twelve lemmas on interpolation, the factorization of the last face and the three-pair expression.
* **FrameResidue** has twelve lemmas on a primitive cubic root and the sign of a sequence of residue operations.
* **QuarticShear** has six lemmas on simultaneous and individual signs, reflection and multiplicative changes.

The spectral sequences, comparison with Quillen K-theory, independent generic coordinates, geometric path arguments and their interpretation as the hypotheses of the linear lemmas are on paper. The 83 statements are verified with their actual hypotheses. They do not prove the conjecture. The exact finite calculations use an independent replay.
