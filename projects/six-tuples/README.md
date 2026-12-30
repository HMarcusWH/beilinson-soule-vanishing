# Relations between sums of fifteen symbols

This archive studies the all-field conjecture in weight two. The paper presents every group in degrees 4 and above over infinite fields by a complex whose generators are literal cancellations of labels. It also proves a relative lifting theorem and gives two obstructions to lifting with restrictions on occurrences. The unrestricted lifting problem is open here.

Read main.pdf first. The companion directory contains the preceding arguments on the two-point comparison, paired configurations and the degree bound. The presentation uses the two-point comparison. The four-configuration obstruction stands independently.

## What carried over from the three repositories

These are source comparisons at the pinned revisions. No result from another project about its own groups, operators or arithmetic is taken as a hypothesis about the field in this problem.

### zeta-23-lean

* [Quotient by the boundary of witnesses](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/Hodge/WitnessCocycles.lean#L124-L138), [Descending a map from relative chains](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/Hodge/WitnessCocycles.lean#L148-L161), [Compatibility along a short exact sequence](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/Hodge/WitnessCocycles.lean#L162-L175) and [Pulling a class back with its witness](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/Hodge/WitnessCocycles.lean#L184-L195) separate three operations. A representative is chosen, a map descends, and its effect on a witness must agree with the corresponding map on the quotient. In section 4 the lift of a relation need only have the specified endpoint in the free space. Adding a vector of zero endpoint is legitimate if one proves it is a boundary there.
* [A lift with a correction term](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/New/Lift/CokernelKillers.lean#L124-L139) and [Membership after changing the level](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/New/Lift/CokernelKillers.lean#L155-L167) are examples of modifying a lift while retaining its prescribed image. Here the correction is a differential in the norm-one group, lifted back using the three-term distribution element. The span and lattice hypotheses of the source are specific to its setting.
* [A correction to a displayed normalization](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/SourceNormalizationRepair.lean#L165-L180) and [Retained coordinates and the residual term](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/Step123NativeAmbientGalerkin.lean#L146-L162) motivated separate checks of signs and of the labels left after projection. The repeated terms and squares from the four-cycle have different coefficients from the ordinary cross ratios. The replay compares multisets including signs before summing.

### math

* [Changing a preimage without changing its differential](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TotalComplex/BoundaryLifting.lean#L26-L40) and [Lifting a boundary from a total complex](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TotalComplex/BoundaryLifting.lean#L42-L57) use exactness along a row to remove unwanted components. In section 3 we prove exactness of the relative complex of bad configurations by coning and projectivity. This justifies removing the bad pentads.
* [A chosen cochain lift and its effect](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/AuslanderReiten/Complete/CompleteCokernelLifts.lean#L12-L23), [An inverse lift modulo homotopy](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/AuslanderReiten/Complete/CompleteCokernelLifts.lean#L29-L45), [Maps between differential sequences](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Crystalline/Cohomology/AugmentedResolution.lean#L19-L34) and [The square with the augmentation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Crystalline/Cohomology/AugmentedResolution.lean#L38-L49) track chosen lifts through homotopy and augmentation. They motivate keeping the augmented term in homological degree minus one. The new paper identifies exactly which homology group occurs there.
* [Comparison of two leading multiples](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/CriticalPairMultiples.lean#L18-L32) and [Leading remainders for a critical pair](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/CriticalPairRemainders.lean#L10-L29) compare two expressions for the same term and lower the remainder. For the shared labels this means eliminating the excess coordinates and testing the remaining compatibility equation. A determinant survives. This prevents a naive reduction by leading terms.

### gln

* [Augmentation on the graded pieces](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/HomologicalAlgebra/TensorInduction/ContractingHomotopy.lean#L74-L87), [Homotopy on an inclusion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/HomologicalAlgebra/TensorInduction/ContractingHomotopy.lean#L88-L97), [Assembling the contraction](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/HomologicalAlgebra/TensorInduction/ContractingHomotopy.lean#L103-L119) and [Local conditions for a homotopy](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/LinearMethod/ZetaOperator/AcyclicCarriers/Homotopy.lean#L47-L62) are models for assembling an augmented contraction. We have fillers on the free configuration space. After imposing literal equality of all labels there is a new filling condition. Section 5 establishes it for a restricted elimination order.
* [Reversing a linear factor](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Curves/FrobeniusTorsion/ReversePolynomial.lean#L38-L48), [Reversing a product of linear factors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Curves/FrobeniusTorsion/ReversePolynomial.lean#L49-L56) and [Splitting a normalized polynomial](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/LFunctions/ReciprocalRoots/Factorization.lean#L12-L27) suggest comparing products of linear factors with their reciprocals. Here the constant and linear coefficients agree. Degree six then leaves just a single common coefficient in the difference after removing the forced factors.
* [Composition of changes of frame](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/PadicPeriodBound/SiegelFamilies/Discs/FrameCocycle.lean#L161-L168) illustrates why a change of frame must compose exactly. The monomial replay derives every frame from the ordered points. The proof of the obstruction preserves the same coordinates under each change.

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

The Python script enumerates all permutations for both relative positions. It checks the fifteen labels, oriented coefficients, matching equations, the sixteen displayed triples and the four changes of frame. In proofs/incidence.json labels are signed exponent rows, edges use zero-based vertices, and records contain a permutation type, coefficient, ordering and fifteen triples of index, exponent and sign. The separate list of triples and list of anchors use one-based indices as in the paper.

The six larger rank checks have an explicit, deterministic, integer pivot stage in the script. RE2 checks the residual ranks. The other eighteen checks cover the full four-configuration matrix, two Smith forms and fifteen rational solves. The script replays each certificate with the Python verifier and both producers disabled. A changed sign must be rejected for each input. For fresh production choose a new directory and replace --replay with --native followed by the path to the release encabulator-mcp-native executable. The two logs should be identical.

## Lean


In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build SixAudit
lake env lean SixAudit.lean
python -X utf8 -IB check_six.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 86 named statements using a closed export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The portable manifest restores the standard Lake packages directory.

* **SixLabels**, **SixRecovery** and **MovingFrame** check the two coordinate systems, balance, projection to fifteen terms and the necessary separation identities.
* **ReciprocalSix** and **LinearSlot** check the polynomial identity, the exceptional fixed root, the coefficient determinant and inversion of the solution.
* **LabelExtension** proves that a restricted product law on enough allowed labels extends uniquely to the whole group.
* **GoodBoundary** proves the diagram argument for changing an ordinary boundary to a good one and passing to a projected presentation.
* **RelationTransfer** and **RelationShift** prove the degree-four criterion and the abstract homological shift with the exactness assumptions displayed in the statements.
* **MixedDefect**, **SharedLabels** and **MatchingSupport** verify the compatibility obstruction, the common error of order dividing two and the support argument given the indicated order data.

The actual comparison with K-theory, the configuration resolutions, the geometric construction of the lifts and the divisor interpretation over coefficient fields are on paper. The finite computations are external. No end-to-end formalization of Beilinson–Soulé is claimed.
