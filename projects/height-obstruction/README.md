# Rational lifts of marked configurations in weight two

Read main.pdf for the proof, with main.tex as its source. The earlier configuration papers in companion/ explain the relation to K-theory. The marked results are independent of that comparison.

A single generic configuration of type (2,3) cannot lift with even one triangle product fixed in characteristic zero. Dependent triples given by the cubic map do lift. A connected assignment of common single-face labels is impossible for a pentad generating an elliptic function field over algebraically closed constants. All fifteen configurations of type (4,1) cannot share the sixty mixed labels, even if the remaining forty-five positions are completely free. This last result holds over every field.

None of these obstructions excludes a lift using extra summands that cancel on specialization. They do not prove or disprove Beilinson–Soulé.

## How the three repositories helped

The following 24 source ranges belong to 15 files. The links use exact revisions. Their theorems have individual hypotheses. The transfers here consist of proof methods, with their new hypotheses proved or specified in this project.

### zeta-23-lean

* [Separating the singular terms of a logarithmic derivative](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Analytic/Perron/GapPartialFractions.lean#L20-L34), [Control after excluding nearby poles](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Analytic/Perron/SeparatedPartialFractions.lean#L22-L36), [A log derivative with a specified gap](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/RHReference/Perron/FixedGapLogDerivative.lean#L125-L142) isolate the pole terms before applying a bound. In the rational-function calculation the value of the parameter derivation at infinity changes. In section 2 the singular part of every logarithmic column is an integral multiple of one column. Alternation kills repeated poles. There is no analytic zero-free assumption in the new argument.
* [Interpolation at selected actual zeros](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/OPICASupport/NativeSliceInterpolation/Interpolation.lean#L152-L165), [Noninjectivity at fewer nodes](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/OPICASupport/NativeSliceInterpolation/Interpolation.lean#L180-L194), [Polynomial recovery by a finite grid](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/WittInterpolation.lean#L154-L170), [Using the total degree bound](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/WittInterpolation.lean#L171-L184) illustrate why an interpolation rule needs both a class of data with proved degree bounds and a test for insufficiency. For the polynomial spans we use exact coefficient vectors with stated degree caps and inconsistent controls. No finite degree cap is imposed on the arcs.
* [Vanishing from regularity in a specified range](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/Hodge/DepthVanishing.lean#L29-L40) uses regularity in a specified range. The corresponding danger here is the locus where all partial derivatives vanish together. The explicit eliminant and Bézout identity handle that case without an unproved assertion about depth or smoothness.

### math

* [Corrections vanishing at corners](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SurfaceDeformation/Interpolate.lean#L123-L135), [Interpolation respecting a boundary](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SurfaceDeformation/Interpolate.lean#L142-L154), [A deficit and its interpolation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/JetCompression/SheafCodes/Interpolate.lean#L126-L148) keep track of the conditions retained by an interpolation. The new proof separates prescribed edge products, simultaneous values, and the linear constraint of membership in a kernel. The last admits extra configurations. The other interpolation theorems have further hypotheses and cannot supply that step.
* [Partials of a cubic along a line](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/EllipticCurve/AffinePoint/Chord.lean#L36-L51), [Chord factorization](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/EllipticCurve/AffinePoint/Chord.lean#L52-L73), [Directional derivatives at an intersection](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/EllipticCurve/AffinePoint/Chord.lean#L74-L85), [Existence of a chord](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/EllipticCurve/AffinePoint/Chord.lean#L86-L103), [Transport of slope coordinates](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/EllipticCurve/Singular/TangentDirections.lean#L62-L81) helped organize the tangent and chord construction on the recombined cubic. The map in section 3 is checked by explicit identities for sums, products and inverses at the level of rational functions. In particular it works even when the endpoint cubic is reducible and the smooth Weierstrass argument cannot be used there.

### gln

* [Coprime row forms](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/HarderNarasimhan/HermiteInterpolation/KernelAndImage.lean#L94-L111), [Jets after removing linear factors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/HarderNarasimhan/HermiteInterpolation/KernelAndImage.lean#L117-L132), [A partial fraction decomposition over the integers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/Spectral/Substitution/PartialFractions.lean#L13-L32) separate local jet constraints and isolate factors before comparing degrees. Here, in the characteristic-two calculation, first-order information alone fails at the complementary pair over the four-element field. The mixed products of the two systems of linear deviations give the correct second-order computation. The order estimate in the proof is needed for arcs with unequal leading orders.
* [A coordinate for the group law at a node](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/EllipticCurves/SingularCubicTorsion.lean#L23-L43), [Lifting a node parameter and testing torsion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/EllipticCurves/SingularCubicTorsion.lean#L48-L62) suggest looking for a nontrivial correspondence that is rational at a singular specialization. The nodal group law has different hypotheses. The resulting formula here is checked on the actual two-component specialization.
* [Residue of a Laurent expansion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Torelli/Curve/Plane/LogDerivative.lean#L100-L117), [Multiplicity in a logarithmic derivative](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Torelli/Curve/Plane/LogDerivative.lean#L129-L148) extract a signed multiplicity from a logarithmic derivative. HeightEndpoint and HeightArc check the determinant argument over the discrete valuation at zero. The residue is nonzero by characteristic zero and the prescribed tangential derivatives.
* [Differentials indexed by a separating basis](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/CurvesGoodReduction/Curves/KahlerDifferentialsRank.lean#L15-L62) supplies the most direct formal transfer. HeightBasis adapts the fraction-ring and formally étale proof over a transcendence basis. It constructs derivations with assigned values on the generators, including infinite bases. This provides the bridge from algebraic independence to the two coefficient derivatives required by the obstruction.

## Reproduction


Use Python 3.12 with Git and local clones of the indicated revisions. Run from the directory containing this file.

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The 24 rows in references.csv pin the Git revisions, paths, line ranges and hashes. SHA256SUMS covers all files in this archive except itself. The source checker reads the specified revisions without changing the clones.

Use [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB heights.py --engine path/to/RE2 --out proofs --replay
```

The script rebuilds the permutations and matching systems. It verifies all 33 nonempty graph types, the tree determinants, rational and modular polynomial identities, and the arrays over the four-element field. The raw integer certificate vectors in proofs/incidence.json store coefficients by column index. A column is specified by the zero-based row of partial derivatives together with two monomial exponents.

The native producer generated 77 RE2 certificates. The Python verifier checks each with native production disabled, then requires rejection of an altered input. The two large matching matrices are reduced to residual matrices by integer elimination before submission. The finite-field identities use separate direct arithmetic. For fresh production choose a new directory and replace --replay with --native followed by the path to the release encabulator-mcp-native executable. The two logs should be identical.

## Lean


In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build HeightAudit
lake env lean HeightAudit.lean
python -X utf8 -IB check_height.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 128 named statements using a closed export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The portable manifest restores the standard Lake packages directory.

The principal statement is BeilinsonSoule.Height.independent_triangle in HeightBasis.lean. It uses two algebraically independent constants in an arbitrary characteristic-zero field. Its hypotheses on the ring map require only the inverse identities for the first three entries and the scale parameter.

* **HeightJacobian**, **HeightBounds**, **HeightMinors** and **HeightPlaces** establish the local size bounds, including the case of simultaneous critical points.
* **HeightOrders**, **HeightLog**, **HeightParameters**, **HeightFractions** and **HeightLine** pass from valuation bounds to the projective line and treat the chart at infinity.
* **HeightEndpoint**, **HeightArc** and **HeightEqual** compare the order at zero with the nonzero endpoint determinant.
* **HeightQuotient**, **HeightVariables**, **HeightIndependence**, **HeightObstruction**, **HeightTriangles** and **HeightBasis** build the derivations, translate from a single product on the sextuple and prove the obstruction.
* **HeightTripling** and **HeightGolden** check the explicit rational formulas and polynomial identities used for dependent endpoints.

The larger combinatorial ranks, their application to the systems of marked arcs, the interpretation in K-theory and the unrestricted lifting question are outside these Lean statements. This is a standalone project using the same Lean and mathlib revisions as the main research repository.
