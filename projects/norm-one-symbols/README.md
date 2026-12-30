# Norm-one symbols in weight two

30 December 2026. **main.pdf** gives a presentation of rational weight-two K₄ and proves a degree bound of four. Each corrected generator needs at most five free orbits of zeros and poles over an algebraically closed field. The global distribution subspace, even with arbitrary overlap, contributes zero to the kernel of specialization. See the implication in the final section for the remaining problem. The paper does not prove Beilinson–Soulé.

The two local notes in companion are included from the work on this project. They extend the public Beilinson–Soulé checkout. Links from the notes to other local files refer to the larger research archive.

## What transferred from the three repositories

These are source comparisons at the verified commits. The new project proves its own statements. It does not import unproved geometric hypotheses from any of the donor projects.

### zeta-23-lean

* [Unit Hilbert 90 with local hypotheses](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/GaloisRep/Hilbert90/TameDescent.lean#L166-L178) and [The norm equation on finite ideles](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Adelic/Adeles/IdeleHilbert90.lean#L169-L184) both replace a norm-one element with a multiplicative coboundary. Their rings and hypotheses are different from ours. On the two-point algebra a trace combination using one residual pair works even in characteristic two. See NormOne.trace_unit and §3.
* [Nonfixed elements and orbit accounting](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/GaloisRep/BaseChange/OrbitClassSum.lean#L119-L133) and [Descent with orbit data](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/DiscreteSeries/Bruhat/BigCell.lean#L442-L455) separate the nonfixed choice from the passage to orbit data. In our problem, the four-point configurations with equal cross ratios need a separate five-term expansion. We use simultaneous endpoint values to transport those choices.
* [Injecting a selected group of coordinates](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/OPICARound4/SignedPickKernel.lean#L145-L161) and [A coefficient estimate under cancellation](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Native/SignedPair/SignedLocalFilter.lean#L42-L55) suggest two different checks, testing selected coordinates independently and bounding coefficients after cancellation. Proposition 5.2 uses a section of the divisor matrix. The distribution argument uses a pushforward on the free rational space. Its Lean proof replaces a norm estimate by a finite pigeonhole argument.

### math

* [A translated conjugate ratio](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/PELModuli/IntegralModel/NormOneGenerator.lean#L18-L35) and [Recovering the translation parameter](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/PELModuli/IntegralModel/NormOneGenerator.lean#L36-L45) concern translations with a nonfixed element in characteristic zero. The affine lift here is a quotient of a unit and its conjugate, normalized at the two points. The special values 1 and −1 are constant. The conclusion of [The torsion conclusion for integral CM units](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/CMField/NormOneUnits.lean#L17-L33) would require integral units of a CM number field and cannot be imposed on the functions in §5.
* [Separating valuations one at a time](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/CMField/NormOneApproximation.lean#L53-L73) and [Ratios of paired powers](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/CMField/NormOneApproximation.lean#L114-L130) separate a valuation from its conjugate. For our functions the factors are explicit. A tame residue detects exactly the constant part left over after computing orders.
* [Enlarging a divisor support](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/CycleClass/Thom/SchemeDivisor/SupportEnlargement.lean#L44-L61) compares one support with a larger support. Here division into a leading label and its pivot correction bounds each enlargement while allowing all finite sums. [Bounding a product of affine factors](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/FiniteFourier/PrimeMonomialFactors.lean#L18-L31) concerns products of affine factors. The degree estimate here has one additional cancellation, since the difference of the two quadratics in the five-term relation is linear.

### gln

* [A power relation on unit classes](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/SteinbergSymbols/Basic.lean#L8-L21) and [Evaluation and transport by an automorphism](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/InertiaProjectivity/Hilbert90/FixedSubfield.lean#L26-L40) give the useful pattern of computing the effect of powers and conjugation before passing to the quotient. In §6 the key additional fact is that a nontorsion class and its successive squares meet distinct Frobenius orbits for odd characteristic.
* [Nonzero denominators in a marked line tower](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/GenusZeroUniqueness/CrossRatioLemmas.lean#L14-L27) and [The cross ratio and roots in a tower](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/GenusZeroUniqueness/CrossRatio.lean#L15-L26) use marked points and a Kummer tower. Our proof needs just invertibility of determinants at both residual points, which is exactly the admissibility criterion. This also makes explicit why interpolation with a single residual value would be insufficient.
* [A divisor degree over its finite support](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Curves/Divisors/DegreeSumSupport.lean#L55-L65) motivates working directly with finite orders. [Minimal periods and a sum on one orbit](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/ClassGroupTorsion/DivisorCounting/OrbitSums.lean#L96-L114) and [Iterating an action](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/VertexKernelTriviality/FixedLifts/OrbitFixedPoints.lean#L60-L66) distinguish finite orbits from iterated actions. The torsion blocks in §6 are finite, and the other blocks are controlled by disjoint supports. [A pivot with nonzero denominator](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/AutomorphicForms/WhittakerSums/BruhatDecomposition.lean#L8-L25) illustrates the need to exhibit a pivot. Here each unordered pair of orbits gives two rational pivots with determinant of absolute value two.

## Reproduction


Use Python 3.12 with Git and local clones of the indicated revisions. Run from the directory containing this file.

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The 21 rows in references.csv pin the Git revisions, paths, line ranges and hashes. SHA256SUMS covers all files in this archive except itself. The source checker reads the specified revisions without changing the clones.

Use [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB symbols.py --engine path/to/RE2 --out proofs --replay
```

The script rebuilds the finite fields, orders of roots and pivots, corrected endpoint matrices and changes of frame. In the logs each numeric row gives the following columns.

```text
q  labels  pivots  endpoint_rank  squares  square_rank  sites  free
good_pentads  quartic_pentads  frame_equations  square_sites  remaining  statistics
```

There are 3,117 quartic sites from 79,618 ordered quartic inputs. Six directions remain after just the two frame changes, the degree drops, permutation symmetry of the entries and simultaneous inversion. All six vanish when the square relation is included. This calculation is about the degree-four quotient of the presentation. It does not resolve cubic terms or the negative quadratics in characteristic zero.

The script computes small ranks directly and reduces large matrices by integer elimination, then replays 37 RE2 rank certificates in Python with both producers disabled. A changed sign must be rejected. For the zero matrix the negative control adds a nonzero entry. For fresh production, use a new directory and replace --replay with --native followed by the path to the release encabulator-mcp-native executable. The two logs should be identical. The iterator over shifts uses the polynomials given by the binary encodings in Field.binary.

## Lean


In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build NormAudit
lake env lean NormAudit.lean
python -X utf8 -IB check_norm.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 87 named statements using a closed export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The portable manifest restores the standard Lake packages directory.

* **NormOne** checks 17 identities for the conjugate ratio, the three norms, the auxiliary argument and interpolation.
* **MovingSymbols** checks 11 additive formulas including the projected five terms and the alternating average.
* **SymbolReduction** proves 10 lemmas for coning, passage to a spanning set and bounded generation with the comparison hypothesis explicit. The paper uses the more direct classification by the number of bad faces.
* **SymbolDegree** proves 10 degree estimates and identities on actual polynomials.
* **SymbolAtoms** proves 15 identities for rational factors, the residual numerators and characteristic two.
* **DivisorMatrix** proves 11 lemmas including the inverse on each pair of orbits, a finite section and uniqueness of correction.
* **LabelDistribution** proves six lemmas including rigidity of a pushforward, the square and Frobenius tests and the abstract mixed implication. The orbit proof of injectivity modulo Frobenius is on paper.
* **SymbolFrames** proves seven formulas for changes of coordinates, signs, recovery of the parameters and square reduction.

The comparison with Quillen K-theory, the use of Bloch–Wigner, the existence of the requisite paths in the semilocal rings, the valuation argument and the synthesis of the theorems are on paper. The arithmetic replay is separate from Lean. The checkers cover the named statements with their actual hypotheses. They do not certify the proofs on paper.
