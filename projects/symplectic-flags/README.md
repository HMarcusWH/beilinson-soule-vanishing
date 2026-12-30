# Symplectic flags and the weight-two obstruction

30 December 2026. Start with **main.pdf**, especially §§1, 8 and 9. The source is main.tex. The paper treats the degree-four weight-two problem over curve function fields modulo constants. For the elliptic case it isolates a remaining map on odd cycles. The argument still needs a vanishing theorem on the part without a compatible splitting or isotropic flag.

## How the three repositories entered the argument

These are source comparisons. The new Lean files import mathlib and each other. They have no dependency on the donor projects.

### zeta-23-lean

* [The line stabilizer and its eigenspace](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/LocalGL/Iwahori/HeckeOnLineStabiliser.lean#L25-L48) identifies an invariant functional after selecting the line. In the new setting the choice of a completion defines the evaluation into the homology of an edge stabilizer. The choice of a matrix carrying that line to the standard line disappears by inner conjugation.
* [A projected Hecke difference](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/LocalGL/Iwahori/HeckeCounts.lean#L123-L143) computes a projected operator by subtracting two level sums. This leads to taking the difference of the two evaluations before projecting to ordinary cycles. Its outer endpoint in the graph then vanishes.
* [Constructing prescribed orbit sums](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/GaloisRep/BaseChange/ParahoricColumns.lean#L120-L148) is a particularly useful model for constructing several outputs from a single input. The original construction uses compact averaging and a finite residue field. Here the residue field is infinite. Section 9 uses finite sums of invertible affine substitutions and cancellation in pairs to prescribe the rows without compact averaging.

### math

* [Relative stabilizers under conjugation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/ArtinGroups/ParabolicIntersections/StabilizerDescent.lean#L29-L49) and [Equality of a relative stabilizer with its parabolic](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/ArtinGroups/ParabolicIntersections/RelativeInitialStabilizer.lean#L27-L48) suggest identifying each stabilizer by the actual object it fixes. Section 1 uses the discriminant quotient and computes the stabilizer of the chosen completion. This is the reason to keep both vertex groups in the calculation.
* [Rank descent given local reductions](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/ArtinGroups/ParabolicIntersections/StabilizerDescent.lean#L71-L88) is conditional on local reductions. For the present problem rank reduction has to handle a defective plane with a nontrivial product kernel. Section 8 isolates the product component by the diagonal. It leaves the primitive part.
* [Spanning an augmentation kernel by differences](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Finiteness/FiniteAugmentationKernel.lean#L22-L54) separates the group action from the linear span of differences. Section 9 strengthens the conclusion for lines. Any one nonzero relation of total coefficient zero gives the full difference image under the stated action.
* [Translation invariance of a lattice vector](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/HodgeConjecture/HeckeCycles/Finite/LatticeEigenline.lean#L56-L73) uses an explicit subgroup of translations. In the present problem only invariance under the stabilizer of the selected line is automatic. Full translation invariance would impose a new constraint on the remaining cycles.

### gln

* [Flag stabilizer in adapted coordinates](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/DoubleCosets/FlagStabilizer.lean#L73-L113) motivates the choice of an adapted symplectic basis. [Finiteness with an open adelic level](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/DoubleCosets/FlagStabilizer.lean#L132-L151) needs an open adelic level and gives a finite representative set in its setting. The chamber fibres here can be infinite. All linear combinations used in §9 have finite support.
* [Equivariance on the permutation module](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/IwahoriLevel/PermutationModules.lean#L60-L79) and [Coset evaluation using the inverse action](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Analysis/IwahoriHecke/CosetEvaluation.lean#L104-L118) give the useful inverse convention. When a substitution moves the test lines forward, the operator on the source uses inverse translates. Using the opposite convention in only one of these places would change the prescribed rows.
* [Transfer of connectivity to twisted coinvariants](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/TwistedChains/PermutationModulesRange.lean#L114-L128) transfers connectivity under conditions on the twist. The orbit argument of §§2–3 needs an additional comparison with field K-theory. It constructs a map after base change to rational coefficients over the constant-field K-theory spectrum.
* [Finite-order splitting in modular coefficients](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/SphereSpectrum/SmithTheory/PermutationModules/FundamentalDomain.lean#L63-L75) requires a finite-order operator, modular coefficients and a trace identity. The splitting of the product image in §8 instead comes from crossed degree-two classes and their diagonal over the rationals. A splitting of the whole incidence problem would be a substantially stronger assertion.

## Reproduction

Use Python 3.12 with Git and local clones of the indicated revisions. Run from the directory containing this file.

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The 14 rows in references.csv pin the Git revisions, paths, line ranges and hashes. SHA256SUMS covers all files in this archive except itself. The source checker reads the specified revisions without changing the clones.

Use [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB lines.py --engine path/to/RE2 --out receipts --replay
```

This reconstructs 34 interpolation systems, checks 34 ranks and 34 solutions and proves inconsistency after a prescribed column deletion in 24 separated cases. It uses the independent Python checker with both producers disabled. Each of the 92 certificates must also fail against a matrix with one changed sign. For a fresh run, replace receipts with a new directory and --replay with --native followed by the path to the release encabulator-mcp-native executable. The calculations with polynomial labels in characteristics 2, 3 and 5 still use rational chain coefficients. They do not compute the K-groups.

## Lean

In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build StarAudit
lake env lean StarAudit.lean
python -X utf8 -IB check_stars.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 27 named theorems using one closed NDJSON export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The build used a shared package cache. The portable manifest restores the standard Lake packages directory.

* **IncidenceCone** formalizes the cone correction and the representation and surjectivity arguments from their chain hypotheses.
* **IncidenceStar** proves the top cycle tests, elimination and product criteria, removal of a square component, a triangle replacement identity and a two-component differential test.
* **IncidenceLines** constructs the finite affine cancellation over infinite fields.
* **IncidencePrescribe** isolates rows and constructs simultaneous responses under the stated equivariance assumptions.

The geometry of frames, comparisons with buildings and spectra, and the identification with Quillen K-theory are on paper. This is a partial result toward rational Beilinson–Soulé.
