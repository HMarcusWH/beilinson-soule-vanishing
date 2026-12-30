# Polynomial flags and congruence loops

30 December 2026. Start with **main.pdf**. The first theorem takes relations among crossed cycles to degree four and weight two for a pointed curve over an algebraically closed field, modulo the image from the constants. Theorem 1 and the ordinary quotient in §4 give surjections. We do not prove that the resulting map is zero. Sections 5–7 give the four flag equations, the first nonzero level and exact tests. The earlier paper in companion supplies the geometric comparison used here. Both papers include LaTeX sources.

## Where the three repositories helped

Each link points to a source passage at a pinned commit. These are proof patterns. The new statements and their hypotheses are given in main.pdf and the Lean files.

### Splitting a level and then gluing

In zeta-23-lean, [Principal level detected on residue maps](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Adelic/Unitary/CongruenceLevel.lean#L71-L87) and [A tensor sum at split level](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/New/Seesaw/NamesAtSplitLevel.lean#L487-L504) distinguish the local tests from the global assembly of tensors. For the polynomial level we make the same distinction between discriminant data at the roots and one crossed chain. The group acting across the two sides at any given root has to be the **same copy** of the residue group. [Equivariance through a pairing](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Weil/Unramified/HeckeTransfer.lean#L109-L122) and [Matching restriction and lifting](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean#L54-L68) motivate the explicit change of frame before passing to the orbit space. In §4 a change on the polynomial side alone need not preserve the resulting product.

### What survives stabilization

In math, [Lifting truncated frames](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/Congruence/CongruenceFrames.lean#L323-L343) and [Exact fibres of the orbit map](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/Congruence/CongruenceFrames.lean#L776-L808) suggest keeping first derivatives as well as residue vectors. In §5 two representatives with the same residue vector can still differ by the scalar pairing with the derivative. We prove exactly which data detect a coset and why they can all be prescribed. [Conditions for a surjective edge](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/Congruence/HomologyEdge.lean#L260-L275) gives a model for spelling out the incoming and outgoing terms in the filtered calculation in §4.

The two stabilization arguments [Stability and triviality of conjugation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/Congruence/FrameHomology.lean#L837-L860) and [Root actions on the stable image](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/Congruence/Parabolic.lean#L614-L645) led to a useful test in the opposite direction. On the first chamber, a shear translates a scalar label. In characteristic zero, the translates of a nonzero finitely supported cycle by the powers of that shear are independent. Hence a locally finite equivariant image vanishes. No local finiteness of the required source is assumed. The finite index in [Finite-index transfer after conjugation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/Congruence/Transfer.lean#L724-L736) is essential for the averaging argument there.

### Detecting orbits without finite-index averaging

In gln, [Finiteness with a double-coset cover](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/Shapiro/DoubleCosets.lean#L14-L21) and [Passage through a group extension](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HochschildSerre/Extensions.lean#L15-L21) separate the cover and the kernel. Here we retain the actual orbit map on top chains. The finite-index step in [Transfer with controlled scalar](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HighDegreeVanishing/Transfer.lean#L14-L26) and the multiplicity argument in [Counting cosets at a level](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HighDegreeVanishing/TransferLemmas.lean#L74-L87) cannot be used with an infinite algebraically closed residue field. Instead we push finite chains forward and use [Detection on a single coset](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/FullSupport/CosetCoefficients.lean#L124-L146) as the model for testing a coefficient at a time. Sector propagation then reduces the infinitely many chamber tests to four equations. In the finite computations §7 retains the multiplicity of each augmentation summand.

## Reproduction

Use Python 3.12 with Git and local clones of the indicated revisions. Run from the directory containing this file.

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The 15 rows in references.csv pin the Git revisions, paths, line ranges and hashes. SHA256SUMS covers all files in this archive except itself. The source checker reads the specified revisions without changing the clones.

Use [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB flags.py --engine path/to/RE2 --out receipts --replay
```

This reconstructs the vector orbits and the four pushforwards, recomputes the unit pivots and checks the 26 stored residual ranks. Each certificate has to be rejected after a sign change. Replay disables both certificate producers. For production, use a fresh output directory and replace --replay with --native followed by the path to the release encabulator-mcp-native executable. The last example has dimension 17,607 in the ordinary chamber calculation. This count gives no dimension claim for K-theory.

## Lean

In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build ProductAudit
lake env lean ProductAudit.lean
python -X utf8 -IB check_products.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 46 named theorems using one closed NDJSON export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The build used a shared package cache. The portable manifest restores the standard Lake packages directory.

* **IncidenceCone** formalizes the cone correction and the representation and surjectivity arguments from their chain hypotheses.
* **ProductCone** proves the signed correction, reduction and surjection from crossed chain windows.
* **ProductMarks** treats the alternating pairing, mark transport and the translations supplied by symplectic first jets.
* **ProductSector** proves the equivalence between a supported family of chamber values and the initial and terminal equations under the given propagation hypotheses.
* **ProductEdge** proves the numerical estimate, descent in the filtration and uniqueness of the primary lift from the edge hypotheses.
* **ProductFlags** proves the path equations and cancellation and nonvanishing tests used for the flag cycles.
* **ProductShift** proves escape from finite support, the vanishing criterion and linear independence under translation.

The 46 names comprise 41 new results and five reused from IncidenceCone. The geometry, comparison with buildings, homological inputs and identification with Quillen K-theory are on paper. This is a partial result toward rational Beilinson–Soulé.
