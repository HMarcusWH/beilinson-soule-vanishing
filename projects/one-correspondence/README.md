# One symplectic correspondence for the curve obstruction

30 December 2026. Start with **main.pdf**. Theorem 1.1 uses one matrix for any finite list of target classes in degree four and weight two modulo constants. Sections 2–4 prove the loop theorem separately for every pointed smooth projective curve over an algebraically closed field. Proposition 6.1 and §6.1 give the remaining test on marked chambers. The target map still needs to be shown zero. The papers in companion provide the product and K-theory inputs. All three manuscripts include LaTeX sources.

The first jet is important. For a first column v + Qv′ the scalar mark is the symplectic pairing of v with v′ **minus one**. Omitting that shift loses 250 valid elements over the five-element field in the rank-two check. Over the fields with two or three elements the same check would miss the error.

## What transferred from the three repositories

These are source-level comparisons. Each link is pinned to the revision tested. The proofs in lean/Research are separate implementations. The references are not additional premises of their theorems.

### Geometry and extensions of characters

In gln, [Lattice classes, edges and the action](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Definitions/CerednikDrinfeld/BruhatTitsTree.lean#L77-L97) and [Two successive lattice inclusions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Definitions/LocalHecke/LatticeTreeOrbital.lean#L606-L623) distinguish lattice inclusions from relations on homothety classes. We use distance two between even vertices and a third neighbour of the same odd vertex. One coordinate change can then be reproduced in three simultaneous steps by taking a triangle in each other coordinate. With only two choices the simultaneous graph can be disconnected.

In the same repository [Compatibility across an edge](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/NodalSurfaceGroups/GraphOfGroups/TreeActionPresentation.lean#L25-L43), [Transport by chosen conjugating elements](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/ProPTrees/CrossedMapsCoboundaries/StabiliserTransport.lean#L9-L25) and [From crossed maps to coboundaries on stabilizers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/ProPTrees/CrossedMapsCoboundaries/StabiliserCoboundaries.lean#L8-L25) address extension and transport in profinite tree calculations. We needed an ordinary rational character, with all images of stabilizers treated at once. In §2 a reversing element supplies the half difference on each edge. Reflection forces its integral around a triangle or square to be zero. Integrating down through the levels gives the extension. The proof never chooses a uniform bound on the number of places.

### Lifting through the auxiliary congruences

The matrix computations in gln, [The upper triangular commutator](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/GroupTheory/SL2Generation/TriangularCommutator.lean#L13-L30), [A unit in a commutator entry](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/GroupTheory/SL2Generation/UnipotentsFromCommutator.lean#L51-L71) and [Pivoting in rank two](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/GroupTheory/SL2Generation/ElementaryMatrices.lean#L42-L65), suggested clearing a single unit entry and using an actual scalar difference. The map in the paper must preserve congruence at the original points. We use a diagonal unit equal to one there. In characteristic two a third power of the maximal ideal is needed for the approximation.

The argument in math, [A commutator proof in size three](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/LinearGroups/SpecialLinearPerfect.lean#L59-L82), uses a third index. Our matrices have size two, so we use the principle of [The diagonal conjugation identity](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/RepresentationTheory/Weil/Local/SpecialLinearCommutators.lean#L62-L77) with a determinant-one diagonal and scale by a square. Compare [Elementary generation with a residue field](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/Congruence/Elementary.lean#L1170-L1182) and [Surjectivity onto a reduction](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/Congruence/Elementary.lean#L1183-L1205) for the elementary lifting at the other places. The commutator calculation in [A commutator bounds in the bar complex](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Geometry/CommutatorBarBoundary.lean#L31-L45) explains why correction in an abelianization is enough. We require the replacement element to agree in the old abelianization and fix the entire additional triangle. [A change of frame before applying the map](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/HodgeConjecture/HeckeCycles/FixedFrameRationalConjugation.lean#L28-L44) is a useful parallel for choosing the frame before comparing the two maps. A primitive vector in the glued lattice makes the rank-six matrix literally the same for every old level.

### The two projections

The local form of [Double cosets and diagonal entries](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/LocalGL/Iwahori/IwahoriConjugation.lean#L24-L35) and [Conjugacy with a diagonal representative](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/LocalGL/Iwahori/IwahoriConjugation.lean#L43-L64) in zeta-23-lean inspired specifying the pair of endpoints first and keeping its exact common stabilizer. The compact averages used in [The role of compact averaging](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/LocalGL/Iwahori/IwahoriInjective.lean#L111-L130) have no assumed analogue here. Instead of making an infinite sum we lift finite lists of prescribed local operations as in [Lifting a specified local operation](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/LocalGL/TaylorWiles/AuxPlaceOperators.lean#L75-L91) and compare their transports. [Line conditions before and after a Hecke step](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/LocalGL/Iwahori/HeckeOnLineStabiliser.lean#L25-L47) helped isolate the line and the extra scalar. The ordinary top-chain equation sums coefficients over a chamber using a finite support, even though its fibre can be infinite.

## Reproduction

Use Python 3.12 with Git and local clones of the indicated revisions. Run from the directory containing this file.

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The 19 rows in references.csv pin the Git revisions, paths, line ranges and hashes. SHA256SUMS covers all files in this archive except itself. The source checker reads the specified revisions without changing the clones.

Use [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB marks.py --engine path/to/RE2 --out receipts --replay
```

This computes the axis and simultaneous graphs, triangle and square ranks, and rank-two first jets, then verifies the 49 stored rank certificates. Each certificate has to be rejected after a sign change. Replay disables both certificate producers. For production, use a fresh output directory and replace --replay with --native followed by the path to the release encabulator-mcp-native executable. The computations give finite tests of the combinatorics in §7.

## Lean

In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build HeckeAudit
lake env lean HeckeAudit.lean
python -X utf8 -IB check_hecke.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 76 named theorems using one closed NDJSON export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The build used a shared package cache. The portable manifest restores the standard Lake packages directory.

* **HeckeHeight, HeckeCharacter and HeckeTransfer** give the graph integration, character extension and transport.
* **HeckeSpan** deduces generation from the action and character hypotheses and proves the three-step inclusion under the listed lifting conditions.
* **HeckeLocal and HeckeScale** check the rank-two factorization and scaling proof with the pivot and approximation conditions stated explicitly.
* **ProductMarks and HeckeMarks** give the first-jet and conjugation identities.
* **HeckeCommon** handles finite synchronization, passage through the two projections and the cofinal criterion.
* **HeckeReversal** gives the group reversal and odd projection.

The 76 statements include ten from ProductMarks reused in this proof. The remaining 66 are new in this archive. The tree and lattice action, geometric construction, additive homotopies and comparison with Quillen K-theory are on paper. This is a partial result toward rational Beilinson–Soulé.
