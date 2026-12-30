# Which mathematics is already in Lean?

This project continues the [research repository at PR 64](https://github.com/HMarcusWH/beilinson-soule-encabulator/tree/82de364c52b31b5dee701f2e5e9312b6f3e7c33e). The starting point has 12 Lean source files containing 51 named theorems. All twelve paths still exist. Eleven source files are unchanged. The twelfth, the import list, now loads the older campaign modules and the new work.

The **mathematical proof of Beilinson–Soulé vanishing is incomplete**. The build checks statements in Lean. In particular a theorem with an input about a structure does not prove that the structure describes the motivic groups of a field. Likewise, checking a matrix identity need not identify the matrix with the full geometric problem.

## Where the original results enter

| Original result | What Lean proves | What is still external |
|---|---|---|
| Theorem A and the one-variable step | [BS.theoremA](BSSkeleton.lean) for finitely many variables under the line and weight-one hypotheses. | Localization, homotopy invariance, field interpretation and passage to arbitrary sets of variables. |
| Theorem H | [BS.theoremH and BS.theoremH_weight2](BSSkeleton.lean) deduce abstract vanishing from the curve input using the hypotheses in CurveSetting. | The curve input itself, motivic realization, and the other direction of the equivalence. |
| Necessity of further input | [BS.hyp_needed and BS.fake_h1_fails](BSCountermodel.lean) exhibit a countermodel to a purely structural deduction. | This model does not give a field violating the conjecture. |
| Campaign 3 exclusions and contraction | [BSLinear](BSLinear.lean) proves no detection, transferred control, linear separation and the implication from a contraction. | Construction of a contraction on the full geometric complex. |
| Campaigns 4, 5, 6 and 19 | [Cone](../campaign4/Cone.lean), [Lift](../campaign5/Lift.lean), [Triangle](../campaign6/Triangle.lean) and [Reduced](../campaign19/Bridge.lean) prove the chain identities and conditional implications. | Descent to the geometric quotient and existence of the required choices. |
| Campaigns 13, 14 and 15 | [Descent](../campaign13/Descent.lean), [Incidence](../campaign14/Incidence.lean) and [ShortCut](../campaign15/Descent.lean) give induction, counting and signed splitting. | Existence of a shortening step for arbitrary input. |
| Mixed terms | [mixed_terms_of_tame](BeilinsonSoule/MixedTerms.lean) proves the implication with the displayed symbol hypotheses. | The tame maps and the remaining unmixed terms. |
| Degree two, split cubics, specialization and cyclic descent | The calculations and arguments in the roadmap are used in their stated ranges. | These written results have no complete formal proofs in the project. The word “formal” in a formal symbol identity is not a Lean verification label. |
| Cubic rows, circuits and moving pencils | [The forty-vertex calculation](BeilinsonSoule/CircuitPeriods.lean) proves necessity and sufficiency of seven parity tests. [Signed orbits](BeilinsonSoule/CircuitOrbit.lean) treats the rational quotient. | The original chart enumeration, passage from projective lists to actual elliptic pencils, geometric variation, moving and the comparison with motivic groups. |

## Continuing the argument

The [signed cube](BeilinsonSoule/Cube.lean), [marked correction](BeilinsonSoule/Marked.lean) and [exterior rows](BeilinsonSoule/FullRows.lean) address the simultaneous equations. The [reflection calculation](BeilinsonSoule/Reflection.lean) and [correction on four entries](BeilinsonSoule/AngleFour.lean) act on explicitly specified functions. A global compatible correction for the remaining cubic rows is still missing.

On the all-weight route the [one-simplex transfer](BeilinsonSoule/BarTransfer.lean) and [uniform filling in a range](BeilinsonSoule/BarSelector.lean) start with rational bar chains of an arbitrary group. The [last-page calculation](BeilinsonSoule/LastPage.lean) and [orbit tensors](BeilinsonSoule/OrbitTensor.lean) are parts of a proposed reduction. No Lean theorem here shows that the motivic comparison or the remaining vanishing holds for all fields.

[UnshufflePrism](BeilinsonSoule/UnshufflePrism.lean) connects the two-copy signed rule to the power operation. [SpinWeight](BeilinsonSoule/SpinWeight.lean) proves the resulting factor four for determinant-one two-by-two matrix families. [HankelMinimal](BeilinsonSoule/HankelMinimal.lean) proves that the finite sample test is equivalent to existence of a filling at the proposed rank. [HankelOrbit](BeilinsonSoule/HankelOrbit.lean) supplies a necessary return along any invertible word. [ScalarSpectra](BeilinsonSoule/ScalarSpectra.lean) proves the three-marginal replacement for lists of eigenvalues satisfying the determinant equation. The representation comparison, cost formula, compactness and existence of a uniform bound are outside these Lean proofs. [The gln audit](../roadmap/GLN.md) is a source review. No external gln theorem is needed for this build.

[SixLabels](BeilinsonSoule/SixLabels.lean), [SixEquation](BeilinsonSoule/SixEquation.lean), [SixSymmetry](BeilinsonSoule/SixSymmetry.lean) and [SixPencil](BeilinsonSoule/SixPencil.lean) give the moment identity, two field equations, permutations from the five moves and the pencil calculation. [SixCocycle](BeilinsonSoule/SixCocycle.lean), [SixDistribution](BeilinsonSoule/SixDistribution.lean) and [SixDiameter](BeilinsonSoule/SixDiameter.lean) integrate the abstract symmetric cocycle and prove the diameter reduction including the converse for moments. The geometric comparison and surjectivity question are described in [the note](../roadmap/SIX-LABELS.md).

[FareyDescent](BeilinsonSoule/FareyDescent.lean), [FareySymbol](BeilinsonSoule/FareySymbol.lean), [FareyFit](BeilinsonSoule/FareyFit.lean), [ProjectiveLine](BeilinsonSoule/ProjectiveLine.lean), [ProjectiveCochains](BeilinsonSoule/ProjectiveCochains.lean) and [InvolutionFit](BeilinsonSoule/InvolutionFit.lean) prove [simultaneous correction](../roadmap/FAREY.md) at all transcendental involution parameters with infinity and the full alternating cochain conditions.

[SkewFlows](BeilinsonSoule/SkewFlows.lean), [TetrahedronFlow](BeilinsonSoule/TetrahedronFlow.lean), [FourPatches](BeilinsonSoule/FourPatches.lean) and [PatchAverage](BeilinsonSoule/PatchAverage.lean) prove the skew splitting, cancellation with triple compatibility and the finite-group averaging lemma. [The field argument](../roadmap/FOUR-PATCHES.md) supplies the hypotheses on paper.

The nine [coordinate modules](../roadmap/LOCAL-SYMBOLS.md#5-checks-and-scope) cover normalization, boundaries, prism signs, substitutions, filtration controls, Dennis–Stein identities, gluing and uniqueness of the mixed correction. The field comparison, logarithmic coefficient formula and completion test remain paper arguments.

[CoverCones](BeilinsonSoule/CoverCones.lean), [CoverBasis](BeilinsonSoule/CoverBasis.lean), [CoverLift](BeilinsonSoule/CoverLift.lean) and [CoverComparison](BeilinsonSoule/CoverComparison.lean) check the Čech comparison for finite families from the stated local exactness and support assumptions. [The comparison on fields](../roadmap/RATIONAL-COVER.md) is on paper.

[DepthPair](BeilinsonSoule/DepthPair.lean), [DepthLine](BeilinsonSoule/DepthLine.lean), [DepthOrders](BeilinsonSoule/DepthOrders.lean) and [DepthTransfer](BeilinsonSoule/DepthTransfer.lean) prove the two- and four-term identities, the order estimates given the approximation inputs and the transfer on a fixed list of coefficients. [Place moving](../roadmap/PLACE-MOVING.md) supplies the field and cover hypotheses.

[CoverFresh](BeilinsonSoule/CoverFresh.lean) proves simultaneous avoidance in arbitrary projective charts from the outside witnesses and the affine interpolation conditions on the source. It includes poles in the exceptional set. [The finite-variable comparison](../roadmap/VARIABLES.md) supplies the subfields, approximations and homological applications.

[WebJets](BeilinsonSoule/WebJets.lean) treats the leading moment equations. [WebPlanes](BeilinsonSoule/WebPlanes.lean) and [WebRecovery](BeilinsonSoule/WebRecovery.lean) handle the signed normal form and the ratio identities. [WebChange](BeilinsonSoule/WebChange.lean) proves cancellation to arbitrary order from the projected equations and solves the integral chart for every parameter. The curve fields, formal substitutions and [five-regular representatives](../roadmap/FIVE-REGULAR.md) are paper arguments.

[ProjectiveLie](BeilinsonSoule/ProjectiveLie.lean) isolates each block of a family of traceless matrices. [ProjectiveSphere](BeilinsonSoule/ProjectiveSphere.lean) computes the determinant and boundary identities from the three integral tests. [ProjectiveRetract](BeilinsonSoule/ProjectiveRetract.lean) reflects boundaries under compatible local retractions and the length-five comparison. The integral construction, the field invariants and group homology are treated in [the projective family](../roadmap/PROJECTIVE-PATCHES.md).

[PencilTable](BeilinsonSoule/PencilTable.lean) encodes the 450 signed edges. [PencilPaths](BeilinsonSoule/PencilPaths.lean) proves the sharp support and erasure thresholds. [PencilFlow](BeilinsonSoule/PencilFlow.lean) verifies conservation by an integral coefficient argument. [PencilEnergy](BeilinsonSoule/PencilEnergy.lean) gives sharp rational energy bounds. [The graph replay](../roadmap/PENCIL-NETWORK.md) links this specific table to the marked lists outside Lean.

[MovingFaces](BeilinsonSoule/MovingFaces.lean) and [MovingStar](BeilinsonSoule/MovingStar.lean) give deletion, transport and the triangle calculation. The free list complex and the quotient by adjacent swaps and simultaneous translates lead to [MovingTerminal](BeilinsonSoule/MovingTerminal.lean). It proves the [two-letter criterion](../roadmap/UNPAIRED.md) with arbitrary generators, for every nonempty set with a group action. The theorem is an equivalence. Vanishing for projective actions, the field interpretations, and the step from the original graphs to terminal cycles are outside this result. [CoverDimension](BeilinsonSoule/CoverDimension.lean) verifies the same-triangle correction from the [regular-family](../roadmap/REGULAR-PATCHES.md) saturation hypothesis.

[PlaneHeight](BeilinsonSoule/PlaneHeight.lean) and [PlaneProjection](BeilinsonSoule/PlaneProjection.lean) prove the recursive primitive and the repeated-fibre cancellations from [the plane argument](../roadmap/PLANE-SWITCHES.md). [RulingNumbers](BeilinsonSoule/RulingNumbers.lean), [RulingFree](BeilinsonSoule/RulingFree.lean), [RulingReflection](BeilinsonSoule/RulingReflection.lean) and [RulingDiagram](BeilinsonSoule/RulingDiagram.lean) give the numerical incidence bounds, the free group correction, the five changes and the comparison of quotient tests. The [geometric resolution and the group homology interpretation](../roadmap/RULING-RESOLUTION.md) are on paper. In particular the diagram hypotheses and the vanishing of map (8) are not discharged in Lean.

[RulingForgetting](BeilinsonSoule/RulingForgetting.lean), [RulingStabilizers](BeilinsonSoule/RulingStabilizers.lean) and [RulingMoments](BeilinsonSoule/RulingMoments.lean) formalize the diagram comparison, local two-blowup chart, simultaneous adjustment in the group and the operator proof for three factors in [the relative test](../roadmap/RELATIVE-CENTRES.md). The group maps, geometric inputs and the parity decomposition of the tensor coinvariants are specified on paper.

[RulingDifferences](BeilinsonSoule/RulingDifferences.lean) integrates a symmetric third difference and proves the equivalence of the three conditions on a scalar family with a single normal formula. [RulingKoszul](BeilinsonSoule/RulingKoszul.lean) proves the operator identities for two deletions and a reflection, including the kernel test and enlarged spanning result under the lifting hypothesis. See [Rational inertia](../roadmap/INERTIA.md) for the application on paper.

[MovingCommon](BeilinsonSoule/MovingCommon.lean) combines [MovingTriangles](BeilinsonSoule/MovingTriangles.lean) and [MovingOdd](BeilinsonSoule/MovingOdd.lean) to test simultaneous affine and inversion lifts. [LineGroup](BeilinsonSoule/LineGroup.lean) and [MovingProjective](BeilinsonSoule/MovingProjective.lean) apply the test to actual projective transformations. [SmallRelations](BeilinsonSoule/SmallRelations.lean) bounds the names required for a relation in an invariant submodule. See [the families](../roadmap/AFFINE-FAMILIES.md) for the numerical application and its limitations.

## How to verify

Keep the seven sibling campaign directories beside this directory. Use Lean 4.35.0 and the pinned dependency manifest. From here run

```sh
lake exe cache get
lake build
python -X utf8 -IB verify_incidence.py ../../check-new
```

The two default roots are [BeilinsonSoule](BeilinsonSoule.lean) and [BSCountermodel](BSCountermodel.lean). The second must be compiled independently because the older countermodel declares its own copy of `BS.CurveSetting`. The two exports overlap in their imported libraries. Their declaration counts cannot be added to count distinct mathematical results.

[The verifier](verify_incidence.py) matches named theorems to compiler definition sites. It checks that all sources belong to one of the two import closures and compares each complete export against the names printed by Nanoda. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. It also runs Lean's paranoid checker. The output `theorems.tsv` links each theorem, including private lemmas, to the source file and line. The precise hypotheses are in `statements.txt`.

The number of declarations cannot be used as a percentage of the conjecture proved. The historical claim registry includes five entries labelled formally verified. It records only part of the repository's history and has not been changed.
