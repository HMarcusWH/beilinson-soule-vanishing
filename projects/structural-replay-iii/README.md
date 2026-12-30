# Structural transfers III

## What the three repositories changed

This pass addresses rational Beilinson–Soulé vanishing for fields. The target is $K_d^{(q)}(F)_{\mathbb Q}=0$ for every $q>0$ and $d\ge 2q$. The new results concern weight two. The general target and its elliptic degree-four test remain open in this work.

The accompanying paper is *Signed lifts in rational weight two and a complex with two cancellations*. The full replay contains its source and PDF, four earlier manuscripts, a Lean project, a source manifest and the exact computations. Section numbers below refer to the new paper.

I checked 62 ranges in 45 files from the three repositories against pinned Git objects. The guide separates what the original theorem proves, how the technique was used here, and the step the analogy leaves to prove. The three repositories have their own mathematical objects and hypotheses. Their Lean code is not part of the proof dependencies of the new project.

| Question | What the source does | Result here | Remaining test |
|---|---|---|---|
| Can different occurrences of one label move differently? | Keep marked and unmarked sums separately and assign distinct slots. | All 180 mixed positions match. All bridges can be dealt with at the same time. | Six within-part positions remain correlated. |
| Can a signed distribution be prescribed? | Track projections, joint mass and changes preserving a kernel. | For the nine cross positions, unit mass and five independent linear conditions on logarithmic moments suffice. | Control of first moments on the other six falls short of formal symbol cancellation. |
| Does passing to a kernel lose homology? | Prove cycle lifting and boundary reflection separately. | Reorderings generate the full zero-logarithm space. Separating the two cancellations preserves all augmented homology. | Prove exactness of their intersection. |
| Can local paths remove the elliptic obstruction? | Identify when maps out of the affine line are constant. | The new changes split occurrences and allow the triangle product to vary. | No global rational marking on the obstructed graph is assumed. The unrestricted elliptic case is open. |
| Can one iterate to reach every field and weight? | Pass through a telescope or a tower with quantified hypotheses. | This distinguishes a usable induction from one that assumes its conclusion. | A connectivity or annihilation bound for the actual Adams summand is missing. |
| Can Lean certify the conclusion? | Assemble comparisons only after the constituent maps have been specified. | Lean checks the signed marginal theorem and the listed algebraic steps. | The chain comparison with Quillen K-theory and global vanishing remain external. |

## 1. Splitting occurrences and keeping the signs

The useful starting points are [the two-row construction](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L139-L161), [its exact sums](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L174-L189) and [the slot equivalence](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/Matchings/DoubleCounting.lean#L128-L153). In the table proof a signed correction can appear in both rows and disappear in the total. The arithmetic matching proof reconstructs a bijection from an already admissible matching. It needs compatibility and an injective list of the relevant slots.

Here the compatibility check is new. For each of the ten configurations of permutation type $(2,3)$, divide its coefficient of absolute value three into three copies. The three indices are the three remaining marks outside its indexing pair. Each copy receives two triples from configurations of type $(4,1)$. Their incidence, orders and simultaneous inversion signs are verified before any values in a field are substituted. Each of the 180 occurrences appears exactly once. Coarser counts on 60 mixed labels alone would miss this test.

The two triples form a six-cycle and determine a unique cut. The cross labels in this cut, reordered by even and odd matchings, have three row products and three column products equal to one. One of the six equations follows from the other five. Two parallel matching triples determine the third. Lifts of the first two triples give a unique configuration lift by a rational formula. The third triple must still be coordinated across copies. That is the purpose of the signed extensions in §§3–4.

## 2. A signed marginal theorem and a scale correction

The relevant patterns are [joint mass](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Progressions/Probability/CylinderJointMass.lean#L409-L422), [permuting marginals](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Nullstellensatz/DeFinetti/Marginal.lean#L88-L100), [the missing part of a row](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/Places/DegreeExistence/Runs/DualBound.lean#L69-L83) and [a correction that preserves a projection](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/NativeDampedCompletionResidual.lean#L159-L179). Some source results concern nonnegative weights. The new proof uses rational weights of either sign and does not infer positivity from any of those results.

After division by a base lift, the problem on the nine cross entries is a question about an arbitrary abelian group. A rectangle with alternating entries adjusts the first moments. Two rectangles meeting in exactly one cell allow a change with zero mass and first moment at that cell alone. All such changes are generated by the four terms corresponding to $x+y,x,y,0$, with signs $+,-,-,+$. Theorem 3.1 proves sufficiency without a finite-support bound. Lean's **joint_iff** formalizes existence of one finitely supported measure on the actual balanced arrays with the nine given projections.

The other six labels are determined in part by a common scale. Its new correction uses four configurations and leaves seven cross distributions exactly fixed. It changes no cross moment. It adjusts the six remaining moments together by an arbitrary element of the second congruence subgroup after rationalization. This is proved by an inverse change of coordinates, including in characteristic two. Section 7 gives a worked rational example. Corollary 4.2 applies the correction while preserving a joint distribution on one matching.

For the permutation families this suffices to cancel all three bridges per copy, as well as the six mixed positions. After reindexing and averaging over the twelve symmetries, the six within-part contributions can be expressed using a single distinguished marginal. Theorem 6.2 has the factor $-3$. This is an averaged marginal. Treating it as a freely choosable path would discard the other five contributions.

## 3. A different complex in all weight-two degrees

The useful source comparison separates [lifting a cycle](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/DeRham/Comparison/DoubleComplexComparison.lean#L53-L73) from [reflecting a boundary](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/DeRham/Comparison/DoubleComplexComparison.lean#L89-L111). The [augmented row theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/HomologicalAlgebra/DoubleComplex/TotalCohomologyOfExactRows.lean#L478-L489) in gln displays the kernel equalities required at the first column and all later columns.

For a fixed cut let $X$ sum its nine cross symbols, $Y$ the six within-part symbols, $B$ the free space on ordered configurations and $Z=\ker(X+Y)$. A difference of permutations of a configuration belongs to $Z$. Four cuts extract twice an alternating rectangle. Fresh choices of an auxiliary unit remove the exceptional case in which a product has endpoint one. This proves $X(Z)=X(B)=\ker\ell$ at every level, including the augmentation, where $\ell[w]=\log w$ in the rationalized multiplicative group.

The augmented complex of $\ker\ell$ is exact by explicit unit lifting. The two short exact sequences of §5 show that $\ker X$ is augmented exact and $N=\ker X\cap\ker Y\to Z$ induces an isomorphism on homology. The K-theory interpretation uses the earlier comparison on paper.

In degree four the remaining test has a concrete form. Lift an endpoint relation $z\in N_E$ to any $m\in\ker X_0$. Then test
\[
  Y m \in Y\big(\ker X_0\cap\ker(\rho:B_0\longrightarrow B_E)\big).
\]
Here $\rho$ is evaluation at the endpoint. If this succeeds, subtracting the witness produces a lift in $N_0$. The exactness of $\ker X$ alone cannot supply it.

## 4. The elliptic obstruction and global compatibility

The [affine-line factorization](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/AbelianVarieties/Rigidity/JacobianConstantOnAffineLine.lean#L1416-L1438) is about morphisms into an abelian scheme under explicit hypotheses. The [local path argument](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/DifferentialTopology/Handles/LocalPathsInPatches.lean#L142-L158) assumes a product patch and local transport data. The [cocycle identity](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Configuration/FamilyCocycle.lean#L17-L38) has specified transition maps. These results explain three separate checks needed for gluing.

In the earlier height calculation a simultaneous single lift can force an algebraic curve with no admissible rational parametrization. The new construction uses distinct occurrences, four-term changes and signed averages. It does not construct an impossible marked map. Its unresolved condition is a relation on sums of functions. The old obstruction gives no separating functional against all such sums.

## 5. Checks outside the configuration method

### A weight-three criterion

Kupers, Rudenko and Sierra give a separate test. The cokernel of rational-function invariance for $H^1(\Gamma_3)$ is the direct sum, over closed points of the affine line, of $K_4^{(2)}(\kappa(p))/K_4^{(2)}(F)$, with the denominator interpreted by restriction. Universal invariance is equivalent to degree-four vanishing in weight two. [Theorem 10.9](https://arxiv.org/pdf/2606.23863#page=103), [Corollary 10.13 and Theorem 10.14](https://arxiv.org/pdf/2606.23863#page=104)

This gives a way to bypass marked paths. A proof using only rational closed points would test summands that already vanish. A useful independent target is an elimination of a contribution at a closed point of degree greater than one without assuming invariance under the corresponding field extension. There is also a product test. If vanishing fails, some field of the same characteristic has a degree-four by degree-one product that is nonzero and has nontrivial kernel. [Proposition 10.15](https://arxiv.org/pdf/2606.23863#page=105)

### Stable primitives, rank and Adams operations

The earlier project *Stable weights* works with rational primitive stable group homology. It proves weight one in degree at least two in that model. On a primitive class coming from rank $r$ the weights in that proof run from two up to $r$. This controls the upper end of the range. For Beilinson–Soulé, the needed lower end is strictly greater than $d/2$. For instance in degree four an upper bound of two still permits exactly the unresolved weight two.

The Newton identity in [gln's formal power-series argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Algebra/LambdaOperations/AdamsPowerSeries.lean#L55-L76) is useful for constructing operations. It does not imply the needed lower bound. Likewise the [Borel statement in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/BorelStatement.lean#L21-L29) specifies totally complex number fields and a surjectivity premise. Substituting an arbitrary function field into that statement would change its hypotheses. The [universal split-exact construction](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/ConstructionComplete.lean#L303-L320) and [localization proof](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/ConstructionLocalization.lean#L525-L541) concern comparison of models. They do not prove a connectivity estimate on the required rational eigenspace.

The rank spectral sequence has a known slope-two vanishing line over fields. [Kupers–Rudenko–Sierra, §1.6](https://arxiv.org/pdf/2606.23863#page=12) A December 2026 preprint now rules out identifying its second page with the motivic one even for fields. For number fields with at least two conjugate pairs of nonreal embeddings, the rational rank sequence has a nonzero second-page contribution in total degree six and a nonzero second differential. The motivic second page is zero there. This rules out that shortcut while leaving Beilinson–Soulé intact. [Kupers–Sierra, Theorem A](https://arxiv.org/pdf/2612.31285#page=1) The separate counterexamples over Euclidean number rings concern a different class of rings. [Brück–Miller–Piterman](https://arxiv.org/abs/2612.16744)

### An infinite descent test

For the sequential argument in [math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Finiteness/SequentialResolutionVanishing.lean#L52-L73) the coefficient direct limit must already vanish, and [passing to cohomology](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Finiteness/SequentialResolutionVanishing.lean#L90-L106) uses a finiteness hypothesis. In gln, [the tower lemma](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/AdamsTower/LeftComplete.lean#L93-L119) needs upper bounds that fall with the index. The [inductive step](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/AdamsTower/LeftComplete.lean#L120-L141) produces a shifted predecessor at each stage. The [definition of Van](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/AdamsTower/LeftComplete.lean#L16-L16) concerns all shifts **above** a threshold. The requested motivic vanishing concerns shifts **at or below** zero. One would need a dual construction with its own boundedness proof. A mere reindexing does not give that proof.

A precise way to test a proposed descent is to fix a finite-dimensional input subspace and track its image after every enlargement. Showing the limit is zero is equivalent to killing this input after finitely many steps, because each basis vector has a finite witness and a finite collection of stages has a common upper bound. An estimate on the size of the new ambient space alone does not force any of these images to die.

## 6. Source register

The name search used 6,955,850 indexed entries across the three Lean trees. A separate passage search used seven sets of patterns on the source indexes. These figures describe search coverage. The detailed mathematical comparison is restricted to the following ranges.

### HMarcusWH/zeta-23-lean

* 1. [Cancellation in a free group](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/Etale/Relations.lean#L21-L27) in `Relations.lean` (lines 21–27)
* 2. [The extra equivalence needed to pass to cohomology](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Cohomology/Etale/Relations.lean#L28-L32) in `Relations.lean` (lines 28–32)
* 3. [Assumptions for a spectral correction](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Tag/Correction.lean#L25-L41) in `Correction.lean` (lines 25–41)
* 4. [Confinement of the residual term](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Tag/Correction.lean#L118-L140) in `Correction.lean` (lines 118–140)
* 5. [Factoring a functional through partners](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/New/Exchange/BlockPartners.lean#L77-L94) in `BlockPartners.lean` (lines 77–94)
* 6. [Constructing a partner by blocks](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/New/Exchange/BlockPartners.lean#L102-L116) in `BlockPartners.lean` (lines 102–116)
* 7. [Common link and a lifting complement](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/New/Filling/LinkPairing.lean#L242-L267) in `LinkPairing.lean` (lines 242–267)
* 8. [A signed split into two rows](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L139-L161) in `TablePush.lean` (lines 139–161)
* 9. [Marked and unmarked sums and their total](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L174-L189) in `TablePush.lean` (lines 174–189)
* 10. [Divisibility and the additional control hypothesis](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L191-L210) in `TablePush.lean` (lines 191–210)
* 11. [Individual membership of occurrences](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorResidueExhaustion.lean#L61-L74) in `PrimeErrorResidueExhaustion.lean` (lines 61–74)
* 12. [Summing with multiplicity](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/PrimeErrorResidueExhaustion.lean#L77-L95) in `PrimeErrorResidueExhaustion.lean` (lines 77–95)
* 13. [Energy through a preimage](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/CanonicalOneStepDomination.lean#L239-L255) in `CanonicalOneStepDomination.lean` (lines 239–255)
* 14. [One correction preserves the kernel projection](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/NativeDampedCompletionResidual.lean#L159-L179) in `NativeDampedCompletionResidual.lean` (lines 159–179)
* 15. [Iterating the preservation identity](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/NativeDampedCompletionResidual.lean#L181-L197) in `NativeDampedCompletionResidual.lean` (lines 181–197)
* 16. [From integer terms to a finite sum](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/NativeCompletionIntegerKernel.lean#L46-L66) in `NativeCompletionIntegerKernel.lean` (lines 46–66)
* 17. [Uniqueness up to a scalar with constant functions](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Shimura/ThetaGroup/SectionLifts.lean#L188-L195) in `SectionLifts.lean` (lines 188–195)

### HMarcusWH/math

* 18. [Slant and the required twist comparison](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/Modular/MotivicLayer.lean#L226-L244) in `MotivicLayer.lean` (lines 226–244)
* 19. [A point-model calibration](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/Modular/MotivicRegulator.lean#L140-L151) in `MotivicRegulator.lean` (lines 140–151)
* 20. [Relabeling preserves the configuration kernel](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Configuration/CoordinateRelations.lean#L22-L40) in `CoordinateRelations.lean` (lines 22–40)
* 21. [Composition law for family transport](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Configuration/FamilyCocycle.lean#L17-L38) in `FamilyCocycle.lean` (lines 17–38)
* 22. [Marginal total for a matching polytope](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/MatchingEntropy/Entropy.lean#L116-L128) in `Entropy.lean` (lines 116–128)
* 23. [Eventual annihilation of a finite representation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Finiteness/SequentialResolutionVanishing.lean#L52-L73) in `SequentialResolutionVanishing.lean` (lines 52–73)
* 24. [Cohomology needs the finiteness hypothesis](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Finiteness/SequentialResolutionVanishing.lean#L90-L106) in `SequentialResolutionVanishing.lean` (lines 90–106)
* 25. [Exact sequence for the telescope](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Finiteness/SequentialProjectiveTelescope.lean#L159-L175) in `SequentialProjectiveTelescope.lean` (lines 159–175)
* 26. [Injectivity in total degree](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/DeRham/Comparison/DoubleComplexAugmentation.lean#L99-L109) in `DoubleComplexAugmentation.lean` (lines 99–109)
* 27. [Decomposing a cocycle up to a boundary](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/DeRham/Comparison/DoubleComplexComparison.lean#L37-L52) in `DoubleComplexComparison.lean` (lines 37–52)
* 28. [Moving cycles to the augmentation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/DeRham/Comparison/DoubleComplexComparison.lean#L53-L73) in `DoubleComplexComparison.lean` (lines 53–73)
* 29. [Reflecting boundaries](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/DeRham/Comparison/DoubleComplexComparison.lean#L89-L111) in `DoubleComplexComparison.lean` (lines 89–111)
* 30. [Exactness assumptions for a quasi-isomorphism](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/DeRham/Comparison/DoubleComplexComparison.lean#L136-L153) in `DoubleComplexComparison.lean` (lines 136–153)
* 31. [Local holonomy on a product patch](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/DifferentialTopology/Handles/LocalPathsInPatches.lean#L142-L158) in `LocalPathsInPatches.lean` (lines 142–158)
* 32. [Changing pivot charts](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/HilbertScheme/Presentations/MatrixPivot/Overlaps.lean#L80-L96) in `Overlaps.lean` (lines 80–96)
* 33. [Recovering local objects from compatible transitions](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/OpenModule/MatchingRecovery.lean#L168-L183) in `MatchingRecovery.lean` (lines 168–183)
* 34. [Reflecting a bound requires strictness](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/CategoryTheory/BigradedDG/Morita/CofiberBounds.lean#L460-L478) in `CofiberBounds.lean` (lines 460–478)
* 35. [Total joint mass along a removal chain](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Progressions/Probability/CylinderJointMass.lean#L409-L422) in `CylinderJointMass.lean` (lines 409–422)
* 36. [Coupling with a specified projection](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/LowSpaceSubsetSum/Representation/RepresentationSamplerCoupling.lean#L149-L161) in `RepresentationSamplerCoupling.lean` (lines 149–161)
* 37. [Descent of additive maps for split exact input](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/ConstructionComplete.lean#L303-L320) in `ConstructionComplete.lean` (lines 303–320)
* 38. [Localization with an identified kernel](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/ConstructionLocalization.lean#L525-L541) in `ConstructionLocalization.lean` (lines 525–541)
* 39. [The actual range of the Borel bound](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/BorelStatement.lean#L21-L29) in `BorelStatement.lean` (lines 21–29)

### constantterm/gln

* 40. [A lifting criterion using a local unit class](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/SteinbergSymbols/CriticalUnitLevel/UnitClassMap.lean#L55-L74) in `UnitClassMap.lean` (lines 55–74)
* 41. [Relations transported by powers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/PadicPeriodBound/SiegelFamilies/PowerOfFamily/Relations.lean#L52-L72) in `Relations.lean` (lines 52–72)
* 42. [A field-dependent elimination step](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/WittJets/WittPolynomials/Elimination.lean#L111-L126) in `Elimination.lean` (lines 111–126)
* 43. [Uniformity after excluding small characteristics](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/WittJets/WittPolynomials/Elimination.lean#L127-L148) in `Elimination.lean` (lines 127–148)
* 44. [Matching across a cyclic extension](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/AutomorphicForms/Descent/SplitTowers.lean#L162-L178) in `SplitTowers.lean` (lines 162–178)
* 45. [Constructing distinct slots](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/Matchings/DoubleCounting.lean#L128-L153) in `DoubleCounting.lean` (lines 128–153)
* 46. [Counting triples with a uniqueness hypothesis](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/Matchings/DoubleCounting.lean#L199-L223) in `DoubleCounting.lean` (lines 199–223)
* 47. [Greedy matching under compatibility conditions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/DiagonalArgument/Rearrangement/Placement/GreedyMatching.lean#L125-L146) in `GreedyMatching.lean` (lines 125–146)
* 48. [A precise descent condition after taking powers](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/PrimeToPHomForm/Frame.lean#L130-L147) in `Frame.lean` (lines 130–147)
* 49. [A kernel defined using later maps](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/MainTheorem/Robustness/QuotientComparison/Sums/EventualRowKernel.lean#L35-L56) in `EventualRowKernel.lean` (lines 35–56)
* 50. [Bounded double complex with exact rows](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/HomologicalAlgebra/DoubleComplex/TotalCohomologyOfExactRows.lean#L380-L396) in `TotalCohomologyOfExactRows.lean` (lines 380–396)
* 51. [The augmented row comparison](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/HomologicalAlgebra/DoubleComplex/TotalCohomologyOfExactRows.lean#L478-L489) in `TotalCohomologyOfExactRows.lean` (lines 478–489)
* 52. [Multipliers that kill cone cohomology](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/Families/UnitTorsion/KillingCohomology.lean#L193-L207) in `KillingCohomology.lean` (lines 193–207)
* 53. [Bijection via cocycles and naturality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/EquivariantCochains/BijectivityViaCocycles.lean#L315-L328) in `BijectivityViaCocycles.lean` (lines 315–328)
* 54. [Factoring an affine-line map through a point](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/AbelianVarieties/Rigidity/JacobianConstantOnAffineLine.lean#L1416-L1438) in `JacobianConstantOnAffineLine.lean` (lines 1416–1438)
* 55. [Public statement with the abelian scheme hypotheses](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/AbelianVarieties/Rigidity/JacobianConstantOnAffineLine.lean#L1503-L1510) in `JacobianConstantOnAffineLine.lean` (lines 1503–1510)
* 56. [Marginals and permutations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Nullstellensatz/DeFinetti/Marginal.lean#L88-L100) in `Marginal.lean` (lines 88–100)
* 57. [Recovering a missing row mass](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/Places/DegreeExistence/Runs/DualBound.lean#L69-L83) in `DualBound.lean` (lines 69–83)
* 58. [The separate dual inequality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/Places/DegreeExistence/Runs/DualBound.lean#L107-L120) in `DualBound.lean` (lines 107–120)
* 59. [Newton identities under addition and negation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Algebra/LambdaOperations/AdamsPowerSeries.lean#L55-L76) in `AdamsPowerSeries.lean` (lines 55–76)
* 60. [Exactness for simplicial fibres](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/AdamsTower/Devissage.lean#L124-L142) in `Devissage.lean` (lines 124–142)
* 61. [Vanishing along a tower of falling upper bounds](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/AdamsTower/LeftComplete.lean#L93-L119) in `LeftComplete.lean` (lines 93–119)
* 62. [Induction by distinguished triangles](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/AdamsTower/LeftComplete.lean#L120-L141) in `LeftComplete.lean` (lines 120–141)

## 7. Reproduction



Use Python 3.12 with Git and local clones of the indicated revisions. Run from the directory containing this file.

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The 62 rows in references.csv pin the Git revisions, paths, line ranges and hashes. SHA256SUMS covers all files in this archive except itself. The source checker reads the specified revisions without changing the clones.

Use [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB grids.py --engine path/to/RE2 --out proofs --replay
```

The script first reconstructs the symbolic labels, vertex permutations and partner assignments. It then checks 60 disjoint pairs, all cuts, three symmetry orbits, the finite signed marginal matrices and the distinct-slot matching. The 46 RE2 certificates were produced with the native engine, checked with its independent Python replay and tested against altered inputs. For fresh production use a new directory and replace --replay with --native followed by the path to the release encabulator-mcp-native executable. The two logs should be identical. The direct arithmetic tests of the scale correction are separate from these linear certificates.

## 8. Lean




In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build GridAudit
lake env lean GridAudit.lean
python -X utf8 -IB check_grid.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 101 named statements using a closed export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The portable manifest restores the standard Lake packages directory.

The main signed measure theorem is **BeilinsonSoule.Grids.joint_iff** in GridMoments.lean. It states a necessary and sufficient condition for a mass-one signed distribution on balanced arrays over any abelian group. The quantified additive maps detect the full rational logarithmic moment.

* GridMatch, GridScale and GridTrace treat the two matching triples, the unique scale, reciprocity and the trace identities.
* GridBoxes, GridIsolate, GridClean, GridMarginals, GridMeasures and GridMoments prove the signed marginal theorem.
* GridParameters and GridCorrection check the inverse coordinate identities and the scale ratios.
* GridCuts and GridCauchy check extraction of rectangles, removal of an exceptional product and extension to an additive function.
* GridSimul proves the linear algebra for the residual test, cycle movement and boundary movement under the indicated hypotheses.

The actual two-point rings, the full homological comparison, the permutation argument and the identification with Quillen K-theory are outside this Lean export. No theorem here asserts the still-missing vanishing. This project uses the main research repository's Lean version and pinned mathlib revision. It can be built separately.