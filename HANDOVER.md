# Handover for continuing the proof

**2 January 2027 · Current status.** Strong rational Beilinson–Soulé vanishing remains open in this project, including the general elliptic weight-two case. The December enlargement packets concern enlargement of the group acting on a projective cycle. The finite computations are reproducible. The general theorems are paper arguments awaiting independent review. There is no end-to-end Lean proof.

## One closed point per input · 2 January 2027

[Local fillings](ongoing/six-point/transport/jets/) gives an equivalent question for the stable primitive formulation. Take an ordinary bar cycle on determinant-one matrices over an integral finitely generated $\mathbb Z$-algebra. Apply a prescribed projection. **Is there a maximal ideal at which the shortest fillings stay bounded through all powers of that ideal?** The bound may depend on the input. The fillings need no compatibility.

* [Jets.all_iff](ongoing/six-point/JetTest.lean) proves this equivalence. Failure at the geometric generic point forces costs to diverge at every closed point. [Incidence.all_iff](ongoing/six-point/IncidenceTest.lean) gives an alternative certificate using polynomial equations, their syzygies and one linear system at a residue point.
* For a putative first failure on a curve, every finite jet already vanishes in the required $K$-group. The paper argument gives a uniform logarithmic lower bound for filling size if the generic class survives. The [degree-one control](ongoing/six-point/transport/jets/contact.py) explains why logarithmic upper bounds alone can fail. The challenge is to rule out unbounded cost in the forbidden degree range.

### How to continue

1. Read the [curve proposal](ongoing/six-point/transport/jets/Universal-exclusion.md) and [proof map](ongoing/six-point/transport/jets/). The reduction minimizes transcendence degree across **all** failures. It does not dispose of the Jacobian summand. In particular switching to an uncountable constant field can lose the inductive hypothesis.
2. Fix one input and its [prescribed projection](ongoing/six-point/EdgeTests.lean). A residual filling gives a finite system of face identifications. Compute its relative Jacobian and polynomial syzygies. Show the Jacobian image contains the syzygy kernel, possibly after changing the filling. The [formal iteration](ongoing/six-point/IncidenceLift.lean) handles all later corrections. An arbitrary residue solution can fail at a finite higher order.
3. Alternatively, in stable rank $n$, at one good point of the curve prove a liminf of the cost divided by $\log_2 N$ strictly below $1/(2n^2)$. The estimate uses the effective Nullstellensatz on paper. [Frobenius summation](ongoing/six-point/JetLogBound.lean) gives the order of growth in positive characteristic but no such strict constant.
4. The [reproduction guide](REPRODUCING.md) separates the Python computations, native RE2 replays, Lean exports and external theorems. The [January index](JANUARY.md) gathers alternative routes and their dependencies.

## Other ways to test the same problem

**[A specialization theorem for the trilogarithm](ongoing/six-point/transport/trilogarithm/).** The [six-page proof](ongoing/six-point/transport/trilogarithm/Specialization.pdf) shows the 22-term relation specializes at arbitrary places. The induced map on the kernel of the Bloch differential splits extension along the rational line. The proof in Lean treats all residue characteristics. Injectivity of the retraction is the remaining weight-two test, using the external comparison of Kupers, Rudenko and Sierra.

**[Separately cancelling cycles](ongoing/six-point/transport/Trades.md).** A nonzero class carried by such a chain needs at least 32 orbits in degree four by the Lean bound. The tensor argument on paper raises this to 36. Passing from an ordinary cycle to these representatives can enlarge support.

**[The remaining matrix test](ongoing/six-point/transport/Spectra.md).** [Horn.remaining_ranks_iff](ongoing/six-point/HornAllRanks.lean) reduces the stable primitive formulation to the arithmetic case over $\overline{\mathbb Q}$ and a test in degree $d=2q$ on two matched lists of common rank $n\ge d+1$. Every choice of matches must have a word of length $d$ through $2n^2-1$ with a transcendental eigenvalue to survive. The [examples](ongoing/six-point/transport/spectra.py) show why this condition alone cannot detect nonvanishing. The rank here measures the two matched lists. The ordinary bar cycle test has a different rank bound.

**[Finite coefficient spaces and covers](ongoing/six-point/transport/Colours.md).** The [primitive source](ongoing/six-point/SheetSigned.lean) and a [cofactor argument](ongoing/six-point/CofactorModule.lean) show which representations can detect the class. [Horn.growth_iff](ongoing/six-point/HornGrowth.lean) separates vanishing over the algebraic numbers and restricts the remaining test to groups whose entries have infinite-dimensional span over the prime field. In degree four, building the action from ranks at most two on a cover requires index at least three, and at least four in the normal case.

**[A sufficient common subgroup](ongoing/six-point/transport/Routes.md).** [Horn.weak_iff](ongoing/six-point/HornRoutes.lean) removes the input Adams condition by a fixed sequence of block operations and allows the final matches to come from a virtually free or virtually triangular group. Every compatible subgroup carries the original class before projection. A general construction of the common group is still missing.

**[Two lists and one finite group](ongoing/six-point/transport/FiniteMoves.md).** The new [comparison](ongoing/six-point/ConfigK.lean) identifies positive-degree stable primitives with homology of an explicit complex of signed bases and intertwines the Adams operation. [Horn.criterion](ongoing/six-point/HornCriterion.lean) reduces arbitrary support to two lists of matrices. The rank may grow. The missing implication asks for one finite group of face identifications on the enlarged pair given such a group on its Adams difference. [Proof guide](ongoing/six-point/transport/Comparison.md)

**[One degree per weight](ongoing/six-point/transport/Degrees.md).** The new [Lean equivalence](ongoing/six-point/EdgeTests.lean) asks for ordinary bar fillings on $\mathrm{SL}_2$ in degree four and on $\mathrm{SL}_{2q-1}$ in degree $2q$ for each $q\ge3$. It uses [injectivity of multiplication by the variable](ongoing/six-point/PoleInjection.lean) and [a determinant correction](ongoing/six-point/EdgeSurjection.lean) independent of any lower-weight vanishing. [The finite-field relation test](ongoing/six-point/EdgeExchange.lean) also needs only these degrees. Its ground case over the algebraic numbers remains explicit.

[The 60-page manuscript](ongoing/six-point/transport/paper/Bounded-rank-cycles.pdf) gives the proof of the new reduction. [Source and build instructions](ongoing/six-point/transport/paper/README.md) · [Verification](checks/2027-01-01-transport/README.md)

Start with [the two-term test](ongoing/six-point/transport/Plane.md), then [the configuration tests](ongoing/six-point/transport/Configurations.md). An earlier equivalent residual statement is [TwoCircuits.all_iff](ongoing/six-point/TwoCircuits.lean). The rank-two criterion maps each degree-four bar term to one signed projective pentad or zero. [RayFilling](ongoing/six-point/RayFilling.lean) proves that a six-point filling suffices for this branch. The [rank-three branch](ongoing/six-point/PlaneRank.lean) is now closed. In degree four, either construct the rank-five two-term filling on all ordinary determinant-one rank-two cycles or prove universal projective filling. For higher weights use [BoundaryDegree.Require](ongoing/six-point/EdgeTests.lean).

For the newest support work, read [Amplification](ongoing/six-point/transport/amplification/) and the manuscript. Removing stationary rows in the weight-two calculation leaves three moving labels of lengths $(2,1,1)$. Their shuffles still carry the whole coefficient. Seek a relation on this remaining class. The [Lean index pairing](ongoing/six-point/transport/Index.md) is now applied to adjacent degrees. [PoleTrace](ongoing/six-point/PoleTrace.lean) supplies the compatible lifts.

Start with [Independent outputs](ongoing/six-point/transport/Independent.md). [Twin.circuits_iff](ongoing/six-point/TwinCircuits.lean) tests conjugate copies of one integral circuit. [Spread.rank_iff](ongoing/six-point/SpreadRank.lean) permits a single dependence in a list of finite-field inputs. Both include the ground statement over the algebraic numbers. The uniform dependency bound remains open. The next step is to bound the number of outputs independent modulo fillings of a prescribed size. The proof of [Spread.continuum](ongoing/six-point/SpreadFamily.lean) describes what a counterexample would require.

For a quantitative route with one input at a time start with [Finite](ongoing/six-point/transport/Finite.md) and [FieldTest.all_iff](ongoing/six-point/FieldFinite.lean). The finite-field question uses only one ordinary integral circuit in a single rank per degree. Its prescribed output has fixed rank. The cost of a filling must be bounded uniformly in the size of the finite field. The last section of the guide explains a convergence issue with turning the exact rows of the earlier rational descent manuscript into a finite filling.

Read the [quadratic support test](ongoing/six-point/transport/Newton.md) and [the fixed-rank tests](ongoing/six-point/transport/Stability.md). The [single-cycle route](ongoing/six-point/transport/Rank.md) now has input rank strictly below the degree. The triple route now has a fixed input and exterior rank, and the filling stays in the input group. The [finite-field alternative](ongoing/six-point/ExactResidue.lean) needs only a uniform support bound.

The [one-cycle route](ongoing/six-point/transport/Newton.md) needs no auxiliary witnesses. Use [LowerRanks.simple_iff or LowerRanks.all_iff](ongoing/six-point/RankCircuit.lean) for the ordinary and residual versions. The support factor $d^2$ concerns the prescribed output only. No bound on a filling is known.

For the three-chain formulation use [the transport guide](ongoing/six-point/transport/README.md) and [FixedCircuits.Remaining](ongoing/six-point/FixedCircuits.lean). A nonzero stable class must be detected on one connected component in each of the three primitive directions and both orders of the exterior images. Every finite-index subgroup of a detecting image also detects a class. Contributions from the [stable diagonal image](ongoing/six-point/transport/Torus.md) can be discarded. A direction with only virtually free or [virtually triangularizable](ongoing/six-point/transport/Flags.md) images suffices. The [weight test](ongoing/six-point/transport/Weights.md) now tracks the direction of the original class and rules out ranks below its weight at a first failure. The unrestricted statement and the external Quillen comparison are open.

The [independent-embedding example](ongoing/six-point/transport/Control.md) satisfies the primitive and second witness equations with scalar five at degree four. It has a nonzero volume pairing at every block stage. Any proposed proof needs to identify what it uses specifically about the actual general linear groups or the exterior-square representation.

Run the [new checks](checks/2027-01-01-transport/README.md). The finite-field and qualitative stable tests below are still valid. The support cutoff in the earlier notes has advanced.

## Earlier January reductions

1. Read the [all-weight test](ongoing/six-point/Stable.md) for a route independent of the projective comparison. For even degree $n=2w\ge4$ check a primitive witness and an exterior-square witness at rank $\binom n2$. One needs a **uniform** bound for filling the original cycle at rank $n$. The [formal reduction](ongoing/six-point/Tensor.lean) allows padding unconditionally and states the hypotheses for removing it.
2. For the projective degree-four route see the [exact minima](ongoing/six-point/Descent.md) and [short-cycle reductions](ongoing/six-point/Short.md). The bound by the number of occupied rows fails at 41. The [forest argument](ongoing/six-point/Forest.md) gives a sufficient endpoint estimate and reduces the fixed-length question to finitely many geometric generic inputs. It does not construct fillings on all those components.
3. Run `python -IB tools/check.py --six-point` and see the [verification record](checks/2027-01-01/README.md). The [uniform growth proof guide](ongoing/six-point/Growth.md) maps the first 395 checked statements to their scope. The quantitative diagram count and specialization argument for the logarithmic converse in Stable §§5–6 and the external comparisons still require review.
4. Read the [circuit proofs](ongoing/six-point/Circuits.md) and [Survivors.Remaining and ClosedRemaining](ongoing/six-point/Survivors.lean) for the open assertions. At rational support budget $m$, test only integral circuits in the [surviving range](ongoing/six-point/Growth.md). [AnchorSupport](ongoing/six-point/AnchorSupport.lean) closes $(4,16,2)$ and proves the fixed-rank bound through total support 29. The previous $(4,13,1)$ case has a filling of at most eight terms. The finite-field formulation asks for one bound per budget and weight. The other formulation asks only for a filling at the original rank over each algebraic closure of a finitely generated field. Either assertion implies the all-weight logarithmic estimate in Lean.

5. For the full stable primitive statement, [Full](ongoing/six-point/Full.md) identifies the new [finite-field equivalence](ongoing/six-point/StableBounds.lean) and [qualitative residual test](ongoing/six-point/FullCircuits.lean). These apply in all degrees and permit larger output ranks. A proof of either remaining test would close the repository's stable primitive conjecture. The equivalences themselves do not establish that conclusion.

## December background

1. Read [One extra prime](papers/BS-One-Prime.pdf), pages 10–14, and the [support and verification notes](ongoing/one-prime/README.md). The principal open estimate is below.
2. Run `python -IB tools/check.py --enlargement` from a clean checkout with Python 3.12. This uses the standard library. See [the run record](checks/2026-12-30-enlargement/README.md) for what passed and [reproduction](REPRODUCING.md) to regenerate the inputs or run the Lean audit.
3. To continue the algebraic approach, read [Finite enlargement](papers/BS-Finite-Enlargement.pdf), pages 7–10, then the [seven-column proof](ongoing/finite-enlargement/Seven-columns.md) and [21 exported Lean statements](ongoing/finite-enlargement/statements.txt). The full earlier development is indexed below.

## The six-point growth problem

For an integral cycle of at most $n$ signed pentads over $\mathbb F_q$, count the fewest six-point terms in a rational filling over **the algebraic closure**. Let $B_n(q)$ be the worst of these minima. The proposed sufficient condition for degree-four diagonal generation is

$$
 \text{for every fixed } n,\qquad
 B_n(q)=o\!\left(\frac{\log q}{\log\log q}\right)
 \quad\text{as }q\to\infty\text{ through prime powers}.
$$

The elementary upper bound is $n(q+1)$. The estimate above is **unproved**. The January argument also permits the weaker eventual inequality $B_n(q)\le\log q/\log\log q$ for each fixed $n$. The [joint search](ongoing/six-point/solve.py) allows new faces to cancel across tuples. The [certificates](ongoing/six-point/certificates.jsonl) record the signed orbit partition, extension field, projective realizations and rational coefficients. The remaining task is a proof controlling the cost for every input at fixed length. An algorithm that forces a common distribution across all normalized charts can require at least $p$ points even for [a boundary filled by one term](contributions/one-prime/chart.py).

For $m$ proposed columns, an integral target and total residual strictly below $6^{-m}$, the minor argument on page 13 forces membership in the rational span. Charge **every** new row. Reconstruct the coefficients exactly and verify the full boundary. This test certifies a candidate. A proof still needs uniform control over inputs and field sizes.

The [review notes](ongoing/one-prime/README.md) trace the proposed implications through bounded diagrams, specialization and the projective comparison. With $G=\mathrm{PGL}_2(F)$ the immediate quotient is

$$
 D(F)=H_4(G,\mathbb Q)/\operatorname{im}H_4(F^\times,\mathbb Q).
$$

The growth test first treats algebraically closed fields. For descent to arbitrary fields the manuscript uses the natural comparison with $K_4^{(2)}$, [Exterior webs, Lemma 7.2](papers/Exterior-webs.pdf) and rational transfer. Even a proof for all fields in this bidegree would leave the higher-weight and higher-degree obligations below.

## What enlargement now covers

| Situation | Conclusion in the supplied arguments | Limit |
| --- | --- | --- |
| Two explicit quaternionic lattices | Each old image of dimension 80 or 134 dies after adding one generator. The independent solver starts from old cycles. | Exact finite computations, with geometric interpretation supplied by the [paper](papers/BS-Finite-Enlargement.pdf). |
| Global quaternion division algebra $A/k$, projective group $P=A^\times/k^\times$ compact at every archimedean place | In a splitting field the paper argues $H_4(P,\mathbb Q)=H_2(P,Z_2)=0$. Any finite list of such obstruction classes from one subgroup dies in a common finite enlargement inside $P$. | No uniform generator count. Review finite covers, orientation reversal, stabilizers and the compactness input in [Conrad, Theorem 5.1.1(ii)](https://math.stanford.edu/~conrad/papers/cosetfinite.pdf#page=29). |
| Suitable global $S$-integers, $\Gamma=\mathrm{GL}_2(\mathcal O_S)/\mathcal O_S^\times$ | For any prime element $\pi$, adjoining $\mathrm{diag}(\pi,1)$ reduces the old image to that of the old diagonal units, according to the [paper](papers/BS-One-Prime.pdf). | Count from $\Gamma$. The torus can contribute. Check the cusp, smoothing and transfer steps. |
| Nine rational function field examples | All 40 directions in the four-place arithmetic groups have verified five-place primitives. The torus here has rank three. | A [case-by-case calculation](checks/2026-12-30-enlargement/one-prime-cases.csv), separate from the quantitative conjecture on finite-field pentads. |
| Normal Noetherian domain, each height-one local ring having infinite residue field | The intersection $U$ of the height-one integral projective groups is its own commensurator in $\mathrm{PGL}_2(F)$. | This blocks external finite-index correspondences of $U$. It leaves direct chain constructions open. |

For the split global statement $S$ is finite, nonempty and contains all archimedean places. The ring must be principal, the units must realize all real sign patterns, and $2$ must be a unit in characteristic zero. The proposed source decomposition is $H_4(\Gamma)=\operatorname{im}H_4(T_S)+(1-A_\pi)H_4(\Gamma)$ with **normalized** $A_\pi$. In inclusion coinvariants $A_\pi$ acts as the identity. The [operator check](tools/verify_hecke.py) uses the **unnormalized** neighbour matrix of the nine supplied files. It also checks the primitive differences and rejects altered operators.

### Two distinct minima

The new [seven-column certificates](ongoing/finite-enlargement/README.md) replace 157 and 417 supplied square columns by seven each, retaining 312 and 1,705 old relations respectively. Seven is minimal for **integral generation of every supplied square column with the given slots and old words fixed**. The expanded solutions pass direct matrix verification. Fewer relation words cost more triangle terms. For rational column generation the lower bounds from augmentation are three and two. The minimum for solving one rational input is separate. The earlier **56**-relation minimum concerns the 192-pentad test below.

### Formalization queue

The [new Lean audit](ongoing/finite-enlargement/lean/EnlargementAudit.lean) covers conditional energy, signed prism, exactness, transfer and label arguments. Its [kernel audit](ongoing/finite-enlargement/audit.log) checks 21 named theorems. To connect it to the examples, construct the lattice actions, induce the marked coordinates, prove the cellular and Fox comparisons and certify the finite tables. The one-prime cochain argument, its specialization bounds and the comparison with Quillen K-theory remain unformalized. The [19 project roots](projects/README.md) have different scopes and overlapping names.

## Earlier work and complementary approaches

The [five-bridge note](papers/BS-Five-Bridges.pdf) and [three-place descent](contributions/three-place/BS-Three-Place-Descent.md) address the fixed matrix and small-place geometry. Run `python -IB tools/replay_contributions.py` and see the [earlier checks](checks/2026-12-30/README.md). These approaches are useful when the transport subgroup lies outside the arithmetic hypotheses above.

## The target

For every field $F$, every integer $q>0$ and every $n\ge 2q$, prove $K_n(F)^{(q)}_{\mathbb Q}=0$. The intended weight is the rational Adams eigenspace. The [target sheet](foundation/source/target.md) gives the reindexing with motivic cohomology. The immediate test case is $K_4^{(2)}(\overline{\mathbb Q}(X))_{\mathbb Q}$ for an arbitrary elliptic curve over the algebraic closure of the rationals. A theorem about all curves of this kind would still leave other fields, degrees and weights to consider.

## Background in dependency order

1. Read [Fifty-six relations suffice](papers/Fifty-six.pdf), Sections 1, 3 and 4. Run the [replay](REPRODUCING.md). Then compare the [higher-incidence source note](contributions/BS-Higher-Incidence.md), especially Section 6.
2. Study [Projective cycles and products of trees](papers/Loop-gluing.pdf) for a second approach to the geometric problem. It separates the contribution of the constant field from the apartment map.
3. For the original mixed example read [Quartic fillings](papers/Quartic-fillings.pdf), [the explicit witness](foundation/source/roadmap/mixed-lifts-witness.json) and [the cyclic audit](foundation/source/roadmap/CYCLIC-AUDIT.md). The [archived foundation handover](foundation/source/HANDOVER.md) and [plan](foundation/source/roadmap/PLAN.md) refer to that earlier stage.
4. For a method independent of projective configurations, read [Stable weights](papers/Stable-weights.pdf) and [the binary complex tests](ongoing/binary-pencils/README.md).

## Fixed matrices and three places

| Input available | Conclusion under the paper hypotheses | Further obligation |
| --- | --- | --- |
| The specified 192 pentads and offset-zero gluing | An explicit solution after 56 extra relations, with no change of slots | For a different input, rederive a solution and a lower bound |
| A fixed Fox matrix whose normalized groups are virtually free and $DdT=0$ | A section gives a correction on that matrix | Establish the group condition for the proposed input |
| A fixed matrix with unrestricted groups | The class of $dT$ in the stated Tor group tests existence | Compute the class and prove that it vanishes |
| All true words in the fixed slots | The image of the obstruction in $H_2(H,Z_2)$ tests finite enlargement | Show that this particular class dies without presupposing a filling |
| A three-place cycle satisfying the forest or collision criterion | Its image in the full group vanishes modulo constants | Handle the constant term and check which group and generators are needed |
| A graph circulation for the full outside stabilizer $J$ | Membership in $\ker\Theta_J$ detects a class modulo vertex images for $J$ | Determine the image after further passage to the full group |

For example, the last two rows cannot be used to claim that the original Fox matrix admits a correction. Passing from a subgroup to $J$ may introduce new generators. Converting a bounding chain to a correction may add relations. Conversely, a group that fails the virtually free test may still have a vanishing obstruction for the particular input.

## Detailed results and unresolved steps

### A. The exact relation problem

An ordered triple circulation gives $DT=dF$, where $D$ is a matrix of Fox columns and $F$ is a vector of four-point faces. The desired correction satisfies $dQ=dT$ and $DQ=0$. Writing $V=T-Q$ isolates the requirement for closed triangle coefficients with $DV=dF$. In the 192-pentad test it is impossible to solve this on the original matrix even with arbitrarily many triangle points. The rank defect on the specified 96 rows is 56. A further projected equation gives a lower bound of 57 when every projected column admits the stated common left factor.

The [short construction](contributions/higher-incidence/README.md) uses 57 new words. The [compressed construction](projects/fifty-six/README.md) changes nine of the bridges and uses 56 new words. All 480 generator slots and 422 initial relation columns stay in place. The proof uses a translated-difference identity in the cycle space of a Cayley graph. It verifies a relation count. The words are exceptionally long and the decoder handles them as finite products with powers.

The [five-bridge construction](contributions/five-bridges/README.md) changes indices 53, 11, 42, 47 and 12, numbered from zero in the list of 56 bridges. It reduces the longest raw length from a 3,625-digit integer to a 57-digit integer. The number of triangle terms falls from 9,438 to 9,118. A separate derivation reconstructs the earlier four-row residual from row 16 using 40 translation orbits. The lower bound of three changed bridges applies to this merge method for the given word.

**Where an initial solution can be avoided.** Normalize each connected block of the row and column incidence graph along a spanning tree. If every resulting label group is virtually free, the supplied [section argument](contributions/five-bridges/paper.tex) gives $Q$ directly for arbitrary row widths with $DdT=0$. For a free group the exceptional pair coordinates form a matching. Deleting them embeds the closed pairs in a free module. The tree resolution gives projectivity, and a finite-index average supplies the virtually free case. This is a sufficient condition for the fixed matrix. It has not been shown for general cycle inputs.

**What to test in general.** Use the indexing by entries, so $Z_2$ denotes closed pairs. Let $R=\mathbb Q[H]$ and $D$ act on free right modules. The paper identifies the obstruction as $[dT]$ in $\operatorname{Tor}_1^R(\operatorname{coker}D,Z_2)$. After adjoining all true words in the same generator slots the class maps into $H_2(H,Z_2)$. Show that the particular image vanishes or give a construction that kills it after enlarging the group. Distinguish that task from vanishing of the whole homology group.

**Next mathematical question.** Produce a closed-coefficient solution for an arbitrary projective cycle without starting from one. The compression lemma needs an existing solution. More generally the existence of some finite extension in fixed slots is equivalent to bounding in the coinvariants of the group they generate. This equivalence in Section 1 of the paper is a circularity check for proposed algorithms. A possible line is to construct stabilizing bridges together with an invariant that decreases on the original residual space. Track the projected group-ring equations before applying scalar tests. The [three-entry counterexample](projects/fifty-six/trivalent.json) is a small control.

**Next formalization.** Implement the right Fox derivatives in a group ring over the actual generator alphabet, prove the substitution identity and reflect the sparse equality into Lean. Check the word programs and the rational matrix eliminations independently of the Python checker. The current [29 declarations](projects/fifty-six/statements.txt) prove the algebraic components with explicit hypotheses.

### B. The geometric comparison

For $F=k(X)$ over algebraically closed constants, the loop paper identifies the degree-four configuration obstruction modulo constants with the cokernel of

$$
 \bigwedge^4\big((F^\times/k^\times)\otimes\mathbb Q\big)
 \longrightarrow H_4(Y,\mathbb Q).
$$

Here $Y$ is the ordinary quotient of the restricted product of local lattice trees by the projective linear group. This is a paper argument for review. The [comparison note](foundation/source/campaign6/Comparison.md) explains the external K-theoretic input. The open question is whether every four-cycle in this quotient is generated in homology by apartment cycles. The cases with few places constrain the possible obstruction. They do not prove the surjectivity statement for arbitrary holonomy.

**Three places.** The [supplied note](contributions/three-place/BS-Three-Place-Descent.md) takes the earlier [working calculation](ongoing/three-places/README.md) further. Write $V_4(H)$ for the sum of images of vertex stabilizers. Theorem A injects the quotient by $V_4(H)$ into the finite-support cycle space of a multigraph. Edges come from rank-two pair translations with no endpoint exchange. The forest test applies to the actual support. Theorem B puts the image in the kernel of $\Theta_H$, the map to three-dimensional cubical cycles. It identifies the entire kernel for the full group $J$ fixing the chosen outside vertices. Keep the distinction between an arbitrary subgroup and $J$, and between a class for $J$ and its image for the full projective group.

Theorem C handles pairs transverse outside the three places. It also handles a single reduced collision color by itself, or that color together with transverse pairs when the point class is nontorsion in the indicated Picard group. Multiple collision colors remain a test case. The finite solver expects orbit and lattice data. The [formal slab tests](contributions/three-place/test_cube.py) illustrate why zero incidence alone is insufficient. Neither the graph computation nor the solver establishes general arithmetic orbit recognition.

**Four places.** Revisit the vertical filtration when the active tree product first has dimension four. Degree-four quotient chains can now contribute without passing through vertex stabilizers. Prove an apartment generation statement or control the cokernel directly. Retain the three-place kernel test for proper faces and justify all maps on overlaps. The all-place apartment map is still unresolved.

**Notation warning.** The tree paper indexes chains by dimension, so pentads have degree four. The relation paper indexes by the number of entries, so the same pentads belong to the fifth exterior power. The signed input lists use application order. The group-ring formulas use ordinary matrix products.

**Independent approaches.** The [rank filtration](foundation/source/roadmap/ORBIT.md), [terminal differential](foundation/source/roadmap/TERMINAL-DIFFERENTIAL.md), [rational cover](foundation/source/roadmap/RATIONAL-COVER.md), [four-patch calculation](foundation/source/roadmap/FOUR-PATCHES.md) and [five-regular reduction](foundation/source/roadmap/FIVE-REGULAR.md) provide other starting points. Check the hypotheses on flags, overlaps and homology before combining these arguments.

### C. The original marked problem

The example on $y^2=x^3-x+1$ at $y=2,3,4,6$ has an explicit five-pencil correction and dual checks. [Mixed lifts](foundation/source/roadmap/MIXED-LIFTS.md) gives the precise support and signs. The moving arguments and [first marked test](foundation/source/roadmap/FIRST-TEST.md) still require the geometric and homological inputs stated there. The extension from special supports to arbitrary mixed cycles on one nonempty open set is unresolved. The [signed lifting paper](papers/Signed-lifts.pdf) and the [boundary certificate](projects/boundary-certificate/README.md) preserve two different checks on cancellation. In particular, success for a known six-point boundary does not show that arbitrary cycles are generated by such boundaries.

### D. Higher weights and proof coverage

The [WeightProof model](projects/lean-k-theory/README.md) defines the universal proposition, removes weight one and proves results about stable primitive homology. The comparison with Quillen K-theory is external to this development. The [support work](foundation/source/roadmap/BAR-GROWTH.md) has explicit restrictions. The [binary pencil project](ongoing/binary-pencils/README.md) has 41 checked statements about rank tests and a simultaneous rank-jump example. Try a reduction by exact sequences or ladders before applying the tests. The least-failing-weight specialization argument and the presentation of higher K-theory remain on paper.

Keep track of exactly which comparison theorems are used. In particular one cannot interchange a stable-rank spectral sequence with a motivic one on the strength of matching abutments. See [Kupers and Sierra, Theorem A](https://arxiv.org/pdf/2612.31285#page=1).

## Evidence and provenance

The [reading guide](papers/README.md) and [Lean project index](projects/README.md) locate each source. The [first transfer review](notes/Structural-transfers.md), [second pass](notes/Structural-transfers-II.md) and [third pass](notes/Structural-transfers-III.md) record source-level transfers. The full foundation snapshot has its own [theorem index](foundation/checks/theorems.tsv), [claim crosswalk](foundation/checks/registry.tsv) and [statement export](foundation/checks/statements.txt). The foundational claim registry has its original scope. It does not cover every later result.

For contributions, keep the exact finite fixtures available, give positive and negative tests, state every external theorem used and record the precise closed Lean statement. See [the reproduction guide](REPRODUCING.md) and [contributor notes](CONTRIBUTING.md).
