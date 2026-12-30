# Handover for continuing the proof

**Status on 30 December 2026.** The general field statement and the elliptic weight-two case are open in this work. The manuscripts are research drafts. The latest construction attains the exact minimum for the 192-pentad example with five changed bridges.

**Resume here.** Start with [Five changes suffice](papers/BS-Five-Bridges.pdf), pages 2 and 6, and [Three places and the graph of projective pairs](contributions/three-place/BS-Three-Place-Descent.md), Sections 3–6. Run `python -IB tools/replay_contributions.py` from the repository root. Read the [reproduction guide](REPRODUCING.md) for regeneration and the [verification record](checks/2026-12-30/README.md) for the scope of the runs.

**Next mathematical tasks.** Test the class of $dT$ for normalized transport groups beyond the virtually free case. On the curve side, determine which graph cycles survive the three-dimensional cubical map, then control the additional quotient cycles that occur at four places. These tasks have different hypotheses. A smaller word program for one input does not establish a general generation theorem.

## The target

For every field $F$, every integer $q>0$ and every $n\ge 2q$, prove $K_n(F)^{(q)}_{\mathbb Q}=0$. The intended weight is the rational Adams eigenspace. The [target sheet](foundation/source/target.md) gives the reindexing with motivic cohomology. The immediate test case is $K_4^{(2)}(\overline{\mathbb Q}(X))_{\mathbb Q}$ for an arbitrary elliptic curve over the algebraic closure of the rationals. A theorem about all curves of this kind would still leave other fields, degrees and weights to consider.

## Background in dependency order

1. Read [Fifty-six relations suffice](papers/Fifty-six.pdf), Sections 1, 3 and 4. Run the [replay](REPRODUCING.md). Then compare the [higher-incidence source note](contributions/BS-Higher-Incidence.md), especially Section 6.
2. Study [Projective cycles and products of trees](papers/Loop-gluing.pdf) for a second approach to the geometric problem. It separates the contribution of the constant field from the apartment map.
3. For the original mixed example read [Quartic fillings](papers/Quartic-fillings.pdf), [the explicit witness](foundation/source/roadmap/mixed-lifts-witness.json) and [the cyclic audit](foundation/source/roadmap/CYCLIC-AUDIT.md). The [archived foundation handover](foundation/source/HANDOVER.md) and [plan](foundation/source/roadmap/PLAN.md) refer to that earlier stage.
4. For a method independent of projective configurations, read [Stable weights](papers/Stable-weights.pdf) and [the binary complex tests](ongoing/binary-pencils/README.md).

## Which conclusion can be used where?

| Input available | Conclusion under the paper hypotheses | Further obligation |
| --- | --- | --- |
| The specified 192 pentads and offset-zero gluing | An explicit solution after 56 extra relations, with no change of slots | For a different input, rederive a solution and a lower bound |
| A fixed Fox matrix whose normalized groups are virtually free and $DdT=0$ | A section gives a correction on that matrix | Establish the group condition for the proposed input |
| A fixed matrix with unrestricted groups | The class of $dT$ in the stated Tor group tests existence | Compute the class and prove that it vanishes |
| All true words in the fixed slots | The image of the obstruction in $H_2(H,Z_2)$ tests finite enlargement | Show that this particular class dies without presupposing a filling |
| A three-place cycle satisfying the forest or collision criterion | Its image in the full group vanishes modulo constants | Handle the constant term and check which group and generators are needed |
| A graph circulation for the full outside stabilizer $J$ | Membership in $\ker\Theta_J$ detects a class modulo vertex images for $J$ | Determine the image after further passage to the full group |

For example, the last two rows cannot be used to claim that the original Fox matrix admits a correction. Passing from a subgroup to $J$ may introduce new generators. Converting a bounding chain to a correction may add relations. Conversely, a group that fails the virtually free test may still have a vanishing obstruction for the particular input.

## Current results and unresolved steps

### A. The exact relation problem

An ordered triple circulation gives $DT=dF$, where $D$ is a matrix of Fox columns and $F$ is a vector of four-point faces. The desired correction satisfies $dQ=dT$ and $DQ=0$. Writing $V=T-Q$ isolates the requirement for closed triangle coefficients with $DV=dF$. In the 192-pentad test it is impossible to solve this on the original matrix even with arbitrarily many triangle points. The rank defect on the specified 96 rows is 56. A further projected equation gives a lower bound of 57 when every projected column admits the stated common left factor.

The [short construction](contributions/higher-incidence/README.md) uses 57 new words. The [compressed construction](projects/fifty-six/README.md) changes nine of the bridges and uses 56 new words. All 480 generator slots and 422 initial relation columns stay in place. The proof uses a translated-difference identity in the cycle space of a Cayley graph. It verifies a relation count. The words are exceptionally long and the decoder handles them as finite products with powers.

The [new construction](contributions/five-bridges/README.md) changes indices 53, 11, 42, 47 and 12, numbered from zero in the list of 56 bridges. It reduces the longest raw length from a 3,625-digit integer to a 57-digit integer. The number of triangle terms falls from 9,438 to 9,118. A separate derivation reconstructs the earlier four-row residual from row 16 using 40 translation orbits. The lower bound of three changed bridges applies to this merge method for the given word.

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
