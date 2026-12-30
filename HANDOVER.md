# Handover for continuing the proof

**Status on 30 December 2026.** The general field statement and the elliptic weight-two case are open in this work. The manuscripts are research drafts. The most recent completed calculation is an exact minimum for a specified relation problem.

**Resume here.** Run `python -IB tools/check.py --replay` from the repository root and compare the [published checkout logs](checks/2026-12-30/README.md). The latest unfinished argument is in [Three places and the graph of point orbits](ongoing/three-places/README.md). First check the height comparison for a subgroup without a common opposite, then derive the signed map for a graph cycle. Keep the 56-relation input as a regression test.

## The target

For every field $F$, every integer $q>0$ and every $n\ge 2q$, prove $K_n(F)^{(q)}_{\mathbb Q}=0$. The intended weight is the rational Adams eigenspace. The [target sheet](foundation/source/target.md) gives the reindexing with motivic cohomology. The immediate test case is $K_4^{(2)}(\overline{\mathbb Q}(X))_{\mathbb Q}$ for an arbitrary elliptic curve over the algebraic closure of the rationals. A theorem about all curves of this kind would still leave other fields, degrees and weights to consider.

## What to open first

1. Read [Fifty-six relations suffice](papers/Fifty-six.pdf), Sections 1, 3 and 4. Run the [replay](REPRODUCING.md). Then compare the [higher-incidence source note](contributions/BS-Higher-Incidence.md), especially Section 6.
2. Study [Projective cycles and products of trees](papers/Loop-gluing.pdf) for a second approach to the geometric problem. It separates the contribution of the constant field from the apartment map.
3. For the original mixed example read [Quartic fillings](papers/Quartic-fillings.pdf), [the explicit witness](foundation/source/roadmap/mixed-lifts-witness.json) and [the cyclic audit](foundation/source/roadmap/CYCLIC-AUDIT.md). The [archived foundation handover](foundation/source/HANDOVER.md) and [plan](foundation/source/roadmap/PLAN.md) refer to that earlier stage.
4. For a method independent of projective configurations, read [Stable weights](papers/Stable-weights.pdf) and [the binary complex tests](ongoing/binary-pencils/README.md).

## Current results and unresolved steps

### A. The exact relation problem

An ordered triple circulation gives $DT=dF$, where $D$ is a matrix of Fox columns and $F$ is a vector of four-point faces. The desired correction satisfies $dQ=dT$ and $DQ=0$. Writing $V=T-Q$ isolates the requirement for closed triangle coefficients with $DV=dF$. In the 192-pentad test it is impossible to solve this on the original matrix even with arbitrarily many triangle points. The rank defect on the specified 96 rows is 56. A further projected equation gives a lower bound of 57 when every projected column admits the stated common left factor.

The [short construction](contributions/higher-incidence/README.md) uses 57 new words. The [compressed construction](projects/fifty-six/README.md) changes nine of the bridges and uses 56 new words. All 480 generator slots and 422 initial relation columns stay in place. The proof uses a translated-difference identity in the cycle space of a Cayley graph. It verifies a relation count. The words are exceptionally long and the decoder handles them as finite products with powers.

**Next mathematical question.** Produce a closed-coefficient solution for an arbitrary projective cycle without starting from one. The compression lemma needs an existing solution. More generally the existence of some finite extension in fixed slots is equivalent to bounding in the coinvariants of the group they generate. This equivalence in Section 1 of the paper is a circularity check for proposed algorithms. A possible line is to construct stabilizing bridges together with an invariant that decreases on the original residual space. Track the projected group-ring equations before applying scalar tests. The [three-entry counterexample](projects/fifty-six/trivalent.json) is a small control.

**Next formalization.** Implement the right Fox derivatives in a group ring over the actual generator alphabet, prove the substitution identity and reflect the sparse equality into Lean. Check the word programs and the rational matrix eliminations independently of the Python checker. The current [29 declarations](projects/fifty-six/statements.txt) prove the algebraic components with explicit hypotheses.

### B. The geometric comparison

For $F=k(X)$ over algebraically closed constants, the loop paper identifies the degree-four configuration obstruction modulo constants with the cokernel of

$$
 \bigwedge^4\big((F^\times/k^\times)\otimes\mathbb Q\big)
 \longrightarrow H_4(Y,\mathbb Q).
$$

Here $Y$ is the ordinary quotient of the restricted product of local lattice trees by the projective linear group. This is a paper argument for review. The [comparison note](foundation/source/campaign6/Comparison.md) explains the external K-theoretic input. The open question is whether every four-cycle in this quotient is generated in homology by apartment cycles. The cases with few places constrain the possible obstruction. They do not prove the surjectivity statement for arbitrary holonomy.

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
