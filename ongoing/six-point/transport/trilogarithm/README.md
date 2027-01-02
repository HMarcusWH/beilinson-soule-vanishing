# Specialization of the trilogarithm

[Read the paper](Specialization.pdf) · [LaTeX source](Specialization.tex) · [Proof entry point](../../TrilogLine.lean)

The map on symbols sends a unit to the symbol of its residue and everything else to zero. This respects the **22-term relation** over arbitrary residue characteristics. It supplies the specialization requested in [Kupers–Rudenko–Sierra, Remark 10.10](https://arxiv.org/pdf/2606.23863#page=104), using their presentation theorem. The symmetric formula is due to [Gangl, §3.1.2](https://arxiv.org/pdf/math/0207222#page=4). The homogeneous coordinates keep the information needed when the common sum vanishes.

## What is checked

* [Coordinates](../../TrilogCoordinates.lean) prove the equivalence with the cyclic presentation. [Reduction](../../TrilogIdentity.lean) handles the zero, pole and unit cases. [Specialization](../../TrilogQuotient.lean) descends to the actual quotient and splits on a residue section.
* [Pentagons](../../TrilogPentagons.lean) and [twelve five-term identities](../../TrilogLogarithms.lean) verify descent of the differential. [Characters](../../TrilogCharacters.lean) extend the residue rule on units. [Cohomology](../../TrilogCohomology.lean) restricts specialization to the kernel.
* [The rational line](../../TrilogLine.lean) gives `Trilog.evaluation_zero` and `Trilog.homotopy_iff`. A specialization at any rational point is a retraction. The scalar extension is surjective exactly when this retraction is injective.

**Still open.** Prove that the specialization is injective on the differential kernel for all fields. By [Theorem 10.9 and Corollary 10.13](https://arxiv.org/pdf/2606.23863#page=103), this would settle the weight-two degree-four problem. Those comparisons and the identification with the usual presentations are external. The [proof plan for the generation problem](../../../../foundation/source/campaign22/PLAN.md) explains the remaining obstruction.

## Replay

From this directory run `python -IB differential.py`. The script multiplies Laurent monomials, clears denominators in the five-term equations and checks the resulting polynomial identities after substituting for all three auxiliary polynomials. It verifies all six three-column formulas and the six independent rational solutions in [differential.json](differential.json). It also tests 5,000 singular specializations, including higher-order cancellations. See the [run record](../../../../checks/2027-01-01-transport/README.md) for regeneration with the native RE2 solver and six negative controls.
