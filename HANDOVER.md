# Handover · 2 January 2027

**The conjecture is open here.** This release contains four January manuscripts, the Lean proofs of the results listed below, exact examples and reproducible checks. The [research release at c00a996](https://github.com/HMarcusWH/beilinson-soule-vanishing/commit/c00a99645ee52a364fbe2027eb2fcb6761fb4186) incorporates the earlier [PR 1](https://github.com/HMarcusWH/beilinson-soule-vanishing/pull/1). The full comparison to rational Quillen $K$-theory and its Adams operations is external to this Lean project. None of the equivalences below proves its own remaining hypothesis.

[January proof map](JANUARY.md) · [Earlier reductions, geometry and arithmetic](BACKGROUND.md) · [Papers and TeX](papers/README.md) · [Verification records](checks/README.md) · [Lean by topic](ongoing/six-point/MODULES.md) · [Methods from the three repositories](ongoing/six-point/transport/Sources.md)

Read the [2 January checkpoint](checks/2027-01-02/README.md) for completed replays, pending compiler checks and the commands to resume verification.

## Resume in a clean checkout

Use Python 3.12 from the repository root.

```sh
python -IB tools/check.py
python -IB tools/transport_index.py --find WordConjugacy
python -IB ongoing/six-point/transport/words/words.py
python -IB tools/check.py --six-point --replay --enlargement
python -IB tools/replay_contributions.py
```

The first command checks the preserved inputs, guides and recorded evidence. The second locates the three conjugacy theorems. The third is a short test of the latest result. The fourth includes that test in the larger suite. The last checks the separate three-place and five-bridge packets.

For a fresh kernel check use the [joint audit instructions](REPRODUCING.md#january-proof-extension). The extension uses [WeightProof](projects/lean-k-theory/) as its Lake root. Its 646 modules and 3,379 named theorems include PR 1. The [index](checks/2027-01-01-transport/theorems.tsv) locates every declaration in that run, together with the axiom report and export batch. The [19 Lake projects](projects/README.md) have overlapping material and separate entry points.

## Read the formal target

[AllFields.lean](projects/lean-k-theory/WeightProof/AllFields.lean#L25-L29) defines `WeightProof.BeilinsonSoule`. The statement says that the motivic subspace of the model is zero over every field when $q>0$ and $2q\le d$. [Fields.lean](projects/lean-k-theory/WeightProof/Fields.lean#L122-L130) proves the weight-one case. In the equivalences below, read the definition on the right before applying either direction.

## Last result and its precise limit

Start with [Filling word functions](ongoing/six-point/transport/words/) and the [original free-group test](foundation/source/roadmap/FREE-GROUPS.md). A pair of successive arrows gives a loop $A_b^{-1}A_a$. Each deletion restricts the allowed letters. Work with a representative vanishing on every deletion separately.

1. [Coefficient extension](ongoing/six-point/WordCone.lean) adds one identity arrow on $2^m$ copies of the input space. The old face is the given matrix coefficient, and every new side vanishes. Simplicial normalization gives acyclicity of the coefficient complex $\mathcal R$ in positive degrees on paper.
2. [Finite test](ongoing/six-point/WordFinite.lean) decides the two-step condition by return words of length less than the input rank. [Simultaneous extension](ongoing/six-point/WordBoundary.lean) fills the diagram difference in the rational quotient by common quotient relations. Those relations descend to the exact representation group in every characteristic.
3. [Changing one arrow](ongoing/six-point/WordSwitch.lean) gives at most $m$ pairs of the original rank. [Arbitrary finite flags](ongoing/six-point/WordFlag.lean) with identical graded maps on each deletion suffice. The flags may differ between deletions. The paper characterizes the hypothesis by equality on the **doubled** list. [Conjugate faces](ongoing/six-point/WordConjugacy.lean) give another sufficient condition.
4. The [computed examples](ongoing/six-point/transport/words/words.py) distinguish the tests. In rank eight only one switch contributes. In rank five every face is irreducible, so no common flags can work in a single pair of frames. The identity still extends all five conjugacies. The [eight native RE2 solutions](checks/2027-01-01-transport/words.log) concern the rank-eight example.

**What a continuation must supply.** Let $\mathcal T$ denote the span of ordinary characters. A coefficient filling of a normalized character cycle $z$ defines a class in $H_{d+1}(\mathcal R/\mathcal T)$ corresponding to $[z]\in H_d(\mathcal T)$ for $d>0$. To recover a character filling, show this class is zero for the projected inputs, or give a decomposition into pairs meeting the sufficient criteria. A quick failure test is the degree-one function $u\mapsto2^u-1$. Its coefficient lift exists, yet the valuation of the determinant rules out a character filling. In positive characteristic ordinary traces lose multiplicities.

The [signed-basis complex](ongoing/six-point/transport/Comparison.md) has its own Lean comparison with stable primitives. Passing from the exact representation group to that complex would require a separate argument. The free-group route uses the comparisons and lower-weight assumptions of its original note.

## Equivalent targets in the stable primitive model

For the formulation closest to the conjecture, read [Bounded-rank cycles](ongoing/six-point/transport/paper/) §§9–12 and 19, then [Local fillings](ongoing/six-point/transport/jets/). Weight one is already handled. For $q\ge2$ set $d=2q$.

| Lean result | Precise remaining input |
| --- | --- |
| [BoundaryDegree.all_iff](ongoing/six-point/EdgeTests.lean#L63-L67) | For every ordinary rational bar cycle over an algebraic closure of a finitely generated field, fill its prescribed output. At $q=2$ use $\mathrm{SL}_2$ and $16\rho_*x-(\rho\otimes\rho)_*x$ padded to $\mathrm{GL}_5$. At $q\ge3$ use $\mathrm{SL}_{2q-1}$ and the [Newton operator](ongoing/six-point/transport/Newton.md). |
| [Jets.all_iff](ongoing/six-point/JetTest.lean#L55-L57) | For every integral finitely generated $\mathbb Z$-algebra $A$ and input cycle, find **one** maximal ideal $I$ and budget $m$ so its projected output modulo $I^N$ bounds with at most $m$ terms for arbitrarily large $N$. Reduction gives all smaller orders. The ideal and budget may depend on the input. |
| [Incidence.all_iff](ongoing/six-point/IncidenceTest.lean#L51-L53) | Give a filling over a finite polynomial presentation, a residue solution, polynomial syzygies $BF=0$ and matrices with $JU+VB=1$ there. Here $J$ is the Jacobian of $F$ in the new variables. |
| [Horn.remaining_ranks_iff](ongoing/six-point/HornAllRanks.lean#L78-L84) | Establish the separate arithmetic case over $\overline{\mathbb Q}$ and fill the remaining matched lists at ranks above the degree. See the [spectral condition and false positives](ongoing/six-point/transport/Spectra.md). |

A concrete first experiment is to fix a residue filling, encode every face identification including new rows, and test the syzygy and Jacobian conditions. A relation between rows at a point need not be a polynomial syzygy. A failure at that presentation need not obstruct another one. The [lifting lemma](ongoing/six-point/IncidenceLift.lean) handles later orders once a suitable presentation has been found. The [local replay](ongoing/six-point/transport/jets/contact.py) includes delayed failures.

The [curve proposal](ongoing/six-point/transport/jets/Universal-exclusion.md) motivates the paper argument. Minimal transcendence degree must be taken across all failures, and the Jacobian summand remains. In that setting the paper argues that every good finite jet already vanishes while a surviving generic class forces costs of at least $(1/(2n^2)-o(1))\log_2 N$ in fixed stable rank $n$. Pointwise solvability or a logarithmic upper bound alone cannot provide the required uniform budget. The geometric comparison, effective estimate and relative $K$-theory inputs remain on paper.

## Independent weight-two route

[Trilogarithm specialization](ongoing/six-point/transport/trilogarithm/) proves the specialization law and a retraction on the differential kernel. [Trilog.homotopy_iff](ongoing/six-point/TrilogLine.lean#L169-L179) leaves **injectivity** of evaluation over all fields. The implication for weight two uses an external comparison. The earlier projective approach, including the 56-relation minimum and the one-prime and quaternionic examples, has a [separate inventory of open steps](BACKGROUND.md).

## Publication and maintenance

The [reproduction guide](REPRODUCING.md) separates the Python checks, native RE2 Alpha 15 regeneration, Lean exports and manuscript builds. [Provenance](PROVENANCE.md) distinguishes the frozen source packages from later work. The supplied Frobenius note has a [checker digest discrepancy](ongoing/six-point/transport/amplification/). Its files are preserved as supplied. Verify a successor with fresh exports and record the precise comparison assumptions before upgrading a claim.
