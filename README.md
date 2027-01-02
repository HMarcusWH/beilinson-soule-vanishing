# Beilinson–Soulé vanishing

**Open research problem · 2 January 2027.** This repository collects paper arguments, formal proofs of partial results and exact computational examples. The strong rational conjecture for fields asks whether

$$
K_d(F)_{\mathbb Q}^{(q)}=0
\qquad\text{for every field }F,\quad q>0,\quad d\ge 2q .
$$

Here $q$ is the Adams weight and $d$ is the degree in algebraic $K$-theory. The [cycle criterion](ongoing/six-point/transport/paper/) turns vanishing into a concrete question. Given a cycle, can we construct a finite rational chain whose boundary is the prescribed image of that cycle? Such a chain is a **filling**.

Lean proves [weight-one vanishing](projects/lean-k-theory/WeightProof/Fields.lean#L122-L130) in the [stable primitive homology model](projects/lean-k-theory/WeightProof/AllFields.lean#L25-L29) and reduces higher weights to several equivalent filling problems. **The universal filling step remains open.** The comparison of this model and its Adams operations with rational Quillen $K$-theory is external to Lean.

## Where to start

| Goal | Start here |
| --- | --- |
| Continue the research | [Handover and open questions](HANDOVER.md) · [January proof map](JANUARY.md) |
| Read a proof | [Manuscripts and TeX](papers/README.md) · [Earlier geometry and arithmetic](BACKGROUND.md) |
| Find a formal statement | [Lean modules by topic](ongoing/six-point/MODULES.md) · [Theorem index](checks/2027-01-01-transport/theorems.tsv) · [19 Lake projects](projects/README.md) |
| Check a result | [Reproduction guide](REPRODUCING.md) · [Latest verification](checks/2027-01-02/README.md) · [Records](checks/README.md) · [Tools](tools/README.md) |

## Four January manuscripts

Start with **Bounded-rank cycles** for the reduction closest to the conjecture. For the latest construction, start with **Filling word functions**. The links in the first column open the PDFs.

| Paper | Result | Open step |
| --- | --- | --- |
| [Bounded-rank cycles](ongoing/six-point/transport/paper/Bounded-rank-cycles.pdf) | [One ordinary cycle test](ongoing/six-point/EdgeTests.lean#L63-L67) in degree $2q$ per weight. In degree four the input lies in $\mathrm{SL}_2$ and the output in $\mathrm{GL}_5$. | Prove every prescribed output bounds. |
| [Local fillings](ongoing/six-point/transport/jets/Local-fillings.pdf) | For each input, a [uniform bound through powers of one maximal ideal](ongoing/six-point/JetTest.lean#L55-L57) suffices. A [finite lifting certificate](ongoing/six-point/IncidenceTest.lean#L51-L53) also suffices. | Find the point and the bound, or construct the certificate. |
| [Trilogarithm specialization](ongoing/six-point/transport/trilogarithm/Specialization.pdf) | Specialization preserves the 22-term relation. [Evaluation splits extension](ongoing/six-point/TrilogLine.lean#L169-L179) on the differential kernel. | Prove injectivity of evaluation for the weight-two route. |
| [Filling word functions](ongoing/six-point/transport/words/Filling-word-functions.pdf) | [Matrix coefficients](ongoing/six-point/WordCone.lean) extend by one arrow. [Common flags](ongoing/six-point/WordFlag.lean) or [compatible conjugacies](ongoing/six-point/WordConjugacy.lean) suffice for diagram pairs. | Control the residual class modulo characters. |

The [joint Lean audit](checks/2027-01-01-transport/README.md) covers **3,379 indexed public theorems in 646 extension files**, including the 395 from [PR 1](https://github.com/HMarcusWH/beilinson-soule-vanishing/pull/1). Its five exports share dependencies. See [source coverage](projects/README.md#source-coverage) for the other Lean files. The [handover](HANDOVER.md) distinguishes checked statements, paper arguments and computations.

## Try it locally

Run from the repository root with Python 3.12. These commands use the standard library and work offline.

```sh
python -IB tools/check.py
python -IB tools/transport_index.py --find WordConjugacy
python -IB ongoing/six-point/transport/words/words.py
```

The first command checks the preserved files, catalogues, guide links and recorded evidence. The second locates three formal statements by file and line. The third runs exact examples and negative controls. To construct and verify a certificate yourself, try the [three-term example over the field of order 25](ongoing/six-point/README.md#search-one-cycle). To compile the proofs and run both checkers, follow the [Lean instructions](REPRODUCING.md#lean).

## Repository layout

| Directory | Contents |
| --- | --- |
| [ongoing](ongoing/README.md) | Active investigations, including the [six-point and stable homology extension](ongoing/six-point/README.md), papers and computational replays |
| [projects](projects/README.md) | Independent Lean and computational packages, with separate roots for overlapping module names |
| [foundation](foundation/README.md) | Extended [source tree](foundation/source/), original manuscripts, patch and checks |
| [papers](papers/README.md) | Four January manuscripts and 31 earlier reading copies with sources |
| [contributions](contributions/README.md) | Ten supplied research packets and their replays |
| [notes](notes/README.md) | Three reviews of techniques from the donor repositories |
| [checks](checks/README.md) | Dated evidence and the scope of each run |
| [tools](tools/README.md) | Verification commands, manifests and dependency pins |

See [provenance and attribution](PROVENANCE.md) for the frozen inputs, source revisions and licenses. Read [contributing](CONTRIBUTING.md) before extending a proof or publishing new evidence.
