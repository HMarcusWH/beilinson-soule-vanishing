# Beilinson–Soulé vanishing

**Research status · 2 January 2027.** The conjecture remains open in this project. The papers and Lean development give reductions, exact constructions and counterexamples to some proposed shortcuts. The common target for fields is

$$
K_n(F)_{\mathbb Q}^{(q)}=0
\qquad\text{for every field }F,\quad q>0,\quad n\ge 2q .
$$

[Start with the handover](HANDOVER.md) · [January results](JANUARY.md) · [Reading guide](papers/README.md) · [Lean projects](projects/README.md) · [Reproduction](REPRODUCING.md) · [Contributing](CONTRIBUTING.md)

## Latest result

Take a list of $m$ invertible arrows. A normalized cycle gives zero whenever any one arrow is omitted. **For matrix coefficients we can always add one arrow and fill the cycle**, with dimension at most $2^m r$ for an input of dimension $r$. The [explicit construction](ongoing/six-point/WordCone.lean) works over every field.

For characters and rational representation classes there is an extra condition. Given [common flags on the deletions](ongoing/six-point/WordFlag.lean), with the same maps on the graded pieces, changing one arrow at a time gives a filling with at most $m$ pairs of rank $r$. A separate [conjugacy criterion](ongoing/six-point/WordConjugacy.lean) covers a rank-five example whose faces are all irreducible. A degree-one control shows that replacing characters by coefficients can lose a genuine obstruction. See [word functions](ongoing/six-point/transport/words/) for the proofs, examples and scope.

## Four January manuscripts

| Paper and source | What it establishes | What remains |
| --- | --- | --- |
| [Filling word functions](ongoing/six-point/transport/words/) | A coefficient filling in every positive degree and two criteria for filling pairs of diagrams | Control the residual class modulo characters for the weight projections. |
| [Local fillings](ongoing/six-point/transport/jets/) | For each input, bounded filling size through the powers of one maximal ideal suffices. A finite lifting certificate can replace that sequence. | Find the point and bound, or construct the certificate, independently of a generic filling. |
| [Trilogarithm specialization](ongoing/six-point/transport/trilogarithm/) | A place preserves the 22-term relation, even at singular specializations. Evaluation splits rational extension on the differential kernel. | Prove injectivity of evaluation for the weight-two route. |
| [Bounded-rank cycles](ongoing/six-point/transport/paper/) | One ordinary cycle test in degree $2q$ per weight. In degree four the input is in $\mathrm{SL}_2$ and the output in $\mathrm{GL}_5$. | Prove every prescribed output bounds. |

The [joint Lean audit](checks/2027-01-01-transport/) covers **3379 named theorems across 646 files**, including the 395 from [PR 1](https://github.com/HMarcusWH/beilinson-soule-vanishing/pull/1). [Look up a theorem](checks/2027-01-01-transport/theorems.tsv) by name, file, line and export batch. The formal target uses stable primitive homology with Adams operations. The comparison with Quillen $K$-theory remains external. Several central Lean results are equivalences whose right sides are still open.

[Lean entry points](ongoing/six-point/) · [Word and matrix tests](ongoing/six-point/transport/) · [Support search](ongoing/six-point/README.md#search-one-cycle) · [Earlier projective and arithmetic results](BACKGROUND.md)

## Reproduce the results

Use Python 3.12 from a clean checkout. Each command below uses the standard library.

```sh
python -IB tools/check.py
python -IB tools/check.py --enlargement
python -IB tools/check.py --six-point
python -IB tools/check.py --replay
python -IB tools/replay_contributions.py
```

The commands check the snapshot and guides, the two enlargement packages, six-point support, the Lean index, stable chains and word certificates, the 56-relation proof and binary pencil example, then the three-place and five-bridge follow-ups. See [reproduction](REPRODUCING.md) for full regeneration, Lake, independent kernel checks and RE2.

## Global fields and projective cycles

Read [One extra prime](papers/BS-One-Prime.pdf), pages 10–14, with the [review notes](ongoing/one-prime/README.md) for the current arbitrary-field question. For each fixed input size, can one bound the number of six-point terms needed to fill a finite-field cycle when the answer may use points over the algebraic closure? The proposed growth test would give diagonal generation in degree four. **The general bound is unproved.** The [new test](ongoing/six-point/Forest.md) allows an eventual upper bound of $\log q/\log\log q$ for each fixed input length. The [earlier handover](BACKGROUND.md#the-six-point-growth-problem) gives the quantifiers, the exact error test and the additional comparisons needed for weight two.

| Result | Scope | Verification |
| --- | --- | --- |
| [One extra prime](papers/BS-One-Prime.pdf) | The paper argues that, for suitable global rings of $S$-integers, one more prime reduces the old image to the image of the old torus. | [Nine noncompact examples](checks/2026-12-30-enlargement/one-prime-cases.csv) with 40 independent old directions, all killed. [Operator and boundary checks](checks/2026-12-30-enlargement/README.md) include the cusp crossings. |
| [Finite enlargement](papers/BS-Finite-Enlargement.pdf) | The paper treats global quaternion division algebras compact at every archimedean place. | [Two lattices](contributions/finite-enlargement/README.md) with old dimensions 80 and 134. One extra generator kills each old image. |
| [Seven columns](ongoing/finite-enlargement/Seven-columns.md) | For each lattice, seven extra words are necessary and sufficient to generate all supplied square columns integrally, keeping the old words and slots fixed. | [Two signed programs](ongoing/finite-enlargement/README.md), parity lower bounds, [expanded corrections](checks/2026-12-30-enlargement/expanded.log) and [21 abstract Lean theorems](ongoing/finite-enlargement/statements.txt). |

The general arithmetic proofs await independent review and formalization. The seven-word result concerns a specific integral generation problem. The [192-pentad test](papers/Fifty-six.pdf) below concerns a different input and a different minimum.

## Earlier results to build on

**The 192-pentad test needs exactly 56 additional relations.** The new [five-bridge construction](papers/BS-Five-Bridges.pdf) keeps 51 of the original 56 short bridges, all 480 generator slots and all 422 starting relations. The longest unreduced word has a letter count with 57 decimal digits. The minimum refers to the number of additions for this input. Whether three or four changed bridges suffice under the given merge method is open.

| Construction | Added relations | Changed bridges | Largest unreduced letter count |
| --- | ---: | ---: | ---: |
| [Short solution](contributions/BS-Higher-Incidence.md) | 57 | 0 | 8 letters |
| [Original proof of the minimum](papers/Fifty-six.pdf) | 56 | 9 | 3,625 digits |
| [Shorter spelling of the same correction](contributions/five-bridges/README.md) | 56 | 9 | 61 digits |
| [Revised correction](papers/BS-Five-Bridges.pdf) | 56 | 5 | 57 digits |

**Two broader arguments are available for review.** [Five changes suffice](contributions/five-bridges/paper.tex) gives a section for arbitrary row widths when each normalized transport group is virtually free. [Three places and the graph of projective pairs](papers/BS-Three-Place-Descent.pdf) derives a forest criterion and a map from graph cycles to cubical chains. Exactness for that map is stated for the full stabilizer of the prescribed outside vertices. The [earlier handover](BACKGROUND.md#fixed-matrices-and-three-places) describes the scope and the remaining questions. Both extensions are paper arguments awaiting Lean formalization.

## Routes through the material

| If you want to work on… | Start here | Outstanding question |
| --- | --- | --- |
| Six-point support | [One-prime source](contributions/one-prime/paper.tex) and [normalization test](contributions/one-prime/chart.py) | Can the [joint search](ongoing/six-point/README.md) be turned into a uniform construction for all input lengths? |
| General projective cycles | [Relation proof](papers/Fifty-six.pdf) and [loop fillings](contributions/BS-Loop-Fillings.md) | How can classes in the ambient group be killed beyond the arithmetic cases? |
| Geometry of curve fields | [Products of trees](papers/Loop-gluing.pdf) | What kills the remaining graph kernel and the four-dimensional apartment cokernel? |
| Mixed elliptic pencils | [Quartic fillings](papers/Quartic-fillings.pdf) and [mixed lifts](foundation/source/roadmap/MIXED-LIFTS.md) | Can one pass from special supports to arbitrary mixed cycles? |
| Arbitrary fields and weights | [Stable weights](projects/lean-k-theory/README.md) and [binary pencils](ongoing/binary-pencils/README.md) | Can the remaining classes be reduced to the established tests? |
| Verification | [Theorem index](foundation/checks/theorems.tsv) and [Lean entry points](projects/README.md) | Which comparisons, arithmetic checks and geometric maps still need formal proofs? |

## Repository map

* [foundation](foundation/README.md) preserves the full research tree, its earlier manuscripts, patch and checks. All 2,541 files in [the source snapshot](foundation/source/) are included, with 180 Lean files and [1,500 named endpoints in the recorded audit](foundation/checks/nanoda.log). The [base commit](https://github.com/HMarcusWH/beilinson-soule-encabulator/tree/82de364c52b31b5dee701f2e5e9312b6f3e7c33e) has 2,234 files. [The tree record](foundation/source-tree.txt) identifies the extended snapshot.
* [projects](projects/README.md) contains focused, independently reproducible packages. Several reuse names from other packages. Choose one Lake root at a time.
* [papers](papers/README.md) indexes the four January manuscripts and the 31 earlier reading copies and links to the source and evidence for each. The [notes](notes/) record three detailed reviews of the donor repositories.
* [contributions](contributions/README.md) contains ten supplied research packets with their replay code, including the RE2 brief, transfer, structural, termination, loop, higher-incidence, three-place, five-bridge, finite-enlargement and one-prime materials.
* [ongoing](ongoing/) contains independent investigations. The [six-point and stable homology extension](ongoing/six-point/) houses the January Lean work, papers and computational replays. The [binary pencil project](ongoing/binary-pencils/README.md) includes a verified finite rank test and an example where three tests fail together.
* [tools](tools/) contains the cross-project checker, [archive provenance](tools/bundles.json), [file digests](tools/snapshot.sha256), [Lean catalogue](tools/lean-projects.csv) and [Python pins](tools/requirements-foundation.txt).

## Research dependencies

The [January source map](ongoing/six-point/transport/Sources.md) records the current transfers, including the newer math tree and RE2 Alpha 15. The original source-level reviews use [zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81), [math](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15) and [gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). They identify techniques and, in selected cases, include a local dependency closure. They do not import every result from those three repositories. Computation packages pin the relevant [Riemann Encabulator 2](https://github.com/HMarcusWH/Riemann-Encabulator-2) revisions. The [56-relation source table](projects/fifty-six/references.csv) records 24 checked passages. The [finite-enlargement table](contributions/finite-enlargement/donors.csv) records 12 more and the [one-prime table](contributions/one-prime/donors.csv) records 14, including two from the BSD manuscript.

Historical guides describe the state at their date. Use the root [handover](HANDOVER.md) for current scope, limitations and the next proof obligations. See [provenance and attribution](PROVENANCE.md) for source revisions and licensing.
