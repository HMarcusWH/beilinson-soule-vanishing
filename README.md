# Beilinson–Soulé vanishing

**Open research problem.** This project studies strong rational Beilinson–Soulé vanishing for fields. The full conjecture and the general elliptic weight-two case remain open here. The papers are drafts for review. Each Lean project specifies the statements it verifies.

$$
K_n(F)^{(q)}_{\mathbb Q}=0
\qquad\text{for every field } F,\quad q>0,\quad n\ge 2q .
$$

[Current handover](HANDOVER.md) · [31 manuscripts and TeX sources](papers/README.md) · [19 Lean projects](projects/README.md) · [Reproduction](REPRODUCING.md) · [Contributing](CONTRIBUTING.md)

## New results for review · 1 January 2027

**[A specialization theorem for the trilogarithm](ongoing/six-point/transport/trilogarithm/).** The [six-page proof](ongoing/six-point/transport/trilogarithm/Specialization.pdf) shows the 22-term relation specializes at arbitrary places. The induced map on the kernel of the Bloch differential splits extension along the rational line. The proof in Lean treats all residue characteristics. Injectivity of the retraction is the remaining weight-two test, using the external comparison of Kupers, Rudenko and Sierra.

**[Separately cancelling cycles](ongoing/six-point/transport/Trades.md).** A nonzero class carried by such a chain needs at least 32 orbits in degree four by the Lean bound. The tensor argument on paper raises this to 36. Passing from an ordinary cycle to these representatives can enlarge support.

**[The remaining matrix test](ongoing/six-point/transport/Spectra.md).** [Horn.remaining_ranks_iff](ongoing/six-point/HornAllRanks.lean) reduces the stable primitive formulation to the arithmetic case over $\overline{\mathbb Q}$ and a test in degree $d=2q$ on two matched lists of common rank $n\ge d+1$. Every choice of matches must have a word of length $d$ through $2n^2-1$ with a transcendental eigenvalue to survive. The [examples](ongoing/six-point/transport/spectra.py) show why this condition alone cannot detect nonvanishing. The rank here measures the two matched lists. The ordinary bar cycle test has a different rank bound.

**[Finite coefficient spaces and covers](ongoing/six-point/transport/Colours.md).** The [primitive source](ongoing/six-point/SheetSigned.lean) and a [cofactor argument](ongoing/six-point/CofactorModule.lean) show which representations can detect the class. [Horn.growth_iff](ongoing/six-point/HornGrowth.lean) separates vanishing over the algebraic numbers and restricts the remaining test to groups whose entries have infinite-dimensional span over the prime field. In degree four, building the action from ranks at most two on a cover requires index at least three, and at least four in the normal case.

**[A sufficient common subgroup](ongoing/six-point/transport/Routes.md).** [Horn.weak_iff](ongoing/six-point/HornRoutes.lean) removes the input Adams condition by a fixed sequence of block operations and allows the final matches to come from a virtually free or virtually triangular group. Every compatible subgroup carries the original class before projection. A general construction of the common group is still missing.

**[Two lists and one finite group](ongoing/six-point/transport/FiniteMoves.md).** The new [comparison](ongoing/six-point/ConfigK.lean) identifies positive-degree stable primitives with homology of an explicit complex of signed bases and intertwines the Adams operation. [Horn.criterion](ongoing/six-point/HornCriterion.lean) reduces arbitrary support to two lists of matrices. The rank may grow. The missing implication asks for one finite group of face identifications on the enlarged pair given such a group on its Adams difference. [Proof guide](ongoing/six-point/transport/Comparison.md)

**[One degree per weight](ongoing/six-point/transport/Degrees.md).** The new [Lean equivalence](ongoing/six-point/EdgeTests.lean) asks for ordinary bar fillings on $\mathrm{SL}_2$ in degree four and on $\mathrm{SL}_{2q-1}$ in degree $2q$ for each $q\ge3$. It uses [injectivity of multiplication by the variable](ongoing/six-point/PoleInjection.lean) and [a determinant correction](ongoing/six-point/EdgeSurjection.lean) independent of any lower-weight vanishing. [The finite-field relation test](ongoing/six-point/EdgeExchange.lean) also needs only these degrees. Its ground case over the algebraic numbers remains explicit.

[The 60-page manuscript](ongoing/six-point/transport/paper/Bounded-rank-cycles.pdf) gives the proof of the new reduction. [Source and build instructions](ongoing/six-point/transport/paper/README.md) · [Verification](checks/2027-01-01-transport/README.md)

[Amplification](ongoing/six-point/transport/amplification/) includes the two new research notes, a sharper asymptotic determinant estimate and a stationary-row calculation for symmetric powers of rank two. The three-row contribution still carries the full multiplier. The [Lean index pairing](ongoing/six-point/transport/Index.md) detects the original class after multiplying by the variable.

[A rank criterion for arbitrary support](ongoing/six-point/transport/Independent.md) now asks for **one nonzero rational relation** among any $N$ outputs over a finite field, with a bounded filling of that relation. The length $N$ and the filling budget may depend on the weight, degree and input support limit. [Spread.rank_iff](ongoing/six-point/SpreadRank.lean) keeps the ground case over the algebraic numbers explicit. A single failure of the [two-copy test](ongoing/six-point/TwinUniversal.lean) over the constants would force a [continuum of independent classes](ongoing/six-point/SpreadFamily.lean) at fixed support.

[Degree four now needs only rank two](ongoing/six-point/transport/Plane.md). Over algebraically closed fields, take an arbitrary ordinary bar cycle $x$ on $\mathrm{SL}_2$. The remaining [two-term test](ongoing/six-point/TwoChain.lean) asks whether $16x-(\rho\otimes\rho)_\#x$ bounds in $\mathrm{GL}_5$, padding both terms. The [rank-three case](ongoing/six-point/PlaneSpan.lean) is resolved by duality and a projective plane calculation.

[Configuration tests](ongoing/six-point/transport/Configurations.md) give an exact criterion for dropping one input rank. In rank two, a projected bar term gives at most one projective term. A six-point filling of the resulting degree-four cycle suffices for the projected weight-two output. [PlaneCircuits.projective_four](ongoing/six-point/PlaneCircuits.lean) now proves that universal projective pentad filling suffices for the entire degree-four problem.

[The finite-field version with a single input](ongoing/six-point/transport/Finite.md) uses determinant-one matrices of rank two in degree four and rank $d-1$ thereafter. [FieldTest.all_iff](ongoing/six-point/FieldFinite.lean) asks for uniform support of fillings over algebraic closures of finite fields on integral circuits. Only the ordinary cycle equation is imposed on the input.

[Fixed matrix ranks](ongoing/six-point/transport/Stability.md) now suffice for both formulations. For inputs with three chains, the [finite-field test](ongoing/six-point/ExactResidue.lean) asks for a uniform support bound with the filling in rank $d+1$. The [geometric test](ongoing/six-point/FixedCircuits.lean) uses one rank pair for each degree and weight.

[The one-cycle reduction](ongoing/six-point/transport/Rank.md) needs only a single ordinary integral circuit on determinant-one matrices of rank $q\le n<d$. The projected cycle uses at most $d^2$ terms per input term. [LowerRanks.all_iff](ongoing/six-point/RankCircuit.lean) asks whether its prescribed projection bounds in its own rank. This is open.

[Loop groups and support bounds](ongoing/six-point/transport/README.md) give an arbitrary-support test. A nonzero stable circuit requires an individual component with nonzero stable homology image modulo the [diagonal subgroup](ongoing/six-point/transport/Torus.md) in **every** direction tested. One direction with only virtually free or [virtually triangularizable](ongoing/six-point/transport/Flags.md) images suffices to fill. The [weight detector](ongoing/six-point/transport/Weights.md) applies to all ordinary cycles and obeys the tensor product rule at a first forbidden weight. The [Lean reduction](ongoing/six-point/PolarCircuits.lean) leaves the unrestricted case open.

The fixed-rank support bound reaches 29. A clean stable counterexample in degree four would require at least 44 terms. The two bounds have different hypotheses. A [4,644-column control circuit](ongoing/six-point/transport/Control.md) shows why the two abstract witness equations alone cannot resolve the question. See [independent checks](checks/2027-01-01-transport/README.md).

[Six-point support and stable weights](ongoing/six-point/README.md) gives exact filling costs, a shorter Adams witness and a new growth test.

* [All input lengths for fields through 32](ongoing/six-point/Descent.md) count six-tuples over the algebraic closure. Over the field of order 41 a cycle on three pentad rows needs four terms. The [31 certificates](ongoing/six-point/certificates.jsonl) include the extra rows and their signs.
* [Short cycles](ongoing/six-point/Short.md) and [two rational rows](ongoing/six-point/Pairs.md) treat different input sizes. [Counting via rooted forests](ongoing/six-point/Forest.md) reduces the leading constant in the logarithm of the number of systems from six to one.
* [All weights](ongoing/six-point/Stable.md) reduces the problem to witnessed bar cycles using exterior square. The [Lean equivalence](ongoing/six-point/Tensor.lean) leaves a boundary implication to prove. The unrestricted finite-field growth bounds remain open.
* [Uniform growth in Lean](ongoing/six-point/AnchorSupport.lean) proves the fixed-rank logarithmic estimate through total rational support 29 at every tested weight. The [circuit proofs](ongoing/six-point/Circuits.md) give an eight-term filling for $(4,13,1)$, cover every singleton exterior witness and treat mixed pairs at nonzero scalar.
* [The stable primitive test](ongoing/six-point/Full.md) now covers all degrees, including odd degrees. Lean proves equivalence to a uniform rank and support bound for finite-field integral circuits and to a qualitative filling test on separated circuits. The universal filling assertion remains open.

## Where to start

Read [One extra prime](papers/BS-One-Prime.pdf), pages 10–14, with the [review notes](ongoing/one-prime/README.md) for the current arbitrary-field question. For each fixed input size, can one bound the number of six-point terms needed to fill a finite-field cycle when the answer may use points over the algebraic closure? The proposed growth test would give diagonal generation in degree four. **The general bound is unproved.** The [new test](ongoing/six-point/Forest.md) allows an eventual upper bound of $\log q/\log\log q$ for each fixed input length. The [handover](HANDOVER.md) gives the quantifiers, the exact error test and the additional comparisons needed for weight two.

| Result | Scope | Verification |
| --- | --- | --- |
| [One extra prime](papers/BS-One-Prime.pdf) | The paper argues that, for suitable global rings of $S$-integers, one more prime reduces the old image to the image of the old torus. | [Nine noncompact examples](checks/2026-12-30-enlargement/one-prime-cases.csv) with 40 independent old directions, all killed. [Operator and boundary checks](checks/2026-12-30-enlargement/README.md) include the cusp crossings. |
| [Finite enlargement](papers/BS-Finite-Enlargement.pdf) | The paper treats global quaternion division algebras compact at every archimedean place. | [Two lattices](contributions/finite-enlargement/README.md) with old dimensions 80 and 134. One extra generator kills each old image. |
| [Seven columns](ongoing/finite-enlargement/Seven-columns.md) | For each lattice, seven extra words are necessary and sufficient to generate all supplied square columns integrally, keeping the old words and slots fixed. | [Two signed programs](ongoing/finite-enlargement/README.md), parity lower bounds, [expanded corrections](checks/2026-12-30-enlargement/expanded.log) and [21 abstract Lean theorems](ongoing/finite-enlargement/statements.txt). |

The general arithmetic proofs await independent review and formalization. The seven-word result concerns a specific integral generation problem. The [192-pentad test](papers/Fifty-six.pdf) below concerns a different input and a different minimum.

## Reproduce the results

Use Python 3.12 from a clean checkout. Each command below uses the standard library.

```sh
python -IB tools/check.py
python -IB tools/check.py --enlargement
python -IB tools/check.py --six-point
python -IB tools/check.py --replay
python -IB tools/replay_contributions.py
```

The commands check the snapshot and guides, the two enlargement packages, six-point support and stable chain certificates, the 56-relation proof and binary pencil example, then the three-place and five-bridge follow-ups. See [reproduction](REPRODUCING.md) for full regeneration, Lake, independent kernel checks and RE2.

## Earlier results to build on

**The 192-pentad test needs exactly 56 additional relations.** The new [five-bridge construction](papers/BS-Five-Bridges.pdf) keeps 51 of the original 56 short bridges, all 480 generator slots and all 422 starting relations. The longest unreduced word has a letter count with 57 decimal digits. The minimum refers to the number of additions for this input. Whether three or four changed bridges suffice under the given merge method is open.

| Construction | Added relations | Changed bridges | Largest unreduced letter count |
| --- | ---: | ---: | ---: |
| [Short solution](contributions/BS-Higher-Incidence.md) | 57 | 0 | 8 letters |
| [Original proof of the minimum](papers/Fifty-six.pdf) | 56 | 9 | 3,625 digits |
| [Shorter spelling of the same correction](contributions/five-bridges/README.md) | 56 | 9 | 61 digits |
| [Revised correction](papers/BS-Five-Bridges.pdf) | 56 | 5 | 57 digits |

**Two broader arguments are available for review.** [Five changes suffice](contributions/five-bridges/paper.tex) gives a section for arbitrary row widths when each normalized transport group is virtually free. [Three places and the graph of projective pairs](papers/BS-Three-Place-Descent.pdf) derives a forest criterion and a map from graph cycles to cubical chains. Exactness for that map is stated for the full stabilizer of the prescribed outside vertices. The [handover](HANDOVER.md) describes the scope and the remaining questions. Both extensions are paper arguments awaiting Lean formalization.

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
* [papers](papers/README.md) indexes the reading copies and links to the source and evidence for each. The [notes](notes/) record three detailed reviews of the donor repositories.
* [contributions](contributions/README.md) contains ten supplied research packets with their replay code, including the RE2 brief, transfer, structural, termination, loop, higher-incidence, three-place, five-bridge, finite-enlargement and one-prime materials.
* [ongoing](ongoing/) contains independent investigations. The [binary pencil project](ongoing/binary-pencils/README.md) includes a verified finite rank test and an example where three tests fail together.
* [tools](tools/) contains the cross-project checker, [archive provenance](tools/bundles.json), [file digests](tools/snapshot.sha256), [Lean catalogue](tools/lean-projects.csv) and [Python pins](tools/requirements-foundation.txt).

## Research dependencies

The source-level reviews use [zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81), [math](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15) and [gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). They identify techniques and, in selected cases, include a local dependency closure. They do not import every result from those three repositories. Computation packages pin the relevant [Riemann Encabulator 2](https://github.com/HMarcusWH/Riemann-Encabulator-2) revisions. The [56-relation source table](projects/fifty-six/references.csv) records 24 checked passages. The [finite-enlargement table](contributions/finite-enlargement/donors.csv) records 12 more and the [one-prime table](contributions/one-prime/donors.csv) records 14, including two from the BSD manuscript.

Historical guides describe the state at their date. Use the root [handover](HANDOVER.md) for current scope, limitations and the next proof obligations. See [provenance and attribution](PROVENANCE.md) for source revisions and licensing.
