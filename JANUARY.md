# January results and source index

[Current handover](HANDOVER.md) · [Lean by topic](ongoing/six-point/MODULES.md) · [Word functions](ongoing/six-point/transport/words/) · [Local fillings](ongoing/six-point/transport/jets/) · [Methods and dependencies](ongoing/six-point/transport/Sources.md) · [Audit](checks/2027-01-01-transport/README.md)

The sections below give different ways into the same research programme. The [ordinary cycle test](#one-degree-per-weight) and [local test](#local-and-geometric-tests) are equivalences in the stable primitive model. The [word argument](#word-functions-and-exact-diagram-classes) uses additional comparisons. See the [reading guide](papers/README.md#january-manuscripts) for the papers and sources.

[Word functions](#word-functions-and-exact-diagram-classes) · [Local tests](#local-and-geometric-tests) · [Specialization](#trilogarithm-specialization) · [Signed bases](#signed-bases-and-specializations) · [Rank and support](#support-and-rank)

## Word functions and exact diagram classes

[Word functions](ongoing/six-point/transport/words/) treats the exact representation complex from the [free-group test](foundation/source/roadmap/FREE-GROUPS.md). A [matrix coefficient](ongoing/six-point/WordCone.lean) vanishing on each deletion has an extension by one arrow. A [pair of lists with common two-step flags](ongoing/six-point/WordBoundary.lean) and identical graded maps has a diagram filling. The [finite test](ongoing/six-point/WordFinite.lean) uses words of length less than the input rank. The [switch proof](ongoing/six-point/WordSwitch.lean) reduces the cost to at most one pair of the original rank per arrow, and [the flag proof](ongoing/six-point/WordFlag.lean) permits arbitrarily many layers.

[Face conjugacies](ongoing/six-point/WordConjugacy.lean) give a second condition which can handle irreducible faces. The [examples](ongoing/six-point/transport/words/words.py) include a sign change around a five-cycle, a prescribed system of subspaces with no common identification, and a degree-one determinant obstruction. The passage from coefficients to characters is the open step here. The exact diagram quotient has different relations from the signed bases below.

## Local and geometric tests

[Local fillings](ongoing/six-point/transport/jets/) and [Jets.all_iff](ongoing/six-point/JetTest.lean#L55) reduce the full stable primitive statement to a bounded number of bar simplices through powers of one maximal ideal per input. The [syzygy criterion](ongoing/six-point/IncidenceTest.lean) replaces a whole tower with one residue calculation and one symbolic filling on a presented ring. The general existence claim remains open. See [the full handover](HANDOVER.md) for quantifiers, negative controls and the distinction between local solvability and uniform size.

The [curve argument](ongoing/six-point/transport/jets/Local-fillings.pdf) uses a minimal transcendence degree and a good open of a curve. Its logarithmic lower bound is an effective estimate on paper. [Frobenius summation](ongoing/six-point/JetLogBound.lean) gives an upper bound under an explicit chain identity. [Twelve exact systems](checks/2027-01-01-transport/contact.log) verify the two examples in that manuscript.

## Trilogarithm specialization

**[A specialization theorem for the trilogarithm](ongoing/six-point/transport/trilogarithm/).** The [six-page proof](ongoing/six-point/transport/trilogarithm/Specialization.pdf) shows the 22-term relation specializes at arbitrary places. The induced map on the kernel of the Bloch differential splits extension along the rational line. The proof in Lean treats all residue characteristics. Injectivity of the retraction is the remaining weight-two test, using the external comparison of Kupers, Rudenko and Sierra.

## Signed bases and specializations

**[Separately cancelling cycles](ongoing/six-point/transport/Trades.md).** A nonzero class carried by such a chain needs at least 32 orbits in degree four by the Lean bound. The tensor argument on paper raises this to 36. Passing from an ordinary cycle to these representatives can enlarge support.

**[The remaining matrix test](ongoing/six-point/transport/Spectra.md).** [Horn.remaining_ranks_iff](ongoing/six-point/HornAllRanks.lean#L82) reduces the stable primitive formulation to the arithmetic case over $\overline{\mathbb Q}$ and a test in degree $d=2q$ on two matched lists of common rank $n\ge d+1$. Every choice of matches must have a word of length $d$ through $2n^2-1$ with a transcendental eigenvalue to survive. The [examples](ongoing/six-point/transport/spectra.py) show why this condition alone cannot detect nonvanishing. The rank here measures the two matched lists. The ordinary bar cycle test has a different rank bound.

**[Finite coefficient spaces and covers](ongoing/six-point/transport/Colours.md).** The [primitive source](ongoing/six-point/SheetSigned.lean) and a [cofactor argument](ongoing/six-point/CofactorModule.lean) show which representations can detect the class. [Horn.growth_iff](ongoing/six-point/HornGrowth.lean#L53) separates vanishing over the algebraic numbers and restricts the remaining test to groups whose entries have infinite-dimensional span over the prime field. In degree four, building the action from ranks at most two on a cover requires index at least three, and at least four in the normal case.

**[A sufficient common subgroup](ongoing/six-point/transport/Routes.md).** [Horn.weak_iff](ongoing/six-point/HornRoutes.lean#L82) removes the input Adams condition by a fixed sequence of block operations and allows the final matches to come from a virtually free or virtually triangular group. Every compatible subgroup carries the original class before projection. A general construction of the common group is still missing.

**[Two lists and one finite group](ongoing/six-point/transport/FiniteMoves.md).** The [comparison](ongoing/six-point/ConfigK.lean) identifies positive-degree stable primitives with homology of an explicit complex of signed bases and intertwines the Adams operation. [Horn.criterion](ongoing/six-point/HornCriterion.lean#L64) reduces arbitrary support to two lists of matrices. The rank may grow. The missing implication asks for one finite group of face identifications on the enlarged pair given such a group on its Adams difference. [Proof guide](ongoing/six-point/transport/Comparison.md)

## One degree per weight

The [proof guide](ongoing/six-point/transport/Degrees.md) explains the reduction. The [Lean equivalence](ongoing/six-point/EdgeTests.lean) asks for ordinary bar fillings on $\mathrm{SL}_2$ in degree four and on $\mathrm{SL}_{2q-1}$ in degree $2q$ for each $q\ge3$. It uses [injectivity of multiplication by the variable](ongoing/six-point/PoleInjection.lean) and [a determinant correction](ongoing/six-point/EdgeSurjection.lean) independent of any lower-weight vanishing. [The finite-field relation test](ongoing/six-point/EdgeExchange.lean) also needs only these degrees. Its ground case over the algebraic numbers remains explicit.

[The 60-page manuscript](ongoing/six-point/transport/paper/Bounded-rank-cycles.pdf) gives the proof of the new reduction. [Source and build instructions](ongoing/six-point/transport/paper/README.md) · [Verification](checks/2027-01-01-transport/README.md)

## Support and rank

[Amplification](ongoing/six-point/transport/amplification/) includes two research notes, a sharper asymptotic determinant estimate and a stationary-row calculation for symmetric powers of rank two. The three-row contribution still carries the full multiplier. The [Lean index pairing](ongoing/six-point/transport/Index.md) detects the original class after multiplying by the variable.

[A rank criterion for arbitrary support](ongoing/six-point/transport/Independent.md) asks for **one nonzero rational relation** among any $N$ outputs over a finite field, with a bounded filling of that relation. The length $N$ and the filling budget may depend on the weight, degree and input support limit. [Spread.rank_iff](ongoing/six-point/SpreadRank.lean#L95) keeps the ground case over the algebraic numbers explicit. A single failure of the [two-copy test](ongoing/six-point/TwinUniversal.lean) over the constants would force a [continuum of independent classes](ongoing/six-point/SpreadFamily.lean) at fixed support.

[Degree four needs only rank two](ongoing/six-point/transport/Plane.md). Over algebraically closed fields, take an arbitrary ordinary bar cycle $x$ on $\mathrm{SL}_2$. The remaining [two-term test](ongoing/six-point/TwoChain.lean) asks whether $16x-(\rho\otimes\rho)_\#x$ bounds in $\mathrm{GL}_5$, padding both terms. The [rank-three case](ongoing/six-point/PlaneSpan.lean) is resolved by duality and a projective plane calculation.

[Configuration tests](ongoing/six-point/transport/Configurations.md) give an exact criterion for dropping one input rank. In rank two, a projected bar term gives at most one projective term. A six-point filling of the resulting degree-four cycle suffices for the projected weight-two output. [PlaneCircuits.projective_four](ongoing/six-point/PlaneCircuits.lean#L49) proves that universal projective pentad filling suffices for the entire degree-four problem.

[The finite-field version with a single input](ongoing/six-point/transport/Finite.md) uses determinant-one matrices of rank two in degree four and rank $d-1$ thereafter. [FieldTest.all_iff](ongoing/six-point/FieldFinite.lean#L91) asks for uniform support of fillings over algebraic closures of finite fields on integral circuits. Only the ordinary cycle equation is imposed on the input.

[Fixed matrix ranks](ongoing/six-point/transport/Stability.md) suffice for both formulations. For inputs with three chains, the [finite-field test](ongoing/six-point/ExactResidue.lean) asks for a uniform support bound with the filling in rank $d+1$. The [geometric test](ongoing/six-point/FixedCircuits.lean) uses one rank pair for each degree and weight.

[The one-cycle reduction](ongoing/six-point/transport/Rank.md) needs only a single ordinary integral circuit on determinant-one matrices of rank $q\le n<d$. The projected cycle uses at most $d^2$ terms per input term. [LowerRanks.all_iff](ongoing/six-point/RankCircuit.lean#L71) asks whether its prescribed projection bounds in its own rank. This is open.

[Loop groups and support bounds](ongoing/six-point/transport/README.md) give an arbitrary-support test. A nonzero stable circuit requires an individual component with nonzero stable homology image modulo the [diagonal subgroup](ongoing/six-point/transport/Torus.md) in **every** direction tested. One direction with only virtually free or [virtually triangularizable](ongoing/six-point/transport/Flags.md) images suffices to fill. The [weight detector](ongoing/six-point/transport/Weights.md) applies to all ordinary cycles and obeys the tensor product rule at a first forbidden weight. The [Lean reduction](ongoing/six-point/PolarCircuits.lean) leaves the unrestricted case open.

### Fixed support and finite examples

The fixed-rank support bound reaches 29. A clean stable counterexample in degree four would require at least 44 terms. The two bounds have different hypotheses. A [4,644-column control circuit](ongoing/six-point/transport/Control.md) shows why the two abstract witness equations alone cannot resolve the question. See [independent checks](checks/2027-01-01-transport/README.md).

[Six-point support and stable weights](ongoing/six-point/README.md) gives exact filling costs, a shorter Adams witness and a new growth test.

* [All input lengths for fields through 32](ongoing/six-point/Descent.md) count six-tuples over the algebraic closure. Over the field of order 41 a cycle on three pentad rows needs four terms. The [31 certificates](ongoing/six-point/certificates.jsonl) include the extra rows and their signs.
* [Short cycles](ongoing/six-point/Short.md) and [two rational rows](ongoing/six-point/Pairs.md) treat different input sizes. [Counting via rooted forests](ongoing/six-point/Forest.md) reduces the leading constant in the logarithm of the number of systems from six to one.
* [All weights](ongoing/six-point/Stable.md) reduces the problem to witnessed bar cycles using exterior square. The [Lean equivalence](ongoing/six-point/Tensor.lean) leaves a boundary implication to prove. The unrestricted finite-field growth bounds remain open.
* [Uniform growth in Lean](ongoing/six-point/AnchorSupport.lean) proves the fixed-rank logarithmic estimate through total rational support 29 at every tested weight. The [circuit proofs](ongoing/six-point/Circuits.md) give an eight-term filling for $(4,13,1)$, cover every singleton exterior witness and treat mixed pairs at nonzero scalar.
* [The stable primitive test](ongoing/six-point/Full.md) covers all degrees, including odd degrees. Lean proves equivalence to a uniform rank and support bound for finite-field integral circuits and to a qualitative filling test on separated circuits. The universal filling assertion remains open.
