# Uniform filling bounds in the all-weight test

**Subsequent refinement.** [Transport and loop groups](transport/README.md) strengthens the numerical and qualitative tests below. The profile $(4,16,2)$ is covered, as are all fixed-rank inputs of total support at most 29. See [LoopCircuits.all_iff](LoopCircuits.lean#L77) for the residual test. This page records the preceding arguments.

**1 January 2027.** Lean proves the logarithmic estimate through total rational support **21 at every tested weight** and a growing range beyond that. The unrestricted estimate remains open. The remaining tests require only integral circuits and finitely many weights at each rational support budget.

For all degrees and variable output rank, see the [stable equivalences](Full.md). Read [Circuits](Circuits.md) for the new proofs at arbitrary support, [WitnessRange](WitnessRange.lean) for the all-weight cutoff, [Survivors](Survivors.lean) for the two remaining assertions, and [Equivalence](Equivalence.lean) for the relation to vanishing. [Stable §§1–2](Stable.md) specify the groups, the field of definition of each chain and the two costs.

Write $q\ge 2$ for the Adams weight, $d=2q$ and $c=d-2^{q-1}$. In the Lean files $w=q-1$. The degree and first matrix rank are both $d$. The exterior rank is $\binom d2$. The group maps $L,J$ are exterior square and block inclusion. The input must satisfy all three equations

$$
\partial z=0,\qquad \partial a=(\Delta_\#-i_{1\#}-i_{2\#})z,
\qquad \partial b=L_\#z-cJ_\#z.
$$

Support counts distinct nonzero terms after collecting rational coefficients. Integral mass counts repetitions with absolute values. All terms retain degeneracies. In [Growth.lean](Growth.lean), `Uniform` quantifies over all finite fields and allows output over their algebraic closures. `AllWeights` asks for the eventual bound $\log Q/(d\log\log Q)$ on rational output support for every $q,m$. No theorem here asserts `AllWeights` unconditionally.

## What has a uniform bound

| Input | Conclusion | Lean proof |
| --- | --- | --- |
| Total rational support at most three | $z=0$ | [SmallBudget.zero](SmallBudget.lean#L305) |
| Total rational support at most four | $z=0$ for $d\ne8$. At $d=8$ a filling has at most 2,044 terms. These bounds hold over the original field. | [Range.four and Range.log_four](Range.lean) |
| $m\le17$ at every weight, or $m\le6q+4$ | Uniform filling over the original field and the eventual logarithmic estimate | [WitnessRange.log_seventeen and logarithmic](WitnessRange.lean) |
| $m\le21$ at every weight, or any budget outside the window below | Uniform filling over the algebraic closure and the eventual logarithmic estimate | [Survivors.log_twenty_one and log_outside](Survivors.lean) |
| The cycle has at most three terms | Uniform filling in any group, even without witnesses | [ThreeCycle.fill](ThreeCycle.lean#L304) |
| The diagonal witness has fewer than $\max(4q+8,7q-1,D(q,2))$ terms | Explicit cost independent of the exterior witness | [Fifteen.fill](Fifteen.lean#L84), [Seven.fill](Seven.lean#L32), [Harmonic.general](Harmonic.lean#L338) |
| Locally compatible vertex maps preserve or collapse the two families of faces with nonzero residual scalar | At most $s_b+s_z p_d$ at any rank | [Relabel.sharp](Relabel.lean#L93) |
| $s_b\le1$ at every weight | At most $2s_z$ terms for $q\ne4$. A separate finite-kernel argument covers $q=4$. | [Orbit.single](Orbit.lean#L321), [ZeroExterior.single](ZeroExterior.lean#L80) |
| $q\ne4$, $s_b=2$ and some exterior vertex outside $J(G)$ | At most $2s_z+(s_z+s_z(d+2))p_d$ terms | [OrbitPair.pair](OrbitPair.lean#L233) |
| $q\ge4$ with an exterior or padded representative as in [Circuits](Circuits.md) | Uniform filling over an algebraically closed extension, allowing unbounded discarded support | [ImageRange.uniform](ImageRange.lean#L91) and [ExteriorCut.paths](ExteriorCut.lean#L103) |
| The exterior witness has compatible labels and its raw boundary heads lie in the padded subgroup | At most the support of $b$ when $c\ne1$ | [Retraction.aligned](Retraction.lean#L111) |
| Integral mass at most $m$, $q\ge 2m+5$ | $z=0$ in every field | [Range.high_weight](Range.lean#L31) |
| $L_\#z=0$ as a chain | At most $(2^{d+1}-1)\,2\,\lvert\operatorname{supp}z\rvert$ terms | [Range.exterior_zero](Range.lean#L38) |
| Degree eight and all vertices of $b$ lie in the image of $L$ | For support sizes $s=\lvert\operatorname{supp}z\rvert$ and $t=\lvert\operatorname{supp}b\rvert$, at most $1022(s+10t)+t$ terms | [Range.image_witness](Range.lean#L46) |
| The cycle and diagonal witness of bounded support come from one abelian group | A common bound depending only on degree and input size, including after any group homomorphism | [AbelianGrowth.uniform_image](Abelian.lean#L317) |
| Each group of surviving faces with the same normalized tuple has its heads in a bounded progression modulo a bounded finite subgroup | An explicit bound independent of the order of the progression step | [Coset.fill_progression](Coset.lean#L96) |

The two uses of $m$ have different meanings. Large coefficients are allowed for rational support. The assertion that the cycle itself is zero at high weight uses **integral mass**. Converting between the budgets changes them, often drastically.

## Why the support cutoff grows with weight

The following bounds work over the original group or field. We use $s_z,s_a,s_b$ for the three support sizes and $m$ for an upper bound on their sum.

### Repeated vertices and small cycles

For a tuple $s$ let $M_s$ be the average of the cones at its **distinct** vertices. With $D$ the ordinary boundary before normalization, set $P_0=0$ and
$$
P_{j+1}[s]=M_s([s]-P_j D[s]).
$$
The remainder $1-DP-PD$ changes sign under an adjacent swap. Therefore it kills a tuple with a repeated vertex. The construction commutes with right translation, so normalization gives a filling for every cycle supported on such tuples. The cost in [Degenerate.fill](Degenerate.lean#L264) is at most $s_z p_d$ with
$$
p_0=0,\qquad p_{j+1}=(j+2)(1+(j+2)p_j).
$$

If some tuple has distinct entries, compare its ordinary deletion faces with the other words in the cycle. Two different words of the same length share at most two such faces. Normalizing the leading deletion makes one more face per word available. Thus $d+1\le 1+s_z+2(s_z-1)$ by [FaceCount.lower_bound](FaceCount.lean#L191).

A separate argument handles $s_z\le2$ in even degrees $d\ge4$. For a nonzero two-term cycle, summing the boundary coefficients forces the two coefficients to be opposites. The boundaries of the two words then coincide. Given a word beginning $[1,a,b,c,\ldots]$ with distinct vertices, evaluate each face beginning $[1,u,v,w,\ldots]$ by the indicator of $u=a$ and $(v\ne b\ \text{or}\ w=c)$. Its signed total on the first boundary is at least two. On a word with different second vertex it is at most one. Hence the second vertices agree, leaving only two possible heads before normalization. [TwoCycle.fill](TwoCycle.lean#L185) applies the progression bound to these heads. The restriction on degree matters. Commuting elements already give two-term torus cycles in degree two.

### The diagonal witness

In $G\times G$ use the diagonal and the two factors. For each of these subgroups measure the largest number of distinct vertices of a tuple in any one right coset. Translation preserves the number and deletion lowers it by at most one. If a value $k$ between $2$ and $d+1$ is absent on $a$, keep the terms above the cut. Their boundary is exactly the part of $\partial a$ at or above $k$. A coset from a different subgroup meets this coset in at most one vertex. Projection to the appropriate factor therefore fills, up to sign, the part of $z$ with at least $k$ vertices. The residual cycle has repeated vertices. [Diagonal.fill_of_gap](Diagonal.lean#L344) gives cost $s_a+s_z p_d$.

The $q$ levels $q+2,\ldots,2q+1$ use disjoint terms across the three subgroups. This suffices if $s_a<3q$. The following extra count gives **$s_a<3(q+1)$**.

1. Some subgroup then has at most $q$ terms at those levels or above. If there is no gap, each of its $q$ levels has exactly one such term.
2. Suppose its top tuple has $d+1$ distinct vertices in one coset and one outside. Deleting any of the $d+1$ inside vertices gives a mixed face which must cancel. The unique outside vertex prevents cancellations between different deletions of this same tuple.
3. All these faces must come from the single other term of level at least $d$. Their translated outside vertices must occupy different positions outside a set of $d$ coset vertices. Two identical translations would put all $d+1$ inside vertices into the partner. There are at most two available outside vertices, a contradiction.
4. Thus the top tuple lies wholly in the coset. Projecting the top part leaves only repeated tuples, including possible extra boundary faces. [Sharp.fill](Sharp.lean#L477) bounds the cost by $s_a+(s_z+(d+2)s_a)p_d$.

[Components.lean](Components.lean) also treats arbitrarily large witnesses split into pieces. Give a tuple and each face with a nonzero boundary coefficient the same label. If each piece has fewer than $d$ terms, one subgroup suffices for all pieces with different cuts. If all three copies of each distinct target word share a label, fewer than $3q$ terms per piece suffice. The general criterion allows separate subgroups and cuts when each distinct target word is selected exactly once.

### The surviving range

Let
$
D(q,e)=3\left(q+2+\sum_{j=3}^q \left\lceil\frac{q+1}{j+e}\right\rceil\right).
$

[EvenFaces.lower_bound](EvenFaces.lean#L260) requires at least $q+1$ terms with at least $d$ distinct vertices when the cycle contains a full tuple. [Fifteen](Fifteen.lean) gives at least four terms with at least three vertices in any surviving cycle. The projected residual after removing the pure part obeys both bounds. Each of three directions needs that many mixed sources, and the two factor projections together need another $2(d-2)$ terms that are sources for no direction. These give $4q+8$ and $7q-1$. The [layer count](Harmonic.lean) separately gives $D(q,2)$, improving to $D(q,0)$ if each diagonal simplex has distinct vertices.

[Survivors.log_outside](Survivors.lean#L243) leaves only budgets satisfying

$
m\ge \max(4,q+1)+\max(4q+8,7q-1,D(q,2))+2 .
$

Indeed $s_z\ge\max(4,q+1)$, $s_a$ satisfies all three diagonal bounds, and $s_b\ge2$ by the singleton results. The four linear inequalities and harmonic inequality in `Window` are equivalent to this expression.

| Adams weight $q$ | Degree | Last total support guaranteed by this count | First possible remaining budget |
| --- | --- | --- | --- |
| 2 | 4 | 21 | 22 |
| 3 | 6 | 25 | 26 |
| 4 | 8 | 33 | 34 |
| 5 | 10 | 41 | 42 |
| 6 | 12 | 50 | 51 |
| 7 | 14 | 60 | 61 |

The last column only records what these inequalities allow. At $m=22$ the fixed-rank profile would have to be $(4,16,2)$ with both exterior simplices supported in the padded subgroup. The [closed-field reduction](Circuits.md#what-remains) can exclude those pairs after changing representatives, which may increase support. The threshold on $Q$ may depend on $q$ and $m$.

### Retraction on the exterior witness

[Retraction.lean](Retraction.lean) works with the heads of the terms of $Db$ **after** ordinary cancellations. For a subgroup $U$, a map $r$ satisfying $r(xu)=r(x)u$ for $u\in U$ preserves normalization on these faces whenever all their heads lie in $U$. In particular, $\partial(r_\# b)=N r_\#\partial b$, where $r_\#$ applies a set map to each vertex.

* Take $U=J(G)$ and prescribe $r(Lx)=Jx$ on the vertices of $z$ and the identity. This is possible exactly when $(Lx)^{-1}Ly\in U$ implies $(Lx)^{-1}Ly=J(x^{-1}y)$ on these labels. Then $r$ fixes $U$, and the new witness has boundary $(1-c)J_\#z$. When $c\ne1$, pulling it back and scaling costs at most $s_b$ terms.
* If $c=0$, take $U=L(G)$ instead. A right-equivariant retraction fixing $U$ takes the witness into the exterior subgroup. The finite-kernel prism applies even when the original witness has vertices outside $U$.

### Four terms and the zero coefficient

The sum of the coefficients of the boundary of one even-dimensional simplex is one. A nonzero cycle therefore needs at least two terms. At least one of its tuples is nonconstant. The reduced diagonal of this tuple requires three distinct kinds of face, coming from the diagonal and the two factors. No other input tuple cancels those occurrences. If a single simplex supplied all three, each face would impose a condition on all but one of its vertices. The three faces have a common vertex in degree at least two. Translating this vertex to the identity, every vertex lies in at least two of the three subgroups, whose pairwise intersections are trivial. That would make the faces constant. Thus $a$ also needs at least two terms. [SmallBudget.lean](SmallBudget.lean) proves this with repeated vertices allowed.

The chain norm satisfies

$$
(|c|-1)\|z\|_1\ \le\ \|\partial b\|_1\ \le\ (d+2)\|b\|_1.
$$

Indeed $J$ is injective, $L$ can only combine terms, and each simplex of $b$ has $d+2$ faces. [Four.lean](Four.lean) proves both estimates. [Scalar.lean](Scalar.lean) proves $|c|\ge 2$ except at $q=4$, and $|c|-1>(d+2)m$ when $q\ge 2m+5$. The latter kills a nonzero integral cycle since its mass would be at least one.

With four terms a nonzero $z$ leaves no room for $b$. For $d=8$ we have $c=0$, so $L_\#z=0$. The kernel of exterior square has at most two elements by the minor identities in [WedgeKernel.lean](WedgeKernel.lean), including in characteristic two. The following construction handles the resulting chain cancellation.

### The finite-kernel prism

Let $f:G\to H$ have kernel $U$ of order at most $k$. For a vertex $v$ write $A_v$ for the average of the operations of prepending $uv$ over $u\in U$. On homogeneous chains, [KernelPrism.lean](KernelPrism.lean) defines

$$
P[v]=A_v[v],\qquad P[v,s]=A_v([v,s]-P[s]).
$$

The map $P$ commutes with simultaneous right translation. For the raw boundary $D$, the remainder $1-DP-PD$ depends on each tuple only through its image under $f$. One proves this first for a vertex and then by prepending the averaged vertex. Therefore it annihilates the kernel of the chain map. On a cycle $z$ with $f_\#z=0$, normalization kills $P D z$ and the normalized $P z$ fills $z$. The cost per simplex is at most $p_0=k$, $p_{d+1}=k(1+p_d)$. For $k=2$ this gives $p_8=1022$, and the exceptional four-term case has at most two terms in $z$.

If the image bounds on its own subgroup, lift each vertex of the witness separately, then apply the prism to the residual cycle. In general the exterior witness is allowed to use **all** matrices of the larger group. This is precisely where applying the lifting lemma without its image condition would fail.

### Small face transitions

Write $N$ for normalization by the first vertex. A homogeneous cycle lift $y$ with $Ny=z$ gives a filling of cost at most $|\operatorname{supp}y|$ by coning. Conversely a filling with $k$ terms gives such a lift of cost at most $(d+2)k$ by taking its raw boundary. [Cone.lean](Cone.lean) proves this and the finite averaging bounds.

Suppose that, in each fibre of $N$ on the support of $Dy$, the surviving first vertices have the form $p t^j$ with $0\le j\le L$. The origin $p$ may vary with the fibre. The step $t$ is shared. Telescoping writes $Dy=(T_t-1)v$ with at most $b=m(d+1)L$ terms in $v$ when $y$ has at most $m$ terms. Here $T_t$ is right translation. Thus $Dv$ is invariant under $T_t$. If $Dv=0$, cone $v$ to correct $y$. Otherwise the stabilizer of $Dv$ acts freely on a surviving tuple and has order at most $db$. Average $y$ over that stabilizer. [Progression.lean](Progression.lean) gives the bound

$$
\max\{m+2b,\ mdb\}.
$$

In particular two arbitrary heads always suffice with $L=1$. [Coset.lean](Coset.lean) allows right errors in a finite subgroup $U$ normalized by $t$, replacing $m$ by $m|U|$. The order of $t$ may be unbounded. [Threshold.lean](Threshold.lean) gives a direct sufficient test for variable costs $B$ as well, namely $(Bd)^2\le\log Q$ and $1<\log Q$.

## Equivalences and the open case

[Equivalence.uniform_iff_closed](Equivalence.lean#L41) proves that a field-independent support bound at every budget, for one fixed weight, is equivalent to the following statement over every algebraically closed field. Every triple satisfying the three chain equations admits a filling at rank $d$. Neither direction assumes homology stability.

1. For the forward implication, [Restriction](Restriction.lean) descends the input to a subfield generated by finitely many entries. [Approximation](Approximation.lean) embeds its countable algebraic closure into an ultraproduct of finite fields by successively taking closed points of finitely generated integer subalgebras. [Residue](Residue.lean) lifts invertible matrices through the quotient. A fixed support bound lets a filling pass to the ultraproduct of the algebraic closures. [Specialize](Specialize.lean) brings the filling back without increasing support, using a closed point of the algebra generated by all output entries and their inverses.
2. In the reverse direction, a sequence with unbounded minimum support would give three bounded lists of input tuples. [PatternTransfer](PatternTransfer.lean) and [WitnessTransfer](WitnessTransfer.lean) transfer the collision patterns in all three equations simultaneously. [Closed](Closed.lean) verifies algebraic closedness of the ultraproduct of the closures. The boundaries on one fixed finite set form a finite-dimensional rational vector space. Fill a basis, then use the union of its supports. This supplies one common bound on an ultrafilter-large set of coordinates and contradicts the sequence. [Compact](Compact.lean) keeps all rational coefficients in $\mathbb Q$ throughout.
3. [Elimination](Elimination.lean) uses integer column elimination. Each pivot transforms a coefficient bound $D$ to $2D^2$. Write $P(m,D)$ for $m$ iterations and $H=\max(d+2,3,1+|c|)$. For a given finite field the bounds include $S_m\le mM_{P(m,H)}$ and $M_m\le P(S_m+1,\max(m,d+2))$. These suffice for equivalence of uniform boundedness. They do not preserve a sharp logarithmic rate.
4. [Simultaneous.shared_iff_support](Simultaneous.lean#L55) proves that one mass bound at each budget, shared by **all weights and all finite fields**, is equivalent to weight-by-weight uniform support bounds at all budgets. For a fixed integral mass $m$, only $2\le q\le 2m+4$ can have a nonzero target. The proof takes a maximum over this finite range.

## The two remaining tests

**Integral circuits.** On a fixed triple of supports, collect all three equations into one matrix. Call a nonzero solution a circuit if every solution supported inside it is a scalar multiple of it. [Elimination.decompose](Elimination.lean#L583) gives at most $m$ integral generators with this property, each of support at most $m$ and combined mass at most $P(m,H)$ with the notation above. Each surviving column retains a coordinate where the others are zero. Any relation supported on that column has zero coefficients on the other surviving coordinates. Reconstructing it by the same pivot identity proves proportionality. Consequently a support bound $B$ on these integral circuits gives $mB$ on the original rational inputs.

[Survivors.lean](Survivors.lean) proves each of the following statements equivalent to uniform support over every weight and budget. It also proves that either one implies the requested eventual logarithmic estimate.

1. In `Remaining`, fix a rational support budget $m$ and a weight $q\ge2$ in the surviving range. Find one support bound for all the surviving integral circuits over finite fields, allowing fillings in their algebraic closures. The mass cap $P(m,H)$ is in addition to the original support cap. The test discards diagonal cuts, local relabellings, closed or repeated exterior boundaries, and the specified subgroup, progression and abelian cases with cutoffs $m$. At $d\ge7$ it also discards split representatives of cost at most $m^2+m+1$. This covers the path test with subgroup order at most $m$.
2. In `ClosedRemaining`, take the algebraic closure of any field finitely generated over its prime field. Prove that each surviving circuit bounds at rank $d$. There is **no output bound** to prove in this formulation. Here one may discard progressions, finite subgroup and abelian cases at every finite cutoff, along with split representatives of any finite cost in the indicated ranks. The proof passes from individual circuits to arbitrary triples by the decomposition, then uses [Restriction.generated](Restriction.lean#L92) and [Equivalence.uniform_iff_closed](Equivalence.lean#L41).

Both statements remain open. The finite number of admissible coefficient lists does not bound the number of possible matrix labels as the field varies. In the closed version an arbitrary filling in a larger matrix rank also leaves a gap.

### What varying the exterior coefficient buys

[Pencil.lift](Pencil.lean#L293) treats the matrix of the three equations as $A+cB$. Pivots at the chosen integer $c$ are recorded over $\mathbb Z[X]$. For $D=H(d,1)+H(d,0)$ and $|c|>P(m,2D)$, a polynomial produced at a pivot cannot vanish accidentally at $c$. Here $H(d,t)=\max(d+2,3,1+|t|)$. A relation at $c$ then lifts to a polynomial relation. Descending through its coefficients in [PencilWitness.eliminate](PencilWitness.lean#L88) propagates membership in a submodule from the highest coefficient.

[StablePencil.padded](StablePencil.lean#L71) applies this to the kernel of stabilization on primitives. Exterior square preserves that kernel by the tensor identity, and padding reflects it. This proves existence of a filling after padding for sufficiently large coefficients over any field, with input rank and degree independent. [StablePencil.fixed](StablePencil.lean#L85) brings the filling back to input rank under injectivity there. The coefficient threshold is much too large to settle the surviving range for $c=2q-2^{q-1}$.

[StablePencil.padded_of_many](StablePencil.lean#L116) gives a different test, with no restriction on the height of the scalar. If at least $s_z$ distinct integer parameters admit nonzero solutions on the same supports as a circuit in positive even degree, the original cycle bounds after padding. See [the two interpolations](Circuits.md).

[Equivalence.uniform_iff_vanishing](Equivalence.lean#L68) relates this fixed-rank test to the diagonal in the stable primitive model **assuming** the indicated stabilization bijectivity and injectivity. The quantitative reverse implication from a logarithmic rate by counting diagrams, the off-diagonal reduction and comparison with Quillen K-theory in [Stable](Stable.md) remain paper arguments. A compactness argument alone needs a constant support bound.

## What transferred from the three repositories

| Source rechecked | Use in this proof |
| --- | --- |
| [zeta-23-lean, source moments](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/SourceMomentVandermondeFiltration.lean) and [finite coset weights](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/New/Seesaw/IntegralAsCosetSum.lean) | Distinct moments separate coordinates. [RankDrop](RankDrop.lean) uses two rational interpolation steps. [Gauge](Gauge.lean) averages translations on finite cosets and tracks each normalized face. |
| [math, bar diagrams](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Slat/Shunt.lean) and [exterior square](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/PolyRep/Lambda.lean) | [Relabel](Relabel.lean) works on individual bar incidences. [WedgeOverlap](WedgeOverlap.lean) uses the pinned exterior entry formula to bound the actual intersection. |
| [gln, good choices outside exceptional pairs](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HeckeAlgebras/Satake/RamificationBound.lean) | The counting strategy in technically different local data led to the finite excluded-edge argument in [GoodPairs](GoodPairs.lean). |
| [math, tuple degeneracies](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/FreeCech/TupleDegenerateBoundary.lean) | The deletion-pair argument motivated [the alternating remainder](Degenerate.lean). Averaging the cones makes it equivariant without imposing a vertex order. |
| [gln, product retract](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/CohomologyBounds/ProductRetract.lean) | The factor projection gives a retraction. The [coset cut](Diagonal.lean) makes that projection isolate a single copy of the input. |
| [zeta-23-lean, determinant costs](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Common/PivotDeterminantPrice.lean) | Tracking individual pivots led to the private-coordinate proof for circuits. The [polynomial lift](Pencil.lean) uses a separate integer coefficient estimate. |
| [math, homogeneous chains](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Chains.lean) and [prism](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Slat/Homology.lean) | The pinned project already includes the chain model. The new prism averages its prepended vertex over the kernel and tracks support. |
| [gln, commuting-operator coinvariants](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/PeriodicComplexes/Coinvariants.lean) | The geometric sum and augmentation difference suggest the telescoping step. Here it is proved for actual right translations. The short-stabilizer argument bounds the cost when the order is unknown. |
| [zeta-23-lean, valuation pivots](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Common/ValuationPivotMatrix.lean) and [growth envelopes](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/ExceptionalZero/FilteredGrowthEnvelope.lean) | These provided elimination and finite-range proof strategies. A local valuation bound does not give an integral mass bound. The Lean proof uses cross multiplication on the actual bar equations and the exterior norm inequality for the tail. |

The extension uses the existing pinned project without adding any donor dependencies. Run `python -IB ongoing/six-point/audit.py` from the repository root. See the [verification record](../../checks/2027-01-01/README.md).
