# Filling integral circuits

**Subsequent refinement.** [Transport and loop groups](transport/README.md) strengthens the numerical and qualitative tests below. The profile $(4,16,2)$ is covered, as are all fixed-rank inputs of total support at most 29. See [TorusCircuits.all_iff](TorusCircuits.lean#L77) for the residual test. This page records the preceding arguments.

**1 January 2027.** The profile $(3,9,1)$ is settled in the original group. So are $(4,12,1)$, $(4,13,1)$, $(4,14,1)$ and $(4,15,1)$. The unrestricted assertion in [Survivors.lean](Survivors.lean) is open. The arguments below use only the rational chain equations except where a circuit is explicitly required.

Write $d=2q$ with $q\ge2$, $c=d-2^{q-1}$, $G=\mathrm{GL}_d(F)$ and $H=\mathrm{GL}_{\binom d2}(F)$. Let $L:G\to H$ be exterior square and $J:G\to H$ the padded inclusion. The support profile counts the nonzero terms of $(z,a,b)$, in that order. The three equations are

$$
\partial z=0,\qquad \partial a=(\Delta_\#-i_{1\#}-i_{2\#})z,
\qquad \partial b=L_\#z-cJ_\#z.
$$

All chains retain repeated vertices. For a tuple $s$, its core is the right translate whose first vertex is $1$. Write $D$ for the ordinary alternating boundary and $N$ for passage to cores, so $\partial=ND$. A circuit has only a one-dimensional solution space on its own three supports.

## The eight-term filling for $(4,13,1)$

[Survivors.four_thirteen_one](Survivors.lean#L258) works in the original group over the original field. There are two independent ways to settle this input.

* In degree four $c=2$. [Orbit.single](Orbit.lean#L321) gives cost $2s_z\le8$ with no condition on $a$. The theorem works in any even degree at least two with an injective $J$ and $|c|\ge2$.
* [Thirteen.fill](Thirteen.lean#L159) uses only the diagonal equation. [Fourteen.general](Fourteen.lean#L273) and [Fifteen.fill](Fifteen.lean#L84) extend this to 15 terms in degree four with arbitrary exterior support. These bounds count terms of $a$, independent of $s_z$.

For the first proof, divide by the coefficient of the single exterior simplex. Its odd-dimensional boundary has collected coefficients of absolute value at most one by [OddFace](OddFace.lean). If the simplex lies outside $J(G)$, at most one face lies inside by [PureFace.unique](PureFace.lean#L88). The outside mass and inside mass constraints in the exterior equation then force a zero target. Otherwise pull back through $J$ and apply $L$ again.

The shifted cycles satisfy a recurrence with multiplier $c$ and additive terms in $\{-1,0,1\}$. At any slot outside the original support, the first nonzero coefficient is integral. It cannot subsequently return to zero. Since each shift is induced by a set map, each support has size at most $s_z$. Persistence bounds the **union** by $2s_z$. The shift minus $c$ is injective by the $\ell^1$ estimate and thus invertible on the finite-dimensional invariant span. Expressing the original cycle in the span of the shifted boundaries proves the stated cost.

## Two exterior terms and larger witnesses

[PrivateFace](PrivateFace.lean) handles a separated face condition at arbitrary support. If every full padded boundary term has a full padded subface that no other padded term shares, the target has only repeated tuples. For $|c|\ge2$, even $d\ge4$, this applies in particular if the number $k$ of padded boundary terms satisfies $3k<d+3$.

[OrbitPair.pair](OrbitPair.lean#L233) treats two exterior terms with at least one outside the padded subgroup. When exactly one lies inside, subtract a boundary from the target and propagate the insider. The proof splits the target into a part whose support strictly decreases and an error whose norm stays below the outside contribution. When both terms become mixed the private-face criterion applies.

For a pair entirely in the padded subgroup, choose any set-theoretic left inverse $r$ of $J$. [OrbitTail.horizon](OrbitTail.lean#L185) proves that either the cost is at most
$
2s_z+(s_z+s_z(d+2))p_d+2N,
$
where $p_d$ is [Degenerate.price](Degenerate.lean#L214), or the first $N+1$ cycles under the tuple map $r\circ L$ are linearly independent and the corresponding witnesses under $L\circ r$ stay pure pairs. A dependence at any uniformly bounded horizon suffices. Over a finite field, finite-dimensionality gives some dependence, with no field-independent bound from that fact alone.

[Relay.fill](Relay.lean#L179) also allows a finite family of compatible relabellings of an arbitrarily large witness. If the relabelled differences use at most $M$ slots jointly and one family dominates the other in the sense of `Relay.Test`, the cost is at most $M s_b$.

## Two independent proofs for $(3,9,1)$

[WitnessRange.three_nine_one](WitnessRange.lean#L131) takes the **disjunction** $s_z\le3$ or $s_a\le9$ in degree four. It has no restriction on $s_b$. In fact, the two underlying estimates apply to arbitrary groups.

1. [ThreeCycle.fill](ThreeCycle.lean#L304) handles $s_z\le3$ in every even degree at least four. If all words have repeated vertices, use [Degenerate.fill](Degenerate.lean#L264). Otherwise project the deletion faces to their first four vertices. In even degree the alternating tail leaves precisely the boundary of the first five vertices. For $[1,a,b,c,e]$ the negative slots, omitting the leading identity after normalization, are $(b,c,e)$ and $(a,b,e)$. Every face coefficient is at least $-1$. In a three-term cycle the coefficients sum to zero, so one projected boundary is a strict convex combination of the other two. If the middle word has no adjacent repetition, the two minima must be attained on both other boundaries. Their ordered entries force the same second vertex. If it has an adjacent repetition, it vanishes on all faces without adjacent repetition. The positive slots of the word with distinct vertices then cannot all be balanced by the other word's two negative slots. The proof checks coincident slots too. With a common second vertex the only possible raw heads are that vertex and $1$, so [Progression.two_heads](Progression.lean#L175) applies.
2. [TopLayer.fill](TopLayer.lean#L326) handles $s_a<6q$ in degree $2q$. For each of the three product subgroups, either [Sharp.fill_pure](Sharp.lean#L408) applies or some word has $d+1$ distinct vertices in one right coset and one outside. Each of the $d+1$ inside deletions requires another mixed word to cancel its face. A partner has at least $d$ vertices in a single coset and accounts for at most two deletions. With just one outsider the translation is fixed, and three shared deletions would identify the full words by their restrictions to pairs. At the lower level a distinct translation needs a different outsider, and there are at most two. Hence there are at least $q+1$ partners. Including the initial word gives $q+2$ mixed words. Unless a cut already fills the cycle, levels $q+2,\ldots,2q-1$ require $q-2$ further words. These $2q$ words per direction are disjoint across the three directions.

For the actual $(3,9,1)$ profile, the first argument gives at most **25,515** terms over the input field since $p_4=8{,}505$. If one of the three cycle words has five distinct vertices, the two-head step gives at most **180** terms. Neither number is claimed minimal.

In degree four the equality $s_a=12$ is also enough for a filling. All twelve places would be occupied by four mixed words in each direction by [TopLayer.saturated](TopLayer.lean#L259). Each can supply at most one pure face, and its direction is forced. The absence of a gap requires a word of maximum coset size three in some direction. That word has size at least four in another direction and cannot give a pure face at all. Thus [MixedFaces.strict_count](MixedFaces.lean#L149) gives $3s_z+1\le s_a$, forcing $s_z\le3$. This proves [WitnessRange.twelve_diagonal](WitnessRange.lean#L75).

## Three tests for arbitrary support

The following tests have no fixed upper cutoff on the input support. Each is sufficient. Establishing them for all circuits would require a further argument.

### Relabel faces locally, in any rank

[Relabel.sharp](Relabel.lean#L93) allows a different vertex map $r_s:H\to G$ on every simplex of $b$. For each raw face $t$ with nonzero coefficient in $D[s]$, require the core of $r_s(t)$ to depend only on the core of $t$. Write $f$ for that common value. Only a finite list of equalities is involved.

For each of the two families $L_\#z,J_\#z$, either preserve every input word under $f$ or map every input word to a tuple with at most $d$ distinct vertices. Write $u,v\in\{0,1\}$ for these two choices, with $1$ meaning preservation. Require $u-cv\ne0$. The relabelled chain has boundary $(u-cv)z$ up to repeated tuples. After rescaling, the difference is a cycle on repeated tuples with support at most $s_z$. This costs at most $s_b+s_z p_d$ with $p_d$ from [the repeated-vertex construction](Growth.md). No homomorphism on the whole ambient group is needed.

### Split the exterior witness for $d\ge7$

[ImageRange.uniform](ImageRange.lean#L91) uses two alternatives. A representative of $b$ for a subgroup $U$ is an ordinary chain $x$ of degree $d+1$ with $Nx=b$ such that every surviving term of $Dx$ has head in $U$. Its cost is the support of $x$.

* Take a representative for $L(G)$.
* When $c\ne0$, one can instead retain a chain $t$ supported inside $b$, use a representative of $t$ for $J(G)$ and require all vertices of $\partial(b-t)$ to be in $L(G)$. Taking $t=b$ is allowed.

The uniform bound depends on $d$ and a common bound for $s_z,s_a$ and the representative cost. It works over any algebraically closed extension. It does not depend on the size of the discarded part of $b$.

The matrix calculation is the essential step. In [WedgeOverlap](WedgeOverlap.lean), if $L(x)=J(g)$, every exterior coordinate outside the padded block has its standard row and column. The block excludes just $d$ unordered pairs. For $i\ne k$, some third index $j$ has $ij$ or $kj$ outside the block. The corresponding minor identities force $x_{ki}=0$. On all the good pairs $x_{ii}x_{jj}=1$. [GoodPairs.collapse](GoodPairs.lean#L159) finds a triangle and propagates these identities to all but possibly one vertex. Their common value has square one. Removing this scalar has no effect on exterior square. The intersection therefore lifts to scaling one coordinate on the exterior side and is contained in scaling a fixed set of coordinates on the padded side. The proof is independent of the enumeration of exterior coordinates.

[Overlap](Overlap.lean) chooses a right-equivariant projection to the padded group, choosing representatives inside the other image whenever possible. The only correction is supported on that diagonal subgroup. The determinant there is a power map with exponent between one and $d$, surjective over the algebraic closure with kernel of order at most $d$. The diagonal witness bounds the determinant image by [AbelianGrowth](Abelian.lean). A [finite-kernel prism](KernelPrism.lean) lifts the correction. [DualOverlap](DualOverlap.lean) projects in the opposite direction and uses the exterior kernel of order at most two. On the one-coordinate lift, the determinant is the identity.

### Test paths of shared exterior faces

[Gauge.reachable](Gauge.lean#L270) proves that, on a circuit with $z\ne0$, each exterior simplex is reached from a surviving boundary face. Any unreachable part would be a cycle supported on $b$ alone, contradicting minimality. Start at the inverse head of a surviving face. Crossing between faces with the same core and heads $h,k$ changes an offset $y$ to $k^{-1}hy$.

If the ratios of offsets arriving at each simplex all belong to a common finite subgroup $U$ of the chosen image, average the translates over $U$. [ExteriorCut.paths](ExteriorCut.lean#L103) proves the split at cost $s_b|U|$, allowing the padded choice when $c\ne0$. The number of paths is unrestricted. The more general [Gauge.represented](Gauge.lean#L95) only asks that rational weights match off the chosen subgroup. Over finite fields the order of $U$ must be bounded uniformly for this argument to yield a constant cost. Finiteness of the ambient group alone is insufficient.

## Why one exterior term now suffices at every $q\ge4$

If $c\ne0$, then $|c|\ge2$. Restrict the chain norm inequality to the tuples with more than $d$ distinct vertices. Padding preserves their number and exterior square cannot increase it. [RepeatedExterior](RepeatedExterior.lean) shows that a distinct word in $z$ forces one in $\partial b$. For $s_b=1$, [Singleton](Singleton.lean) then forces the surviving raw heads into one of the two images. Otherwise every face retaining both initial vertices would be forbidden and the two leading deletions could not cancel all the internal faces. Apply [ExteriorCut.single](ExteriorCut.lean#L84) for $q\ge5$.

When $q=4$, one has $c=0$ and $\partial b=L_\#z$. A distinct boundary word forces the heads into the exterior subgroup. If every boundary word has a repeat, fill the image cycle inside $L(G)$ and lift through the kernel. [ZeroExterior.single](ZeroExterior.lean#L80) works over the original field. Its [repeated case](ZeroExterior.lean) allows $b$ of any size.

## A separate test after stabilization

Fix the three supports and let $T$ consist of the integers $t$ admitting a nonzero solution there when $c$ is replaced by $t$. [RankDrop](RankDrop.lean) separates solutions by moments, first at $t$ modulo the stabilization kernel and then at $(t-c)^{-1}$ on actual cycle vectors. The circuit condition controls the base value $c$. If the original class survives stabilization, the cycle vectors for distinct values are linearly independent. In positive even degree the coefficient sum is zero, so $|T|<s_z$. Thus [StablePencil.padded_of_many](StablePencil.lean#L116) proves vanishing after padding from $s_z$ distinct successful scalar tests. Returning to the original rank still needs injectivity there. No large-coefficient hypothesis enters this argument.

## What remains

[Survivors.closed_iff](Survivors.lean#L405) asks for existence of a filling at the original rank on every remaining integral circuit over the algebraic closure of a finitely generated field. There is no numerical target on the output in this formulation. The [support table](Growth.md) gives the finite-field version. The first profile left by the fixed-rank inequalities is $(4,16,2)$. No example attaining that obstruction is asserted.

For the qualitative test first use [CosetColors.reduce_wedge](CosetColors.lean#L168) to select clean, separated representatives, then use [Elimination.decompose_inside](Elimination.lean#L524). If $c\ne0$, even two exterior terms cannot survive on these representatives. A mixed pair fills by the pair theorem. For an entirely padded pair [SubgroupLayers.above](SubgroupLayers.lean#L93) forces $L_\#z=0$, so [KernelPrism.fill](KernelPrism.lean#L173) applies. This explains the different support restrictions in the two tests. The change of representatives may raise the budget.

The [stable test](Full.md) treats every relevant degree and permits padding in the output. It is equivalent to the full stable primitive statement without a stability assumption. The uniform filling assertion remains open.
