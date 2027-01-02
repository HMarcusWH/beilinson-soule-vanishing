# Signed bases and rational group completion

[Transport overview](README.md) · [The two-list criterion](FiniteMoves.md) · [Source crosswalk](Sources.md)

The [comparison map](../ConfigComparison.lean) is a linear isomorphism in **every positive degree over every field**. It commutes with the [second Adams operation](../ConfigK.lean). Neither theorem assumes Beilinson–Soulé vanishing, stability in a particular rank, or any result on filling costs.

## An explicit complex

In simplicial degree $d$ take lists $(A_0,\ldots,A_d)$ of elements of $\mathrm{GL}_n(F)$ in arbitrary common rank. Allow

* simultaneous multiplication on the right by a single change of basis,
* separate multiplication on the left at every vertex by a signed permutation matrix,
* padding by identity blocks, the same size at every vertex.

[These identifications](../BasesSpace.lean) give a commutative monoid $M_d$ under block sum. It has a single element in degree zero. Arbitrary maps of vertex sets act contravariantly by [reindexing](../HornIndex.lean). For a commutative monoid $M$, put

$$
L(M)=\mathbb Q[M]/\langle [a+b]-[a]-[b]\rangle.
$$

This is ordinary group completion followed by tensoring with the rationals. The Lean monoid operation is written multiplicatively. The [universal property](../ConfigWords.lean) identifies linear maps out of $L(M)$ with additive functions on $M$. Set $W_d=L(M_d)$ and take [alternating deletion](../ConfigBoundary.lean) as differential. In the file names and declarations, the index in $\mathrm{homology}\ F\ i$ represents **degree $i+1$**.

A list defines a generator of $W_d$. The linear rule

$$
\Psi[A]=[A^{\otimes 2}]-2[\Lambda^2 A]
$$

uses the individual matrices at all the vertices. The [minor calculation](../ConfigSign.lean) includes the sign of a reversed pair and works also in characteristic two. The [cross terms](../ConfigSquare.lean) cancel exactly under direct sum. This proves additivity before taking homology. The rule respects padding and [commutes with reindexing](../ConfigOperation.lean).

A bar cycle of degree $d>0$ maps to the class of the sum of its lists. This defines a map on stable ordinary homology, compatible with every representation. Direct sum makes it factor through [primitive projection](../ConfigStable.lean). The resulting map identifies $\mathcal K_d(F)$ with $H_d(W)$ and takes $\psi^2$ to the operation just described.

## Why additivity can be imposed on representatives

1. **Finite averages.** At rank $n$, $p$ lists come from a homogeneous bar tuple in $\mathrm{GL}_n(F)^p$. Average independently at each vertex over the product of the $p$ signed permutation groups. The [prism](../BasesPrism.lean) proves that the average preserves the cohomology class. It commutes with deletion since a forgotten factor has total mass one.
2. **Different ranks.** A stable functional can be represented at each finite rank and averaged there. Use one linear extension of eventual evaluation of rational sequences for all tuples. Two presentations of the same stable list agree at every sufficiently large rank. The same [construction for primitives of cochains](../BasesLift.lean) turns vanishing on all pulled-back cycles into a coboundary. This requires neither bounds on the rank nor compatible choices of finite-rank primitives.
3. **Mixed slots.** Use functions on $M_d^p$ that vanish when a slot is the unit. This normalization is preserved by deletion, and it can be imposed by inclusion-exclusion. For $p\ge2$ the [Künneth expansion](../CatalogueBand.lean) of a test has simultaneous doubling exponents in $[p,d]$. Every slot must contribute a positive degree. Consequently the projector to doubling exponent one makes every closed mixed cochain [vertically exact](../BasesCorrection.lean).
4. **Monoid direction.** In addition to deletion use the normalized bar coboundary for addition in $M_d$. Its degree-one cocycles are exactly additive functions. On degree-$p$ bar cohomology simultaneous doubling acts by $2^p$. The proof in [CoinBar](../CoinBar.lean) works even for noncancellative monoids. A finite set of denominators can be cleared at once. A second common multiplier realizes finitely many equalities in the group completion back in the monoid. This gives a [linear evaluation](../CoinMean.lean) satisfying the identities needed to contract cochains with a nonempty list of marks.
5. **Two commuting differentials.** Apply the mixed projection to the additive defect, solve the vertical equation and move to one more slot in one lower vertical degree. Apply the monoid calculation on return. The [induction](../RibbonClimb.lean) terminates at the trivial monoid in degree zero. All the polynomials used in this induction fix doubling eigenvalue two.
6. **Both directions.** [BasesDual](../BasesDual.lean) realizes every rational functional on stable primitives by a strictly additive cocycle. It also gives an additive primitive for any additive cocycle zero on stable primitives. Algebraic duals separate points and proper subspaces without a finite-dimensional hypothesis. [ConfigComparison](../ConfigComparison.lean) uses this twice to prove injectivity and surjectivity of the map on finite chains.

## What this verifies

[ConfigK.all_iff](../ConfigK.lean#L73) translates the repository's full stable primitive statement to absence of the eigenvalue $2^q$ on $H_d(W)$ for positive $q$ and $2q\le d$. Its single-degree version uses [injectivity of multiplication by the variable](Degrees.md). The [next reduction](FiniteMoves.md) replaces the homology language by a problem on two lists and finite groups.

The comparison here has two independent algebraic sides. The topology identifying the stable primitive formulation with rational homotopy of Quillen's plus construction and the classical Adams operations remains external. The ordinary group completion used in $W$ should also be distinguished from applying the topological group completion theorem to a category. The manuscript explains the relationship.
