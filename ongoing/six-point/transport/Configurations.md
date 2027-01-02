# Ordinary cycles and configurations

[All ranks](../PaintRank.lean) · [Projective comparison](../RayFilling.lean) · [New residual test](../RayCircuits.lean) · [Fixed output](Newton.md) · [Verification](../../../checks/2027-01-01-transport/README.md)

## Two tests

Let $F$ be an infinite field. All groups are discrete and all coefficients rational. Input a homogeneous bar cycle $x$ of degree $d$.

* On $\mathrm{GL}_n$ for $n,d\ge1$, test alternating configurations of **vectors** in $F^n$. The image of $x$ vanishes there exactly when $[x]$ comes from $\mathrm{GL}_{n-1}$. See [clear_iff](../PaintRank.lean). Keep each row with its original scale. Independent rescaling would change this test.
* On $\mathrm{SL}_2$ for $d\ge2$, test alternating configurations of **points** on the projective line. Use a single arbitrary point $A$ for the whole support. The test vanishes exactly when $[x]$ comes from the upper triangular subgroup. See [point_exact](../RayEvaluation.lean). Over an algebraically closed field there is an exact presentation by projective relations in [project_exact](../RayFilling.lean).

A zero test is sufficient to kill a first-rank detector in the first case, or the weight-two detector for $d\ge4$ in the second. The converse statements about the **detectors** would need more arguments.

## What to compute in rank two

Over an algebraically closed field take a point $A$ and replace a term $(g_0,\ldots,g_d)$ of $x$ by
$$
(Ag_d,\ldots,Ag_0).
$$
Keep its coefficient. The convention uses row vectors and a right action. Reversing the entire tuple multiplies an alternating class by $(-1)^{d(d+1)/2}$, which is positive in degree four. Repeated points drop out. Collect terms with the sign of a permutation modulo a common projectivity. There are at most as many output terms as input terms. Write $Z_A$ for the result.

The allowed relations are adjacent exchanges with a minus sign, common projectivities and the alternating deletion sum of $d+2$ distinct points. This is a linear span. A combination must account for **every** row, including those absent from $Z_A$. [RayLists](../RayLists.lean) proves that the alternating deletion of $Z_A$ is zero modulo the first two relations. [RayFilling](../RayFilling.lean) proves that a finite combination of all three giving $Z_A$ suffices for the projected bar cycle to bound in the [specified rank](Newton.md). The starting point $A$ can be chosen to cause collisions. If the test fails at one point it fails at every point.

In degree four this is exactly a passage from a determinant-one bar cycle to signed pentads, with sextuples as filling columns. The upper triangular subgroup contributes zero to weight two because it has the same image in general linear homology as its two diagonal blocks. Both blocks have rank one. The proof uses the earlier-weight theorem, which is unconditional at this weight.

[RE2 issue 84](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/08d6862a366b4cc8c85a58ada1241a7fe440f9f0/docs/ISSUE-84.md) concerns the same alternating projective relations over finite fields and extensions. The archived finite support numbers give no bound here for arbitrary support. The formal theorem works from the input cycle without any pre-existing filling.

## What to compute in general rank

Write $S$ for the finite set of group entries of $x$. Choose rows $v_0,\ldots,v_d$ so that every list $(v_0g_0,\ldots,v_dg_d)$ with $g_i\in S$ is in general position. This means every sublist of size at most $n$ is independent. A common choice exists by [finite avoidance](../PaintBasis.lean) and [successive selection](../PaintPalette.lean).

For degree zero send $(g)$ to $(v_0g)$. In degree $i>0$ first take the alternating deletion of the tuple, apply the construction in degree $i-1$, then append $v_i g_0$ to each resulting list, with $g_0$ the head **before** deletion. This gives at most $(d+1)!$ lists per term. Alternation and a simultaneous change of basis are allowed. The test pairs the resulting sum with all alternating, invariant functions on good lists whose alternating coboundary on good lists is zero. Such functions will be called configuration cocycles. Over $\mathbb Q$ vanishing on all these functions is equivalent to membership in the span of the exchange, change of basis and deletion relations, by linear separation.

[PaintExact](../PaintExact.lean) proves independence of the common choice for each cocycle. [PaintTest](../PaintTest.lean) and [PaintRecover](../PaintRecover.lean) give the two directions of the comparison. The argument integrates an invariant functional up the complex of lists and contracts back using a generic linear evaluation. [PaintFree](../PaintFree.lean) handles arbitrarily long lists using the change of basis determined by the first $n$ rows. The comparison between the stabilizer and $\mathrm{GL}_{n-1}$ uses shear removal.

In the projective version, the one-point stabilizer has a retraction onto the ordered two-point stabilizer. The difference of the first two cochains is a closed form on the pair. Lift it along the retraction and add half of the lift at each endpoint. At the two endpoints these lifts restrict with opposite signs on relative cycles, so the difference cancels. See [RayPair](../RayPair.lean). Every longer admissible list has finite stabilizer, as proved in [RayTriple](../RayTriple.lean), so positive-degree ascent continues [on every orbit](../RayOrbit.lean). Alternation extends the identity through collisions. [PaintSingle](../PaintSingle.lean) proves the reversed tuple formula when the common choice is constant. These arguments also apply in characteristic two since the division by two takes place in the cochains.

## The remaining simultaneous conditions

[PaintCircuits](../PaintCircuits.lean) requires one configuration cocycle that gives value one on the input for every valid choice. On each other source cycle, values for all rank-$n$ representations must extend to numbers on representations of every dimension obeying the [representation identities](../PaintRelation.lean). These include additivity on blocks, a tensor product rule, scaling on exterior squares, invariance under character twists and vanishing on representations built on a cover from lower ranks. The same cocycle has to work on all source cycles. The auxiliary extension of the numbers can depend on the source cycle.

[RayCircuits.all_iff](../RayCircuits.lean#L66) adds the projective obstruction at rank two. Its statement is equivalent to the full stable primitive formulation. [four_iff](../RayCircuits.lean) isolates degree four, weight two, over an algebraically closed field. [Plane.test_three](../PlaneRank.lean#L63) discharges rank three. The [two-term test](Plane.md) is exactly equivalent to the remaining degree-four vanishing statement. Universal projective filling of pentad cycles suffices for this degree. The passage to Quillen K-theory remains external to Lean.
