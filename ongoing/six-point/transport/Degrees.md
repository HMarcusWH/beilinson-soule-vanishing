# One degree per weight

[Proof in Section 19](paper/Bounded-rank-cycles.pdf) · [Lean tests](../EdgeTests.lean) · [Rank criterion](../EdgeExchange.lean) · [Audit](../../../checks/2027-01-01-transport/README.md)

[BoundaryDegree.all_iff](../EdgeTests.lean#L63) proves that the following two requirements together are equivalent to the stable primitive formulation of rational Beilinson–Soulé vanishing. Work over algebraic closures of finitely generated fields. In each row take **any ordinary rational bar cycle** $x$ on the indicated group and require that the output bound. The table gives one test for each weight, with both matrix ranks fixed before the input is chosen.

| Weight | Degree | Input | Output |
| --- | --- | --- | --- |
| $2$ | $4$ | $\mathrm{SL}_2$ | [Sixteen times the inclusion minus the tensor square](Plane.md), both padded into $\mathrm{GL}_5$ |
| $q\ge3$ | $d=2q$ | $\mathrm{SL}_{d-1}$ | [Newton projection](Newton.md) into $\mathrm{GL}_N$, where $N=\max(d+1,\binom{d(d-1)}d)$ |

The table **does not assert these fillings exist**. For a finite-field version one can ask for a uniform bound on the number of filling terms at a given input support, allowing output entries in the algebraic closure. [BoundaryDegree.rank_iff](../EdgeExchange.lean#L58) uses the weaker [bounded relation test](Independent.md) together with the separate ground case over $\overline{\mathbb Q}$. Its proof keeps the quantifiers in that test unchanged. The restriction to $d=2q$ applies to the whole collection of weights. A class of higher degree at weight $q$ is detected at a *higher* weight.

## Why this suffices

1. **Adjacent degrees.** For an infinite field $F$, [Pole.suspend_injective](../PoleInjection.lean#L45) proves that extending a positive-degree primitive class to $F(t)$ and multiplying by the class of $t$ is injective. The weight increases by one. Starting at $(q,d)$, taking $d-2q$ steps reaches $(d-q,2(d-q))$. The other cases use weight one and rational averaging for finite groups. See [Pole.edge_iff](../PoleEdge.lean#L42).
2. **The index of multiplication by the variable.** The [index pairing](Index.md) requires actual lifts and a way to read a finite witness back in a matrix group. [Rational symbols](../PoleFraction.lean) act on $F[t]$ modulo finite-rank maps. [Elementary shears](../PoleSpecial.lean) lift, and [the determinant correction](../PoleGamma.lean) allows a general linear input. The [shift](../PoleShift.lean) sends $(u,v)$ to $(tu+v(0),(v-v(0))/t)$. Conjugating the constant action frees precisely the first constant block. [PoleTrace](../PoleTrace.lean) verifies the hypotheses. [Finite restriction](../PoleReflection.lean) collects the ranges of all the differences from the identity in one finite filling and restricts to their sum together with the constant block. [PoleProduct](../PoleProduct.lean) identifies the product being tested.
3. **Determinant one.** A first failing weight could occur above its boundary degree. An argument using vanishing at smaller weights to normalize the determinant would then need extra care after suspension. [BoundaryDegree.special_surjective](../EdgeSurjection.lean#L45) works in degree $d\ge3$ at every positive weight less than $d$ with no such hypothesis. Characters have only weight $d$ in degree $d$. For a mixed component of bidegree $(a,b)$ in a character twist, represent the second primitive factor in rank $b-1$ if $b\ge2$ or rank one if $b=1$. Both are at most $d-2$. Tensoring with a line preserves this rank, so one coordinate is available for the inverse determinant. See [EdgeMixed](../EdgeMixed.lean).
4. **Returning to fields.** Specialization and the finite-kernel cover for taking roots reduce to the algebraic closures in the table. [The plane argument](Plane.md) gives the extra reduction in degree four. Scalar extension, the two-copy argument and the finite-field specializations apply separately to each prescribed operator.

The Lean target is the stable primitive and Adams model. The comparison with rational Quillen K-theory is an external input to the mathematical interpretation.
