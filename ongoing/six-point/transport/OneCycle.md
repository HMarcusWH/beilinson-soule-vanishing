# One ordinary cycle suffices

**Sharper versions.** [The quadratic bound](Newton.md) reduces the projected cycle to at most $d^2$ terms per input term. [Homological stability](Stability.md) removes the extra padding from this test and reduces the number of Adams steps to $d-1$. The original construction below works without this stability theorem.

The input can now be an ordinary rational cycle $x$ on $\mathrm{GL}_n(F)$ with $\partial x=0$. There is **no diagonal chain and no exterior chain to find**. A fixed recipe using tensor squares, exterior squares, block sums and padding produces a second ordinary cycle $T_{w,d,n}x$. The outstanding task is to bound this second cycle by a chain after some finite padding. The size of that filling is unrestricted.

* [OneCycle.all_iff](../OneTarget.lean#L100) gives this formulation over algebraic closures of finitely generated fields.
* [SingleCircuits.all_iff](../SingleCircuits.lean#L75) restricts the input further to an integral circuit on determinant-one matrices. It suffices to work at the first weight and least rank with a surviving class.
* [PolarCircuits.all_iff](../PolarCircuits.lean#L134) remains available for using the actual supports of diagonal and exterior witnesses.

All three equivalences concern the repository's stable primitive model. Their right sides are open. The comparison with Quillen K-theory is external to these files.

## The prescribed output

For any rising-rank operation $U$ preserving ordinary cycles write

$$
P_{a,b}(U)=\prod_{\substack{1\le i\le b\\i\ne a}}
   \frac{U-2^i}{2^a-2^i}.
$$

Apply the factors in increasing order and interpret scalars as multiples of ordinary padding into the new rank. At the skipped step use just this padding. Define two operations on a rank-$r$ cycle $y$.

* $A(y)$ is the tensor square pushforward, minus twice the exterior square pushforward padded to $r^2$.
* $D(y)$ is the pushforward by $g\mapsto g\oplus g$ at rank $2r$.

The [recursive formula](../OneFilter.lean) and [two operations](../OneOperations.lean) yield

$$
T_{w,d,n}=P_{1,d}(D) P_{w,nd}(A).
$$

The literal output has rank $2^d n^{2^{nd}}$ and support at most $2^d 3^{nd}|\mathrm{supp}(x)|$. These are construction costs, **not estimates on the unknown filling**. Use the homological description for reasoning at large ranks.

For $d>0$, write $\sigma(x)$ for projection of its stable class to the primitives. The [doubling spectrum](../PolarSpectrum.lean) and [Adams compatibility](../PolarAdams.lean) imply

$$
[T_{w,d,n}x] = \iota\,P_{w,nd}(\psi^2)\sigma(x)
$$

in ordinary stable homology, where $\iota$ includes primitives. In particular we need the Adams operator only **after projection**. We do not assume that applying $A$ commutes with padding on the whole group homology. The formula determines the required output before testing stable vanishing.

## Why the window ends at $nd$

[Polar.symbol_bound](../PolarWidth.lean#L94) holds in every characteristic. For a representation $f:G\to\mathrm{GL}_n(F)$, a class $x\in H_d(G,\mathbb Q)$ and every exterior power of $f$, its projected class has only weights $1,\ldots,nd$. The estimate uses the original rank $n$, even for exterior powers of much higher dimension.

Here is the induction. Project the rational character evaluator onto the weight-$w$ quotient for $w>nd$. For each pair of exterior characters $e_i,e_j$, the mixed contribution to the product is built from products of classes in degrees $p,q>0$ with $p+q=d$. By induction their weights add to at most $np+nq=nd$. Thus the projected evaluator obeys the derivation rule on every such pair. It scales by $2^w$ on the characters evaluated at the square. For any rational linear functional on the quotient put $P(X)=\sum_i L(e_i)X^i$, with $L$ the scalar evaluator obtained by composition. The [exterior identity](../PolarLambda.lean) gives $P(0)=0$ and

$$
2^w P(-X^2)=(1+X)^n P(-X)+(1-X)^n P(X).
$$

Evaluation at $-1$ forces $P(-1)=0$ since $w>n$. [Division by $X+1$](../PolarRootLaw.lean) returns the same law at rank $n-1$, ending at zero. Linear functionals separate points. The existing locally finite spectral decomposition converts the vanishing of every higher quotient into the [finite window](../PolarFinite.lean). No uniform rank for primitive representatives is assumed.

## How to reduce the input

Take the least failing weight $w\ge2$ for the given field and then the [least rank](../OneRank.lean) $n$ detecting this weight in the failing degree $d\ge 2w$. The [product rule](Weights.md) gives $n\ge w$. Lift the inverse determinant through the $n$th power map. This [group of roots](../PolarRoot.lean) maps onto the original group with finite kernel, even when the characteristic divides $n$. [Averaging independently at each vertex](../FibreLift.lean) lifts ordinary cycles rationally. The [scalar twist](../PolarTwist.lean) leaves detection unchanged since $w>1$. We therefore have a cycle on $\mathrm{SL}_n(F)$ with nonzero detection.

Use [ordinary circuit extraction](../OneIntegral.lean) inside this support. It is the case $(0,0,x)$ of [the original integral elimination](../Elimination.lean) one degree lower, so it inherits the integral mass bound and support containment. Some extracted circuit still detects. Every cycle on a subset of its support is a scalar multiple of it.

The [subgroup generated by the circuit entries](../OneSource.lean) is finitely generated. Its defining representation stays outside [the closure generated by lower ranks](../PolarBuild.lean) on every finite-kernel cover with finite-index image. The closure permits extensions, isomorphisms, block sums, cancellation of known summands, tensor products and exterior squares. In particular no such cover makes the representation reducible or a tensor product of two smaller factors. [Transfer and lifting](../FibreCover.lean) would otherwise contradict minimality. A partial equivariant contraction as in [AnchorNull](../AnchorNull.lean) in any positive degree below $d$ is likewise impossible.

## What a completion needs

For each remaining circuit prove that $T_{w,d,n}x$ bounds after padding. The equivalence does not supply the bounding chain. It is enough to kill its projection in stable homology. The one-cycle test does not imply a bound on the rank at which this happens. In particular, the polynomial calculation above rules out **high** weights and by itself says nothing about the low forbidden weight $w\le d/2$.
