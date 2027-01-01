# Two pentad rows with arbitrary rational coefficients

**Claim for review.** For every field $F$, every nonzero cycle in the rational alternating projective complex $P_5(F)$ supported on at most two nonzero orbit rows is a scalar multiple of the deletion of **one** six-tuple over $F$. For a nonzero cycle the ratio of the two absolute coefficients is $5:1$ or $2:1$. The second case occurs only in characteristic five.

The proof uses the [equal-magnitude theorem](Short.md) and its finite verification. In particular a nonzero pentad row has nonzero deletion, and two pentads with equal signed deletions are equal in $P_5$. All signs below are rational signs even in characteristic two. The [finite check](pairs/check.py) covers the polynomial arithmetic, exceptional fields and examples. There is no K-theory input.

A consequence is that if **any** extension provides a filling with at most two six-tuples for a base cycle, the base field provides one with at most the same number. Indeed, subtract the base columns. As in the [frame argument](Descent.md), two base faces of a six-tuple force the whole column to be over the base, by normalizing three common entries. Each remaining column therefore contributes at most one base row. Once the nonbase rows cancel, the remainder is a base cycle supported on at most two rows. If it is nonzero it has two rows, so replacing it by a single term even saves one. In particular every *minimal* filling with one or two terms is already over the base up to projectivities.

## Two useful normal forms

Write $[t]$ for the oriented four-point row of $(\infty,0,1,t)$. We use the even and odd transforms described in [the single-pentad argument](Single.md). Call $t$ harmonic if $[t]=0$. Define

$$
 J(t)=\frac{(t^2-t+1)^3}{t^2(t-1)^2}.
$$

This is invariant under the six transforms by substitution of $1-t$ and $1/t$. We use it only as a necessary condition for matching.

If two nonzero faces of a pentad contribute to the **same signed** row, move the omitted positions to the last two slots and normalize the common triple. The deletion signs are now opposite, so the two entries differ by an odd anharmonic transformation. A permutation of the anchors conjugates this transformation to $t\mapsto1-t$. Up to the overall orientation the pentad is

$$
 U=(\infty,0,1,u,1-u),\qquad z=u/(1-u),\qquad
 dU=[z^2]-2[z]+2[u]. \tag{1}
$$

Here $[u]\ne0$, $z\ne0,1,-1$ and $u=z/(1+z)$. The three remaining ratios are $z^2,z,1/z$, giving (1).

If two faces cancel, including a pair of harmonic faces, put them at the last two slots instead. An even transform relates the entries. After swapping if necessary the pentad and its residual faces are

$$
 W=(\infty,0,1,t,(t-1)/t),\quad
 h=-1/(s-2),\quad s=t+1/t,\quad
 x=(t-1)/t^2,\quad y=-1/(t(t-1)),\quad dW=[h]-[y]+[x]. \tag{2}
$$

We can put any specified remaining face at deletion of infinity, because the three anchors may be permuted before deciding which of the last two entries comes first.

## Reduction to one or two four-point rows

Write a nonzero cycle after scaling and orienting as $aP-bQ$ with $P,Q$ distinct nonzero pentad rows and $a,b$ coprime positive integers. Then $a\ne b$ by [Short.md](Short.md), and $dP=bv$, $dQ=av$ for a nonzero integral vector $v$. Each deletion has $\ell^1$ norm at most five. Thus $\max(a,b)\ge2$ and $\lVert v\rVert_1\le2$. We distinguish whether the common deletion support consists of one or two rows.

## One four-point row

Let $m$ be the absolute coefficient of this single row in one pentad's deletion.

**If $m=1$**, set aside one surviving term. The remaining four occurrences pair with cancelling signs, using any two harmonic occurrences as a pair. Use (2) with $h$ the surviving face. As in [Single.md](Single.md), the second cancellation gives either $t^2+1=0$ (an odd stabilizer) or $t^4-t^3+t^2-t+1=0$. Only the latter is possible. Thus $s^2-s-1=0$, $h^2-3h+1=0$ and $J(h)=8$. In characteristic five the cyclotomic polynomial becomes $(t+1)^4$ and $h$ is harmonic, impossible. Otherwise $-t$ is a primitive fifth root of unity **in $F$**.

**If $m\ge2$**, the repeated signed row permits (1). When $[z]\ne0$, the support condition forces $[z]=\pm[u]$, since the term $[z^2]$ cannot kill an isolated coefficient of magnitude two. Equality would leave only $[z^2]$. Thus $[z]=-[u]$ and $z$ is one of $1-u,1/u,u/(u-1)$.

* In the first two cases $z^2+z-1=0$ or $z^2-z-1=0$. In the first case $z^2=1-z$ and in the second $z^2=1/(1-u)$. Both give $[z^2]=[u]$, so $m=5$ and $J(u)=J(z)=8$.
* The third case says $z=-z$, hence characteristic two. Now $[z^2]\ne0$, and $z^2$ must be an anharmonic transform of $z$. Its Frobenius orbit therefore has length dividing the order of that transform, at most three. Since $z\notin\mathbb F_2$, it has degree two or three. In degree two $z^2=1-z$ and again $m=5$, $J(u)=8=0$ in the field. In degree three the transform is even, giving $[z^2]=[z]$ and $m=3$. Here $J(u)\ne0$, since $z^2-z+1\ne0$.

If $[z]=0$, interchange $u$ and $1-u$ if necessary to take $z=2$. This uses the harmonic list and $z\ne-1$, excluding characteristics two and three. Then $u=2/3$ and $z^2=4$. If $4$ is harmonic the characteristic is five or seven. In characteristic five $u$ is harmonic, excluded. In characteristic seven $m=2$ and $J(u)=0\ne8$. If $4$ is nonharmonic it must give the same unordered row as $u$. But $J(4)-J(2/3)=(2197-4\cdot343)/144$, leaving only characteristic eleven after the exclusions. There $4=1-u$, giving $m=1$, contrary to this case.

Consequently two **different** multiplicities on one row can only be $1$ and $5$. The degree-three case in characteristic two and the characteristic-seven case have $J\ne8$ in their respective fields, and in each such case there is just one possible exceptional multiplicity.

**An explicit filling.** Let $\zeta\in F$ be the primitive fifth root supplied by the $m=1$ case. Take

$$
 Y=(\infty,1,\zeta,\zeta^2,\zeta^3,\zeta^4),\qquad
 P_0=(1,\zeta,\zeta^2,\zeta^3,\zeta^4).
$$

Multiplication by $\zeta$ is even on both lists. The five deletions from $P_0$ all contribute the same signed term, and $dY=P_0-5W_0$ for one oriented pentad $W_0$. The ratio of $(1,\zeta,\zeta^2,\zeta^3)$ is $(2+\beta)/(1+\beta)=1+\beta$ with $\beta=\zeta+1/\zeta$, $\beta^2+\beta-1=0$. This ratio satisfies $r^2-r-1=0$. Its square satisfies $h^2-3h+1=0$, and $r^2=1/(1-r^{-1})$. Thus its square lies in its anharmonic orbit. The two roots for $h$ are reciprocal, so this is precisely the surviving row above. Since $d^2Y=0$, $W_0$ has multiplicity one on this row. Orienting to match the given deletions and applying [Short.md](Short.md) to each difference identifies the two pentads with $P_0,W_0$. This proves the claim in the one-row case.

## Two four-point rows

Now $\|v\|_1=2$ and $\{a,b\}=\{1,2\}$. The larger deletion has two copies of each signed row and one harmonic face. In (1), $z^2$ must be harmonic and $[z],[u]$ must be nonzero on distinct rows. This excludes characteristic two. If $z^2=-1$ then $1/u=1-z$, hence $[u]=[z]$, impossible. Swapping the last two points if needed gives $z^2=2$ and $u=2-z$, excluding characteristic three too.

The smaller deletion consists of two surviving terms on distinct rows. Its three remaining faces comprise a cancelling pair and a harmonic singleton, possibly three harmonic faces. Use (2) with $h$ harmonic, so $s\in\{3,3/2,0\}$. The case $s=0$ makes $W$ zero by [Single.md](Single.md). Thus the unordered pairs of $J$-values from the first and one of the last two lines must match.

| Ratios | Constraint | Sum of $J$-values | Product of $J$-values |
| --- | --- | ---: | ---: |
| $z,2-z$ | $z^2=2$ | $19$ | $343/4$ |
| $x,y$ | $s=3$ | $169/4$ | $6859/16$ |
| $x,y$ | $s=3/2$ | $49/16$ | $343/64$ |

Clear denominators in the two differences for each comparison. The odd parts of the gcds are $93$ and $15$, respectively. Excluding two and three leaves characteristic $31$ for $s=3$ and characteristic five for $s=3/2$.

* In characteristic $31$ the two roots for $z$ are $8,23$ and those for $t$ are $14,20$. All coordinates lie in the prime field. In the two four-point rows represented by $4,5$, the vectors in (1) and (2) are $(2,-2)$ and $(1,1)$. They are not proportional.
* In characteristic five, $z^2=2$ forces a copy of $\mathbb F_{25}$ in $F$. Write $\alpha^2=-2$ and encode $a+b\alpha$ by the integer $a+5b$ with $0\le a,b<5$. The two roots for $z$ are encoded by $10,15$ and those for $t$ by $7,22$. For either choice the pentads $U,W$ represent $(\infty,0,1,2,2\alpha)$ and $(\infty,0,1,2,\alpha)$ respectively, with the displayed orientations. Their deletion vectors in the rows $\alpha,1+\alpha$ are $(2,-2)$ and $(-1,1)$. An explicit filling is

$$
                 d(\infty,0,1,2,3,\alpha)=U+2W.
$$

These signed orbit checks persist under every extension since a projectivity between two lists is determined by the images of their first three entries. This completes the proof.

## Reproduction

Run from the repository root with Python 3.12 and the standard library.

```sh
python -IB ongoing/six-point/short/check.py
python -IB ongoing/six-point/pairs/check.py
```

The [second check](pairs/check.py) verifies the table by integer polynomial identities, enumerates both exceptional root sets and checks the signed boundary in characteristic five. It rejects a changed sum and a changed chain coefficient. An additional survey compares all pairs of distinct nonzero pentad rows over the fields of order at most 32 with their full six-tuple dictionaries. The only two-row dependencies, up to scale, have coefficient magnitudes $(1,5)$ for orders $11,16,31$ and $(1,2)$ for order $25$, one pair per field. This survey is a check on the proof, with no extrapolation to larger fields.

The [stored example](certificates.jsonl) named `q25-n3` has **three distinct rows**. It needs two columns despite having the same signed input length as $U+2W$.
