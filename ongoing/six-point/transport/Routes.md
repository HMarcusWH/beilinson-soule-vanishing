# Projecting any matched pair and allowing infinite groups

[Finite-group criterion](FiniteMoves.md) · [Lean statement](../HornRoutes.lean) · [Group comparison](Comparison.md)

The [equivalence](../HornRoutes.lean) applies to any matched input. It removes the Adams hypothesis on the input. It also permits the group supplying all the matches to be virtually free or to preserve a complete flag after restriction to a finite-index subgroup.

## The matrix problem

Take any $q\ge2$ and $d=2q$ over an algebraic closure of a finitely generated field. Start with **any** two lists $A,B$ of $d+1$ invertible matrices of common size. Require that for every $i$ there is some $g_i$ with $A_jg_iB_j^{-1}$ a signed permutation matrix whenever $j\ne i$.

For $i=1,\ldots,d$, skipping $q$, replace the current pair $(A,B)$ by

$$
\left(A^{\otimes 2}\oplus 2\Lambda^2B\oplus 2^i B,
      B^{\otimes 2}\oplus 2\Lambda^2A\oplus 2^i A\right)
$$

using the old pair on both sides. A coefficient denotes a block multiplicity. Call the result $a,b$. The matrix sizes change by $n\mapsto n^2+2\binom n2+2^in$ at step $i$.

**Open assertion.** Choose a positive integer $k$ and a common auxiliary list $u$. For some representatives $X,Y$ of $u+ka,u+kb$ in the [stable monoid](Comparison.md), find a single coset $Hv$ meeting all

$$
C_i(X,Y)=\bigcap_{j\ne i}X_j^{-1}P_mY_j,
$$

where $m$ is their common rank and $P_m$ is the signed permutation group. The subgroup $H$ may be any one of the following.

* A finite group.
* A group with a free subgroup of finite index.
* A group whose natural representation becomes simultaneously upper triangular after restricting to a subgroup of finite index, allowing conjugation and identity padding.

`Horn.weak_iff` proves that this assertion for all the indicated fields and weights is equivalent to stable primitive Beilinson–Soulé vanishing. The first possibility alone also gives an [equivalence](../HornSelect.lean). Neither version bounds the enlarged rank.

## Why this projection works

The [block construction](../HornMatrices.lean) applies $\Psi-2^i$ to the difference of the two generators of $W_d$ at the chain level. The [full product](../HornPolynomial.lean) kills all other weights on homology. It multiplies weight $q$ by the nonzero integer $\prod_{1\le i\le d,\ i\ne q}(2^q-2^i)$. This uses the [weight bound](../FramePrimitive.lean) on stable primitives. All individual faces of the resulting difference are zero in $W_{d-1}$. A [normalized filling](../HornTerminal.lean) can therefore be used to recover a finite group whenever the projected class vanishes.

## The subgroup supporting the class

The following stronger statement holds before projecting. Suppose one coset $Hv$ meets every $C_i(A,B)$ in common rank $n$. Choose $h_i\in H$ such that $A_jh_iv=p_{ij}B_j$ for $j\ne i$, with $p_{ij}\in P_n$. Set $p_{ii}=1$. Put $S=P_n^{d+1}$ and $p_i=(p_{ij})_j$. In the ordinary homogeneous chains on $\mathrm{GL}_n$ form

$$
z=\sum_{s\in S}\left[(s_j A_j)_j\right]-
                 \sum_{s\in S}\left[(s_j B_jv^{-1})_j\right].
$$

For the face deleting $i$, [match the sheets](../HornShifts.lean) by $s\mapsto sp_i$. The two surviving tuples differ by right translation by $h_i$. Thus the boundary vanishes already in $H$-coinvariants. Choose one representative $r$ for each left coset $rH$ in $\mathrm{GL}_n$. Project $rh$ to $h$, separately at every vertex. This is equivariant for right multiplication by $H$. The [prism](../AnchorTransport.lean) comparing this map followed by inclusion with the identity respects these coinvariants. Consequently we obtain a cycle $c$ on $H$, of support at most $2|S|$, with

$$
|S|\left([A]-[B]\right)=\operatorname{comparison}
   \left(\operatorname{symbol}(\iota,[c])\right)\quad\text{in }H_d(W),
$$

where $\iota$ is the inclusion of $H$. Here $\operatorname{symbol}$ denotes stabilization followed by projection to the primitive summand. The [signed calculation](../HornSubgroup.lean) works over all fields. The more general [cover calculation](../HornRead.lean) also allows translations depending on the sheet.

## Consequences for a surviving class

If the projection to weight $q$ is nonzero, **every** such $H$ must supply a nonzero detection on homology. For each subgroup $L$ of finite index in $H$ a [transfer](../HornSurvivor.lean) supplies a detecting cycle on $L$ of support at most $2[H:L]|P_n|^{d+1}$. Free groups cannot do so in degree at least two. For a representation preserving a complete flag, [eliminate the strictly upper triangular part](../FlagBlocks.lean). Squaring on a diagonal group acts by $2^d$ on its $d$th homology. The two exterior copies remove the off-diagonal tensor terms, so the [primitive image](../HornFlag.lean) has only weight $d$. This argument for flags has no lower-weight hypothesis.

The separate [construction rules](../PolarBuild.lean) also exclude representations formed from ranks below $q$ by extensions, direct sums, cancellation, tensor products and exterior squares, provided the indicated positive products have zero weight-$q$ image. In degree four at weight two this hypothesis holds unconditionally.

Finally, a common auxiliary summand cancels in $W_d$ and multiplication by $k$ preserves nonvanishing. Thus the same obstruction applies to every enlargement. On the projected pair the entire class has weight $q$. If any permitted group works, its class must be zero. This proves the reverse implication of the [weaker group test](../HornRoutes.lean). It gives a restriction on every hypothetical survivor. A construction producing such a common group in general remains missing.
