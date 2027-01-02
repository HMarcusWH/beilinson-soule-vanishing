# The stable primitive conjecture and integral circuits

**Subsequent refinement.** [Transport and loop groups](transport/README.md) strengthens the numerical and qualitative tests below. The profile $(4,16,2)$ is covered, as are all fixed-rank inputs of total support at most 29. See [TorusCircuits.all_iff](TorusCircuits.lean#L77) for the residual test. This page records the preceding arguments.

**1 January 2027.** Lean proves the following equivalences. The assertion in each row is open. The left side throughout is the repository's `WeightProof.BeilinsonSoule`, formulated using stable primitive rational homology of general linear groups. Identifying this with other formulations of motivic vanishing is a separate comparison.

| Lean equivalence | What one would need to prove |
| --- | --- |
| [Stages.all_iff](Stages.lean#L105) | Over algebraic closures of finitely generated fields, every witnessed cycle bounds after some finite padding. |
| [StableBounds.every_iff](StableBounds.lean#L182) | For fixed input parameters, there is a uniform output rank and support bound for all fields. The filling stays over the input field. |
| [StableBounds.finite_iff](StableBounds.lean#L189) | Uniform output rank and support suffice on integral circuits over finite fields alone. The filling can use the algebraic closure. |
| [FullCircuits.all_iff](FullCircuits.lean#L175) | Over algebraic closures of finitely generated fields, the restricted integral circuits below bound after some finite padding. No quantitative estimate is required here. |

## Parameters and equations

Use weight $q=w+1$ with $w>0$, degree $d\ge 2q$ of either parity and representative rank $r\ge\max(7,d,2^w+2)$. The project already treats weight one. Take an arbitrary witness rank $n\ge\max(r,\binom r2)$. Use $G=\mathrm{GL}_r(F)$ and $H=\mathrm{GL}_n(F)$ with $J$ the block inclusion and $L$ the exterior square followed by block inclusion. The scalar is $c=r-2^w\ge2$.

The cycle $z$ on $G$ is in degree $d$. The witnesses $a$ on $G\times G$ and $b$ on $H$ have degree $d+1$. The [input equations](WitnessTransfer.lean) are

$$
\partial z=0,\qquad
\partial a=\Delta_\# z-i_{1\#}z-i_{2\#}z,\qquad
\partial b=L_\#z-cJ_\#z .
$$

At support budget $m$, require $s_z+s_a+s_b\le m$ with $s_x$ the collected support size. An [integral generator](Elimination.lean) also has bounded input mass and only scalar multiples as solutions supported on those same slots. The decomposition preserves sub-supports. The output is $s\ge r$ and a rational $(d+1)$-chain $y$ on $\mathrm{GL}_s$ with $\partial y=(\mathrm{pad}_{r,s})_\#z$. In the uniform tests, **both** $s$ and a bound on $s_y$ must be chosen before the field and the three chains, but may depend on $w,d,r,n,m$.

The [fixed-rank test](Growth.md) sets $r=d=2q$ and imposes $s=r$. Its small-support estimates concern those parameters. Changing representatives or splitting into circuits can change the support budget.

## Why the stable equivalences hold

1. [Stages.of_eigen](Stages.lean#L51) represents a stable Adams eigenvector by a primitive cycle at a cofinal rank. By the [exterior defect identity](Tensor.lean), its defect dies in the direct limit. This yields an ordinary witness at some later rank $n$. The output rank can be different again. The converse uses the kernel criterion for a direct limit. This proof never requires a bound on the rank at which stabilization becomes injective.
2. [StableBounds.common_rank](StableBounds.lean#L30) intersects the stable kernel with the vector space of chains on a fixed finite set. A finite basis of that intersection dies at a common stage, even when the coefficients vary. If uniformity failed, take increasingly bad examples in a sequence of fields. Their ultraproduct has a fixed finite set of slots. A common rank and finitely many basis fillings there transfer to the sequence, contradicting the examples. The common-rank step precedes the support argument.
3. For the converse, [Approximation.embeds](Approximation.lean#L51) realizes a finitely generated field in an ultraproduct of finite fields. Lift each of the three chains to finite supports over the product ring. [WitnessTransfer.eventually_rank](WitnessTransfer.lean#L86) transfers the equations on these supports. The finite-field bound on generators gives a bound of $mB$ on a whole triple by linear combination. [Compact.reflect_fill](Compact.lean#L34) recovers a filling at the specified rank over the ultraproduct of algebraic closures. The project's specialization theorem reflects stable nullity along the extension. This proves the implication for every field without using a logarithmic converse.

## What a surviving circuit would have to do

[FullCircuits.Residual](FullCircuits.lean#L32) lists the simultaneous requirements. They are necessary conditions. Establishing them for a particular triple would not show the class is nonzero.

* [Fresh](Fresh.lean) and [FreshCircuits](FreshCircuits.lean) change the cycle by a boundary, repair both witnesses and remove repetitions relative to the repaired boundaries. [BiColors](BiColors.lean) separates both sets of edges. For distinct vertices $x,y$ of a cycle tuple, $L(xy^{-1})$ lies outside $J(G)$ and $J(xy^{-1})$ lies outside $L(G)$. [Avoid](Avoid.lean) also separates the exterior witness vertices modulo $L(G)\cap J(G)$. These changes precede integral circuit decomposition. All three restrictions pass to sub-supports.
* For **every** subgroup $U$ containing $J(G)$ that still separates the $L$ edges, cut $b$ at each maximum right-coset count $k=2,\ldots,d+1$. Write $b_{\ge k}$ for the high part. The difference $\partial b_{\ge k}-(\partial b)_{\ge k}$ represents $cJ_\#[z]$. It must have at least $\lceil(d+2)/3\rceil$ terms, at least four in even degree, and some tuple of distinct vertices. Each term comes from a simplex attaining exactly $k$. Thus $s_b\ge d$. [SubgroupLayers](SubgroupLayers.lean) works in both directions, with the reverse class $-L_\#[z]$.
* For $d=2h$, one has $s_z\ge\max(4,h+1)$ and $s_a\ge\max(4h+8,7h-1,D(h,0))$, where $D$ is the [harmonic sum](Growth.md#the-surviving-range). Every direction has at least four mixed sources. The crossing and component tests also apply in odd degree.
* [PaddedOverlap](PaddedOverlap.lean) excludes a split at any representative cost. A finite subgroup accounting for all [path offsets](Gauge.lean) in the padded image would already give such a split. The single and simultaneous relabelling tests, [scalar height](PencilWitness.lean) and [rank drop](RankDrop.lean) further restrict these supports.

The unresolved step is to construct a filling for every triple meeting these requirements, or to show that a nonzero stable class cannot meet them. Counting terms eventually runs out of force when all three supports grow. Finiteness of each individual field provides no uniform bound on either the size of an orbit or the order of its holonomy group.

## Related proof patterns checked

* The fixed finite carrier in [zeta-23-lean, R3FiniteRecurrence](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Common/R3FiniteRecurrence.lean) and the kernel bookkeeping in [QuotientImageFiltration](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Common/QuotientImageFiltration.lean) are useful distinctions here. [Orbit](Orbit.lean) proves its own finite carrier for one term. A bounded support at each iterate would not on its own bound the union.
* The [subdivision homotopy in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/Singular/SubdivisionBarycentricHomotopy.lean) concerns singular simplices. Here the relative construction has to respect right translation and preserve a prescribed boundary on normalized group tuples.
* The [finite-stage descent in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Algebra/Modules/DirectLimitIsomorphismDescent.lean) concerns module isomorphisms. Here the finite-dimensional object is the stable kernel restricted to a fixed support.

These are comparisons of proof methods. The extension imports the pinned project and mathlib. No donor theorem supplies the missing uniform estimate.
