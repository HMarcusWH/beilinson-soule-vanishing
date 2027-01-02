# Detecting the first forbidden weight

[Lean equivalence](../PolarCircuits.lean) · [Rank bound and derivation](../PolarLeibniz.lean) · [Transport guide](README.md)

A component of a witness supplies an ordinary homology class. Its primitive projection and its Adams weight were initially unknown. A single linear map now retains precisely the weight needed in the obstruction test. At a first possible counterexample this map has a tensor product rule, even when the input class is an arbitrary cycle.

All groups below are discrete. All homology and linear spaces are rational. Write $q$ for the actual weight, so that the circuit code uses $q=w+1$.

## Two different operators

Let $V_d$ be the direct limit of $H_d(\mathrm{GL}_n(F))$ under block padding. Let $K_d$ denote the project's stable primitive space. In positive degrees there is a projection $P_d:V_d\to K_d$ given on $V_d$ by

$$
P_d=\prod_{j=2}^{d}\frac{D-2^j}{2-2^j},
\qquad D=(g\mapsto g\oplus g)_*.
$$

Here we identify $K_d$ with its image. The weight operator $\psi$ on $K_d$ is tensor square minus twice exterior square. Confusing the two operators would identify every primitive with weight one.

To prove the projection formula, take the stable reduced diagonal $\delta$, the block sum $J$ from the stable pair space and simultaneous doubling $D'$. The direct limits commute with the constructions used here by [explicit compatibility](../PolarDouble.lean). The [identities](../PolarLaws.lean) include

$$
J\delta=D-2,\qquad \delta D=D'\delta,\qquad JD'=DJ.
$$

By the [product calculation](../GridGenerate.lean), $\delta x$ is a sum of external products of positive degrees $a+b=d$. Both degrees are strictly smaller than $d$. Induction puts each such product in the span of $D'$-eigenspaces $2^j$ with $2\le j\le d$. Thus $(D-2)x$ belongs to the corresponding span for $D$. There $D-2$ is invertible, so subtracting the inverse image gives a $2$-eigenvector. Its reduced diagonal is zero because $2$ is absent on the positive products. This proves the [spectrum and kernel statement](../PolarSpectrum.lean), including $d=1$ when the product span is zero.

## From arbitrary cycles to a linear test

For $f:G\to\mathrm{GL}_n(F)$ put $\sigma(f,x)=P_d f_*x$. If $x$ is primitive, this is its existing stable value under $f$. For arbitrary $x$, the [projection kills](../PolarProject.lean) all block sums of positive external products. Consequently $\sigma(f\oplus g,x)=\sigma(f,x)+\sigma(g,x)$.

The [character calculation](../PolarCharacter.lean) and [compatibility argument](../PolarAdams.lean) give

$$
\psi\,\sigma(f,x)=\sigma(f\otimes f,x)-2\sigma(\Lambda^2 f,x).
$$

This requires care because $P_d$ need not commute with the functor $\Lambda^2$ alone. The linear combination on the right is stable under padding and scales by two under $D$. It therefore factors through $P_d$ and agrees with $\psi$ there.

Define $W_{d,q}=K_d/(\psi-2^q)K_d$ and let $T_q(f,x)$ be the class of $\sigma(f,x)$ in $W_{d,q}$. Every individual vector of $K_d$ lies in a finite span of $\psi$-eigenspaces by the character law at a stage representing that vector. A polynomial projection on the span containing a prospective preimage proves [injectivity on the matching eigenspace](../PolarWeight.lean). There is no global bound on the representing rank in this argument.

## Tensor products

The product $\mu:K_a\times K_b\to K_{a+b}$ for $a,b>0$ comes from the external product followed by tensoring the two matrices and applying $P_{a+b}$. The [terms introduced by padding](../PolarExternal.lean) factor through a trivial map on a positive-degree factor. Doubling either argument multiplies the output by two. This proves [factorization](../PolarProduct.lean) through both primitive projections.

For fixed $x$, the function $B(f,g)=\sigma(f\otimes g,x)$ is symmetric and additive in each representation. Substituting the virtual operation $\Psi f=f\otimes f-2\Lambda^2 f$ in both arguments preserves biadditivity by the [three sectors of the alternating square](../PolarWedge.lean). The character identity on a single general linear group proves $\psi B(f,f)=B(\Psi f,\Psi f)$. Polarize at $f\oplus g$ and divide by two in the rational target. The [result](../PolarIdentity.lean) is valid also when the field has characteristic two. In particular [Adams preserves the product](../PolarMultiply.lean), so weights on positive products add.

Suppose $2q\le d$ and all smaller positive weights satisfy the vanishing statement over $F$. If $a+b=d$ and $i+j=q$ with all entries positive, at least one of $a\ge 2i$ and $b\ge 2j$ holds. The corresponding factor vanishes. By [linearity on finite spectral spans](../PolarObstruction.lean), $T_q$ therefore kills every such product. The same conclusion follows from vanishing in all smaller degrees. In weight two the hypothesis follows from the existing weight-one theorem.

On the reduced diagonal for $(f,g)$ this gives the [derivation rule and rank bound](../PolarLeibniz.lean)

$$
T_q(f\otimes g,x)=\dim(g)T_q(f,x)+\dim(f)T_q(g,x),
\qquad \dim(f)<q\Longrightarrow T_q(f,x)=0.
$$

The rank claim uses the original spectral tangent theorem applied to $T_q$ on polynomial representations of $\mathrm{GL}_n$, where $\psi$ acts on the target by the scalar $2^q$. Every weight in its spectral law lies in $[1,n]$.

## What changes in the circuit test

Take any subspace $S\subset W_{d,q}$ missing $T_q(\mathrm{id},[z])$. The inverse image of $S$ in cycles contains boundaries and is reflected by padding. Use this inverse image in the [component argument](../AnchorDetection.lean). In each direction there must be a single component with a class detected outside $S$. This holds on every finite-index subgroup of that component image by [transfer](../PolarTest.lean). The component can depend on the subspace and the direction.

[PolarCircuits.all_iff](../PolarCircuits.lean#L134) proves that restricting to these circuits, together with vanishing in earlier weights, is equivalent to the full stable primitive statement. Its reverse implication uses induction on the weight over each algebraic closure, including a new invocation of the integral circuit decomposition in the induction step. It never assumes vanishing in the weight under test.

**Open step.** These conditions constrain a hypothetical first counterexample. They do not prove that the necessary components are absent, or that all such circuits bound.
