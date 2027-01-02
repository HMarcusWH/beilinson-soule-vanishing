# From an invariant flag to its diagonal blocks

The map on rational group homology of any upper block triangular representation is unchanged if all off-diagonal blocks are erased. This holds in every degree over every field. The [Lean theorem](../FlagBlocks.lean) treats an arbitrary labelling of the coordinates by nonnegative integers. The hypothesis on the representation says that entries below the corresponding blocks vanish for every group element.

The [application to loop groups](../FlagCover.lean) uses arbitrary finite-index subgroups. For any one of the tested directions, suppose that each component image is virtually free or preserves a complete flag after passing to a finite-index subgroup and changing basis. Then the input bounds after padding. The component groups, covers and bases may differ. The exact conclusion in the opposite direction is that a detecting component survives removal of all upper off-diagonal blocks for **every** invariant flag on **every** finite cover. One cannot conclude that each remaining diagonal block detects separately from this result alone.

## Relative filling

Use homogeneous tuples, the raw differential $D$, right translation $R_t$ and full normalization $N$. Let $K\le H$. Write $v\sim w$ if $v-w$ is a linear combination of $R_k y-y$ with $k\in K$. A set map $r:H\to K$ satisfying $r(hk)=r(h)k$ is obtained by picking one representative in each right $K$-orbit. For $Dy\sim 0$ the class of $N r_\#y$ is defined in $H_i(K)$. If this class vanishes, [the prism comparison](../ShearCoinvariants.lean) gives $y\sim Dv$. The converse follows by applying $N r_\#$.

Suppose that $t^{-1}kt=\sigma(k)$ and $\sigma_*$ acts by the scalar $c_i\ne 1$ on $H_i(K)$. A prism between the two maps $h\mapsto r(ht)$ and $h\mapsto\sigma(r(h))$ shows that $R_t$ induces $\sigma_*$ on the relative cycles. Therefore

$$
T_i=\frac{R_t-c_i I}{1-c_i}
$$

takes degree-$i$ relative cycles to relative boundaries and satisfies $NT_i=N$ on all chains. See [the translation operator](../ShearOperator.lean).

## Induction in degree

Take $f,g:G\to H$ with $f(a)^{-1}g(a)\in K$ for all $a$. Suppose $f(G)$ normalizes $K$ and commutes with the chosen $t$ in each positive degree. Start with $E=f_\#-g_\#$. It is a chain map and commutes with translations by $G$ via $f$ modulo the relations. A cone suffices to solve degree zero.

Suppose at degree $i-1$ that $p$ is equivariant and $Ey-Dp(y)\sim0$ for every raw cycle $y$ in that degree. For each degree-$i$ chain $x$, the element $Ex-p(Dx)$ is a relative cycle. Apply $T_i$ to it and choose a relative filling on each tuple with first vertex $1$. Extend these choices equivariantly to obtain $q$. The membership calculation in [ShearExtend](../ShearExtend.lean) shows that the resulting error stays in the relation space. Replace $E$ by $T_i E$ and $p$ by $q$. This gives the next induction hypothesis.

For a normalized group cycle $x$ we have $NDx=0$, so $Np(Dx)=0$ by equivariance. After applying $N$ to the last correction we obtain a filling of $f_\# x-g_\# x$. The proof in [ShearDescent](../ShearDescent.lean) and [ShearEquality](../ShearEquality.lean) allows any operators satisfying the same four compatibility properties and relative filling condition.

## Matrices

Let $e$ be the coordinate idempotent for a cut of the flag. The subgroup $K$ consists of $1+y$ with $ey=y$ and $ye=0$. Products of two such $y$ are zero. For an upper block matrix $u$ the commutator $eu-ue$ is its upper off-diagonal part. Subtracting it gives a representation $f$ from the original representation $g$. Take $t=(1+e)^{-1}$ in characteristic different from two. It commutes with $f$ and $t^{-1}(1+y)t=1+2y=(1+y)^2$. Hence $c_i=2^i$ by [squaring on an abelian group](../GridPower.lean). In characteristic two squaring is the trivial group map, so positive rational homology of $K$ vanishes and one can use $t=1$, $c_i=0$.

[ShearBlock](../ShearBlock.lean) implements this argument for a field algebra, reusing the subgroup and normalizer in [WeightProof.Shear](../../../projects/lean-k-theory/WeightProof/Shear.lean). [FlagCut](../FlagCut.lean) applies it to consecutive cuts of an invariant flag. Each step retains the previously cleared entries. For a complete flag the result lies in the [diagonal image](Torus.md), including when only the total input becomes primitive.
