# Finite transcendence degree and four-variable movement

29 December 2026 · Research proof for review · [Rational cover](RATIONAL-COVER.md) · [Prescribed places](PLACE-MOVING.md)

Take the notation of the two linked notes. The subfamily $\mathcal U_{\le d}$ consists of the pure patches $P\subset\Omega$ with $\operatorname{trdeg}_kP\le d$. Write $H_p^{\le d}(A)$ for the homology of the alternating chain complex of intersections with coefficients in $A$. We may take the ambient transcendence degree finite here.

**Theorem.** In characteristic zero for $\operatorname{trdeg}_k\Omega\ge3$ one has
$$
      H_1^{\le d}(S)\simeq K_4^{(2)}(\Omega)_{\mathbb Q}\quad(d\ge3).      \tag{1}
$$
Every class has a representative on patches of degree two. For a finite set $T$ of rational-valued rank-one valuations trivial on $k$, representatives with all their symbols good at $T$ exist on patches of degree at most three. Good means that the entries $x,1-x$ of each generator are units at every chosen valuation. For the simultaneous congruence version, take the discrete places of residue field $k$ and depths $\boldsymbol b$ from [§4](PLACE-MOVING.md#4-simultaneous-high-orders-with-a-bound-of-four).

* If $\operatorname{trdeg}_k\Omega\ge4$, the fixed support and $12N$ bound of [§5](PLACE-MOVING.md#fixed-support-and-rank-for-moving-one-class) in degree one are available on patches of at most four variables.
* If $\operatorname{trdeg}_k\Omega\ge5$, there is an isomorphism
$$
          \operatorname{im}\left(H_1^{\le4}(S_{\boldsymbol b})
                     \longrightarrow H_1^{\le5}(S_{\boldsymbol b})\right)
                                     \simeq K_4^{(2)}(\Omega)_{\mathbb Q}.    \tag{2}
$$

For instance on the elliptic problem one can use $\Omega=k(X)(t_1,t_2)$ for (1) and $\Omega=k(X)(t_1,\dots,t_4)$ for (2). The map to a purely transcendental extension in this bidegree is an isomorphism by localization. The fixed support assertion concerns one original class, allowing all lists of valuations and depths. The image test in (2) uses any one such list.

## 1. Choosing a common point

Suppose $\operatorname{trdeg}_k\Omega\ge d$. Given finitely many subfields $P_i$ of transcendence degree less than $d$ and projectivities $\gamma_i$ over $\Omega$, one can choose $h\in\Omega$ with $\gamma_i(h)$ finite and transcendental over $P_i$ for every $i$. One may impose also finitely many strict conditions of approximation to an already chosen $h_0\in\Omega$ at inequivalent nontrivial rational-valued rank-one valuations trivial on $k$.

Take $W$ the $k$-span of $1$ and $d$ algebraically independent elements. Vary $h=h_0+\beta w$ for $w\in W$ with $\beta\ne0$ of sufficiently high order at the places, using the [product of separators](PLACE-MOVING.md#1-the-quotient-for-one-further-valuation). The minimum of the orders on a finite basis of $W$ bounds the orders of its elements below. Thus all the specified approximations hold.

Let $E_i$ be the relative algebraic closure of $P_i$ in $\Omega$. The projectivity $t\mapsto\gamma_i(h_0+\beta t)$ cannot take all of $W$ to $\mathbb P^1(E_i)$. A projectivity taking three distinct constants there is defined over $E_i$ by sharp transitivity. Applying the inverse would then force $W\subset E_i$. To arrange finitely many conditions simultaneously, use induction. Join a point good for the old conditions to a point good for the new condition by the affine line over $k$ in $W$. If the points coincide we are done. Otherwise each projectivity on the line has some good value, so there are at most two bad scalars for that condition by the same argument with three points. Avoid the finite union.

[CoverFresh](../lean/BeilinsonSoule/CoverFresh.lean) proves this simultaneous choice for arbitrary subfields, charts, nonzero affine scalings and sets $W$ containing the constants and closed under addition of 1 and constant affine interpolation. Its assumption on $W$ is a witness outside each $E_i$. The Lean version uses the cross-ratio identity on three regular inputs and keeps the pole among the bad values. In particular it works for arbitrary characteristic.

In [the projective comparison](RATIONAL-COVER.md#4-why-three-variables-suffice-in-degree-four) each required normalized coordinate of the cone point is just such a projectivity, and the fields for the old lists have transcendence degree at most two. The proof applies for any patch family $\mathcal U_{\le d}$ with $d\ge3$ in an ambient field of transcendence degree at least three. In particular the coning needed for the comparison never uses the entire compositum of the old fields. This proves (1).

## 2. Restricting the places on three-variable patches

Use the active fields and the principal unit groups $M(L)$ of [the exact sequence there](PLACE-MOVING.md#1-the-quotient-for-one-further-valuation), adding a valuation $v$ to the old ones in $T$. We need $H_1^{\le3}(M\otimes\mathbb Q)=0$. An intersection containing elements of the ambient group may still be inactive, so the usual simplex on all patches containing a tuple requires care.

Use ordinary rational reduced bar chains of $M(L)$. We first give a replacement of these chains on active fields. Before coinvariants keep the homogeneous tuples $(g_0,\dots,g_s)$ of elements of $M(L)$ with distinct vertices such that
$$
       w(1-g_i/g_j)=0\qquad (i\ne j,\ w\in T).
$$
At each active field these chains form a free resolution with the usual augmentation. For a finite chain use a new vertex $1+cg$ with $g$ a separator for $v$ against the old places, choosing $c\in k$ to avoid finitely many old residues, zeros and equalities with earlier vertices. This proves the cone identity inside the indicated tuples. After coinvariants the reduced complex omits degree zero. Inclusion in ordinary reduced bar chains is a natural quasi-isomorphism, also at inactive fields where both reduced complexes are zero.

A positive tuple of ratios in this replacement forces activity on any field containing it. In fact for one ratio $u\ne1$, the element $1-u$ has positive $v$-order and order zero at all the old places. Consequently the horizontal augmentation in each positive degree is the augmented simplex on all patches containing the ratios, whenever that set is nonempty. The total complex maps by a quasi-isomorphism to the reduced coinvariants on the eligible tuples satisfying the restriction.

Before coinvariants, coning works through homogeneous degree two. Any eligible pair of ratios lies in a rational patch of degree at most two by the two-parameter argument of [the projective comparison](RATIONAL-COVER.md#4-why-three-variables-suffice-in-degree-four), valid here in any characteristic by Lüroth's theorem. Adding a new ratio needs one further variable. Apply §1 with approximation to a suitable $1+cg$ chosen in $\Omega$ and the maps dividing by the first vertex. This gives a projective resolution through the degree required to compute homology in degrees one and two. Thus the original total augmentation is an isomorphism on homology through degree two.

Finally use the vertical spectral sequence of the **ordinary** reduced bar chains. Squaring is a natural operation on these chains and on the augmentation. The restricted tuples were needed only to prove the augmentation comparison. Vertical homology in degree $j>0$ is $\bigwedge^j(M\otimes\mathbb Q)$ with eigenvalue $2^j$. On the three-variable family total degree two has eigenvalue $4$ only, so the part in bidegree $(1,1)$ is zero. Apply the exact sequence and iterate for all places. The [good-generator proof](PLACE-MOVING.md#3-good-generators-for-finite-avoidance) now gives the assertion about individual symbols.

## 3. A bound for exterior powers

Let $A$ be one of $U,V,W_{\boldsymbol b}$. Let $p,j>0$, $n=p+j\ge3$, $d\ge3$ and $D=d+n-2$. If $\operatorname{trdeg}_k\Omega\ge D$, the map
$$
       H_p^{\le d}(\bigwedge^j A)
             \longrightarrow H_p^{\le D}(\bigwedge^j A)
$$
is zero. In characteristic zero, for $d\ge4$ and $n\ge3$ one may replace $D$ throughout by $d+n-3$. In particular $H_1^{\le4}(\bigwedge^2 A)=0$ in characteristic zero when the ambient field has at least four variables.

**Proof.** For $V$ take the simultaneous projection of [the cover lemma](RATIONAL-COVER.md#5-arbitrary-differential-forms-and-logarithmic-forms). For the other cases use the bar chains of $L^\times$ or $G_{\boldsymbol b}(L)$ respectively. Empty $T$ in the second case reduces to $V$. Write $T_a$ for the total complex on the patches of at most $a$ variables, using these ordinary bar chains. Squaring on the group has eigenvalue $2^j$ on vertical homology of degree $j$. Thus the vertical spectral sequence degenerates at its second page for every patch family, and the eigenvalue $2^j$ part of $H_n(T_a)$ identifies naturally with $H_p^{\le a}(\bigwedge^j A)$. In each total degree the eigenvalues on the successive filtration quotients are distinct, so each eigenvalue isolates its one term without an extension choice.

Set $a_0=2$ in general, or $a_0=3$ in the improved characteristic-zero case. For homogeneous tuples impose the following condition on **every** subtuple of length $s+1$ including the whole tuple. Its ratios must lie in some rational patch of at most
$$
      e(s)=
       \begin{cases}
           s & 0\le s\le a_0,\\
           d+s-a_0-1 & s>a_0
       \end{cases}
$$
variables in $\Omega$. This condition on the ratios is tested globally in $\Omega$ also when defining the subcomplex on an intersection. It is preserved by deletion, translation and squaring. Every tuple in a patch of at most $d$ variables qualifies. For $s=1$ this follows by adjoining one element. For $s=2$ use Lüroth's theorem as above. For $s=3$ in the improved case, three independent ratios generate a pure field. If they are dependent and generate a field of transcendence degree two, its model is a unirational surface and is rational by [Castelnuovo's criterion, Corollary 2.2](https://websites.umich.edu/mmustata/lecture5_rationality.pdf#page=3). The smaller degrees are already covered. For all larger $s$ the input patch itself suffices.

Within $T_D$ use the subcomplex on tuples satisfying this condition, where $D=e(n+1)$. The map from $T_d$ factors through this subcomplex. Its horizontal augmentation in bar degree $s\le n+1$ is exact onto all the qualifying tuples modulo translation. Indeed the full tuple has a witness of size at most $e(s)\le D$, and the patches of size at most $D$ containing its ratios form a simplex. For higher $s$ the same assertion holds onto the qualifying tuples possessing such a witness. Taking horizontal homology therefore computes total homology in degree $n$ by the qualifying tuples modulo translation.

Before coinvariants the qualifying tuples give a free resolution through degree $n$. To cone a finite chain use §1 for every old nonempty subtuple with a chosen witnessing field. The desired projectivity is division by the initial vertex of that subtuple. For $G_{\boldsymbol b}$ impose sufficiently high orders of approximation to $1$. Each new ratio is transcendental over the old witness, so the enlarged subtuple needs at most one more variable, allowed by $e(s+1)\ge e(s)+1$. All old witnesses have at most $e(n)<D$ variables. This proves exactness through degree $n$. Comparison to the unrestricted resolution gives an isomorphism on homology in degree $n$ after coinvariants. The augmentation commutes with squaring, so the intermediate homology has eigenvalue $2^n$ only. As $j<n$, the indicated part of the map is zero.

## 4. Proof of the two depth bounds

For the fixed cycle $z$ on at most three-variable patches choose once a finite chain $t$ with $\partial t=z$ in the complex with coefficients in $\bigwedge^2 V$ on at most four-variable patches, by §3. Apply the [four-term identity on the intersections](PLACE-MOVING.md#4-simultaneous-high-orders-with-a-bound-of-four) as in the original [fixed support argument](PLACE-MOVING.md#fixed-support-and-rank-for-moving-one-class). Each of the $N$ wedges in $t$ gives at most four, and each occurs in three faces. There are at most $12N$ wedges across all the edge coefficients. Their fields are fixed. Their degrees can grow.

By (1) the groups $H_1^{\le d}(S)$ for $d=3,4,5$ identify compatibly with $K_4^{(2)}(\Omega)_{\mathbb Q}$. The preceding moving construction on the four-variable family maps onto this group. If a class in $H_1^{\le4}(S_{\boldsymbol b})$ maps to zero, use the [two exact sequences](PLACE-MOVING.md#5-the-simultaneous-congruence-version-on-the-cover) on this family. Write $Q=\bigwedge^2 V/\bigwedge^2 W_{\boldsymbol b}$. By the first sequence the class comes from $H_2^{\le4}(Q)$. By the second and $H_1^{\le4}(\bigwedge^2 W_{\boldsymbol b})=0$ it even comes from $H_2^{\le4}(\bigwedge^2 V)$. Section 3 with $n=4,d=4$ kills the latter image on passing to five variables. Naturality of the connecting map proves (2).

## 5. Scope and replay

The simultaneous projective choice is formalized. The bar comparison, the rationality input for surfaces, the weight comparisons and the homological applications are paper arguments. Run

~~~sh
cd lean
lake build BeilinsonSoule.CoverFresh
lake build
python3 -X utf8 -IB verify_incidence.py ../../check
~~~

Compare [the valuation approximations in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Curves/PlaceOrder/WeakApproximationFinset.lean), [the common-horizon argument](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4/NativeTensor/S5.lean) and [the cone argument in the math catalogue](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/177.md). The number of variables in (2) is fixed. A depth-independent finite-dimensional space of entries would give vanishing. The proof does not give such a space.
