# Avoiding prescribed valuations on the rational cover

29 December 2026 · Research proof for review · [Rational cover](RATIONAL-COVER.md) · [Local symbols](LOCAL-SYMBOLS.md)

Keep the full family of finite purely transcendental patches in $\Omega/k$ from [the cover calculation](RATIONAL-COVER.md). The coefficient system in this note is
$$
      S(L)=\langle x\wedge(1-x)\mid x,1-x\in L^\times\rangle
                      \subset\bigwedge^2 V(L),\qquad
      V(L)=(L^\times/k^\times)\otimes\mathbb Q .
$$
It agrees with the logarithmic test on the intersections in characteristic zero. In positive characteristic the same projection of Steinberg relations applies since $U(k)=0$ rationally.

Let $T$ be a finite set of nontrivial, pairwise inequivalent, rational-valued rank-one valuations on $\Omega$ trivial on $k$. Use additive notation for the valuations. Restrictions to a subfield may be trivial or proportional. Put
$$
       V_T(L)=\bigcap_{w\in T}\ker(w:V(L)\to\mathbb Q),
       \qquad S_T(L)=S(L)\cap\bigwedge^2 V_T(L).
$$

**Theorem.** For every finite $T$, inclusion induces an isomorphism
$$
                   H_p(S_T)\ \longrightarrow\ H_p(S)
                        \qquad (p>0).                            \tag{1}
$$
In particular every possible class in $K_{m+2}^{(2)}(\Omega)_{\mathbb Q}$, $m\ge2$, can be represented on this cover by coefficients in $S_T$. If two such representatives are homologous they are already homologous with the same avoidance condition. The result is uniform in the number of places, but the representative can depend on $T$ and additional patches are allowed.

## 1. The quotient for one further valuation

Fix $v$ inequivalent to all $w\in T$. Call an intersection field $L$ active if $v|_L$ is nontrivial and is inequivalent to every nontrivial $w|_L$. Activity is upward closed. For an active $L$, let
$$
  M(L)=\{u\in L^\times\mid v(u-1)>0,\quad
                       w(u)=0\text{ for every }w\in T\}.
$$
Here $v(0)=+\infty$. At an inactive field take $M(L)$ to be the trivial group. At active fields these groups inject into $L^\times/k^\times$, since a constant congruent to 1 is 1.

There is an exact sequence of coefficient systems
$$
       0\longrightarrow S_{T\cup\{v\}}
        \longrightarrow S_T\xrightarrow{\ \iota_v\ }
             M\otimes\mathbb Q\longrightarrow0,\qquad
       \iota_v(a\wedge b)=v(a)b-v(b)a .                          \tag{2}
$$
For the kernel, contraction on the exterior square of a vector space kills exactly the exterior square of the kernel of the functional. Split off a vector of value one if the functional is nonzero. On $V_T(L)$ the restricted functional vanishes at every inactive field. For the image, the contraction of $x\wedge(1-x)$ is a multiple of the class of a unit reducing to 1 at $v$. Check in turn the cases $v(x)>0$, $v(1-x)>0$, both valuations zero, and $v(x)=v(1-x)<0$. In the last case $(1-x)/x$ has residue $-1$ and one may multiply it by $-1$. Contraction of a tensor in $\bigwedge^2 V_T$ also lies in $V_T$. After clearing rational denominators these two conditions give exactly the required containment.

For surjectivity take $u\in M(L)$ different from 1, with $L$ active. Find $g\in L^\times$ such that
$$
                   v(g)>0,\qquad w(g)=0\quad(w\in T).
$$
Here is a direct proof. For each distinct nontrivial restricted old valuation $w$, find $h$ with $w(h)=0$ and $v(h)>0$. Otherwise $\ker w\subseteq\ker v$ on rationalized units, forcing proportionality. A negative proportionality between two nontrivial valuations is impossible by applying them to $1+y$ with $w(y)>0$. Replace $h$ by $h/(1+\lambda h)$ for a suitable nonzero $\lambda\in k$. This makes all the old valuations nonnegative and preserves its order zero at the selected $w$. Only finitely many residues must be avoided. A general $k$-linear combination of these functions has order zero at each old nontrivial valuation, since the cancellation conditions are proper linear subspaces. Its $v$-order is positive. If no old valuation is nontrivial use any element of positive $v$-order.

For a general nonzero $c\in k$ write
$$
                 u=u_1u_2,\qquad u_1=1+cg,\qquad u_2=u/u_1 .
$$
Both $u_i$ reduce to 1 at $v$ and are different from 1. At every old valuation both $u_i$ and $1-u_i$ have order zero. Indeed choose $1+c\bar g$ distinct from 0, 1 and $\bar u$ at each old place and exclude the possible identity $1+cg=u$. Now
$$
     \sum_{i=1}^2\frac{(1-u_i)\wedge u_i}{v(1-u_i)}
                         \ \in S_T(L)
          \quad\text{contracts to the class of }u.               \tag{3}
$$
Only two symbols are needed per unit. The choices in (3) need not be functorial.

## 2. Why removing the inactive terms is harmless here

We prove that the augmented Čech complex of $M\otimes\mathbb Q$ is exact. The vanishing convention at inactive fields matters. Using unrestricted intersections would not compute (2).

First consider the additive chain complexes of group homology for the discrete groups $M(L)$, using rational **reduced** normalized bar chains. They have no positive-chain generators at an inactive field. In a positive bar degree fix a nondegenerate tuple of elements of $M(\Omega)$. It occurs precisely on simplices of patch indices whose intersection contains the tuple and is active. The tuple must have a witness in a purely transcendental patch. Conversely, if it has such a witness, the complex of these active simplices is nonempty and has exact augmented chains.

In fact for any finite subcomplex choose $h$ transcendental over the compositum of its patches and a witnessing patch, with
$$
                       v(h)>0,\qquad w(h)=0\quad(w\in T).
$$
Start with a separator as in §1 over $\Omega$. To it add $b^N t$ where $b$ has positive order at all the finitely many places, $t$ is transcendental over all existing data and $N$ is large. To get $b$, take a product of separators, one for each place against the others. Then $h$ has the required orders and is fresh. In particular $k(h)$ is active. Enlarge each vertex $P$ to $P(h)$. The enlarged simplices and their old vertices together still have active intersection containing the tuple. Thus the original map and the enlargement are contiguous. The enlarged subcomplex cones to the witnessing patch enlarged by $h$, because all the new intersections contain both $h$ and the tuple. This proves the assertion, including existence if one starts with just the witnessing patch. It also explains why the full family, with no bound on its transcendence degrees, is used.

Horizontal augmentation therefore gives the reduced bar complex on the admissible tuples in $M(\Omega)$. Its homology is the ordinary reduced rational group homology of $M(\Omega)$. For the verification use homogeneous tuples as in [the rational cover argument](RATIONAL-COVER.md#1-the-cover-before-taking-homology). The ratio condition is preserved by deletion. A cone point $z\in M(\Omega)$ transcendental over all the tuples and their finitely many witnesses is available. For example take $z=1+b^N t$ as above. The new ratio after changing the initial vertex is transcendental over each old witnessing patch, so it only requires adjoining one independent element. This proves exactness before coinvariants. One may work with the unnormalized free resolution first, since the degeneracies are admissible and the normalization is natural. Reduction just deletes the constant summand in degree zero.

In the opposite order, the vertical homology in degree $j>0$ is $\bigwedge^j(M\otimes\mathbb Q)$. Squaring acts by $2^j$. The same action exists on the abutment through the admissible bar comparison. As in the proof for units, weights separate the rows and all positive horizontal homology vanishes. The row at $j=1$ gives the required augmented exactness.

The long exact sequence of (2) now gives an isomorphism on positive homology for adding one place. Iterate to prove (1).

## 3. Good generators for finite avoidance

In fact $S_T(L)$ is generated by the individual $x\wedge(1-x)$ for which $x,1-x$ are both units at every place in $T$. To see this add $v$ as in (2), and assume the assertion for the old places. In a finite expression separate the terms already good at $v$. Orient every remaining generator, up to sign, as $(1-u_i)\wedge u_i$ with $v(u_i-1)>0$. The six transforms of a cross ratio preserve goodness at all old places. The bad sum has zero contraction. Let $n_i=v(u_i-1)>0$. With rational coefficients $q_i$ on those terms this says
$$
                  \sum_i q_i n_i [u_i]=0 \quad\text{in } V(L).
$$
Take the positive generator $\lambda$ of the subgroup of $\mathbb Q$ generated by the finitely many $n_i$. Choose $\pi$ a product of integer powers of the $u_i-1$ with $v(\pi)=\lambda$. Then $u_i-1=\pi^{r_i}c_i$ with $r_i=n_i/\lambda$ positive integral and $c_i$ a unit at every place. The terms involving $\pi$ cancel in the bad sum. It remains to show that $\sum q_i[c_i]\wedge[u_i]$ is generated by good symbols.

Let $A$ be the intersection of the finitely many valuation rings in $L$, ignoring trivial restrictions. It is semilocal. The nonunits are the union of the contracted maximal ideals, so every maximal ideal is one of them by finite prime avoidance. Its residue fields are infinite. Use [the many-units presentation and Dennis–Stein identities](https://www.imo.universite-paris-saclay.fr/~matthew.morrow/Morrow,%20M.,%20K_2%20of%20localisations%20of%20local%20rings.pdf#page=7). In rational $K_2(A)$, modulo products with constants, the presentation is precisely the exterior square of the units modulo constants and good symbols. On the subgroup generated by the $u_i$,
$$
               \rho(u)=\langle (u-1)/\pi,\pi\rangle
$$
is a homomorphism by the first two Dennis–Stein relations. Here $\pi$ is a unit at the old places, and the displayed first entry is integral also at $v$. The product relation gives
$$
       0=\langle 1,u_i-1\rangle
          =r_i\rho(u_i)+\{u_i,c_i\}
$$
rationally, since the first symbol with unit first entry equals $\{-1,u_i\}$. After clearing denominators the product relation among the $u_i$ holds already in $A^\times$. Indeed a constant product of elements reducing to 1 at $v$ is 1. This proves the claim without requiring the value group to be discrete.

## 4. Simultaneous high orders with a bound of four

Suppose now that the valuations in $T$ are **discrete** with residue field $k$. Give them integer values and prescribe positive integer depths $b_w$. Define
$$
 G(L)=\{z\in L^\times\mid w(z-1)\ge b_w\ (w\in T)\},\qquad
 W(L)=\operatorname{image}(G(L)\otimes\mathbb Q\to V(L)).
$$
The normalization by 1 here is simultaneous, with the same representative at every place. If a restriction is trivial on $L$, the group $G(L)$ is trivial. We first require all restrictions to be nontrivial. The issue of trivial restrictions on the cover is addressed separately in §5.

**Proposition.** Suppose all the restrictions to $L$ are nontrivial. Every single wedge $[x]\wedge[y]$ in $\bigwedge^2 V(L)$ is, modulo $S(L)$, a signed sum of **at most four** wedges of elements in $G(L)$. The number of terms is independent of the number of valuations and all the depths.

Coalesce equivalent restrictions, taking the strongest depth after normalizing the value group. For these normalized orders $\nu_i$ let $b_i$ denote the resulting depths. There exists $s\in L$ and pairwise distinct constants $c_i\in k$ with $\nu_i(s-c_i)=1$ for every $i$. Use weak approximation at the finitely many inequivalent discrete valuations. Explicitly one may choose the separators $g_i$ of §1, and take weights
$$
          e_i=\frac{\prod_{j\ne i}g_j^N}{\sum_h\prod_{j\ne h}g_j^N}.
$$
At place $i$ the denominator has a unique term of order zero. Thus $e_i$ approaches 1 there and 0 at all the other places as $N$ increases. Combining the desired local values with these weights gives any finite precision. In particular use $c_i$ plus a chosen local uniformizer to precision two. This also proves that $s$ is transcendental over $k$ when there is at least one place.

Now take $x_0,y_0\in k(s)^\times$ approximating $x,y$ to arbitrarily high relative precision at every place. Indeed each $s-c_i$ is a uniformizer, and each required Laurent coefficient is in $k$. Clear the poles by one product of powers of the $s-c_i$ and use polynomial Chinese remaindering. Choose the precision so that
$$
 \nu_i(x/x_0-1),\ \nu_i(y/y_0-1)
                  \ \ge\ 2b_i+|\nu_i(x)|+|\nu_i(y)|
$$
for every $i$. The wedge of $x_0$ and $y_0$ vanishes modulo $S(L)$ since they are on the same rational line. This statement follows directly by factoring them over $k$. Two different factors $s-c,s-d$ become a Steinberg pair upon division by $d-c,c-d$, respectively. Equal factors give zero. Therefore, in additive symbols modulo constant wedges and Steinberg relations,
$$
           \{x,y\}=\{x/x_0,y\}-\{y/y_0,x_0\}.                     \tag{4}
$$
If the list of places is empty the original symbol already qualifies.

Here is the two-term formula for each summand. If $\nu_i(w)\ge 2b_i+|\nu_i(f)|$ for every $i$, choose $g$ with
$$
        \nu_i(g)=b_i+\max(0,-\nu_i(f)).
$$
This is again finite weak approximation. For $z=g$ or $fg$, the quantities $z$ and $w/z$ have order at least $b_i$ everywhere. Put
$$
        A_z=\frac{1-z}{1+w},\qquad B_z=\frac{1+w/z}{1+w}.
$$
Both are in $G(L)$. The identities $1-A_z=zB_z$ and $\{1-z,z\}=0$ give
$$
       \{1+w,z\}=\{A_z,B_z\},\qquad
       \{1+w,f\}=\{A_{fg},B_{fg}\}-\{A_g,B_g\}.                  \tag{5}
$$
For the first equality expand $0=\{A_z,1-A_z\}$ in the second slot and then expand the quotient in the first slot of $\{A_z,z\}$. The formula includes $w=0$. Combining (4) and (5) proves the proposition.

## 5. The simultaneous congruence version on the cover

For this choice of $T$, define $S_{\boldsymbol b}(L)=S(L)\cap\bigwedge^2 W(L)$. Then
$$
     H_p(S_{\boldsymbol b})\xrightarrow{\ \sim\ }H_p(S)
                                    \qquad(p>0).                  \tag{6}
$$
In fact the augmentation on $\bigwedge^2 W$ is exact. For nonempty $T$, $G(L)$ contains no nonidentity constants. Apply the homogeneous bar proof of §2 to $G$. No active restriction is needed. A tuple occurring in some patch occurs throughout the simplex of patches containing it, and one can always cone to $1+b^N t$ over finitely many witnesses. The induced action of squaring selects the second exterior power in degree two. For empty $T$ use the assertion on $V$ in [the cover lemma](RATIONAL-COVER.md#5-arbitrary-differential-forms-and-logarithmic-forms).

A valuation with residue field $k$ restricts trivially to a field $L\supset k$ only when $L=k$, since the residue map would embed $L$ into $k$ over $k$. At that field $V(L)=0$. Thus the proposition of §4 applies at every nonzero term of the cover. The same proof applies to $\Omega$ itself. We obtain the exact sequences
$$
 \begin{aligned}
  0&\to S_{\boldsymbol b}\to S\to Q\to0,\\
  0&\to\bigwedge^2 W\to\bigwedge^2 V\to Q\to0,\qquad
             Q(L)=\bigwedge^2 V(L)/\bigwedge^2 W(L).
 \end{aligned}
$$
The second line and the two augmented exactness assertions give $H_p(Q)=0$ for $p>0$, including degree one since $\bigwedge^2 W(\Omega)\to\bigwedge^2 V(\Omega)$ is injective. The first line proves (6).

In the elliptic case one can take $\Omega=k(X)(t_1,t_2,\ldots)$. At a chosen point of $X(k)$ the field $k(X)$ embeds into $k((z))$ by Laurent expansion. Choose the images of the extra variables successively algebraically independent over the preceding field. This is possible since $k$ is countable and $k((z))$ is uncountable. The $z$-adic valuation on $\Omega$ is discrete with residue $k$. This construction may be repeated at any finite list of distinct points, giving inequivalent valuations.


### Fixed support and rank for moving one class

There is a useful uniformity statement for (6). Fix a finite $p$-cycle $z$ with coefficients in $S$, $p>0$. In the Čech complex with coefficients in $\bigwedge^2 V$, choose **once** a finite chain $t$ with $\partial t=z$. This is possible by [the exactness on exterior squares](RATIONAL-COVER.md#5-arbitrary-differential-forms-and-logarithmic-forms). Write all the $t_J$ as a total of $N$ rational multiples of single wedges.

For every set of places with residue $k$ and every list of depths as in §4, replace the wedges of $t$ by (4)–(5) on their own intersections. Call the resulting chain $t'$. Then
$$
          t-t'\in C_{p+1}(S),\qquad z'=\partial t'\in C_p(S_{\boldsymbol b}),
           \qquad z-z'=\partial(t-t').
$$
The new representative uses only the faces of the original fixed support of $t$. It has at most $4(p+2)N$ simple wedges. The difference is filled with at most $5N$ simple wedges in coefficients belonging to $S$. This counts terms in exterior squares, with a membership condition on each total coefficient. No bound on a Steinberg decomposition of that coefficient is claimed. In degree one this gives **$12N$ entries counted with wedge multiplicity** on one fixed family of rational fields, independent even of the number of places. Polynomial degrees and the orders of the auxiliary functions can grow.

One may also read this as an exact boundedness test on a countable field with a fixed discrete place of residue $k$. Choose a finite patch family and a fixed bound $N$ as above. If the representatives could always be chosen with their coefficients in the exterior square of a single finite-dimensional subspace of $V(\Omega)$, independent of the depth at this one place, the original class would vanish. Indeed the intersection over the depths of $W(\Omega)$ is zero. Clear a fixed denominator for an element of $V(\Omega)$ and normalize the representative to residue 1. In characteristic zero taking any positive power preserves the positive order of its difference from 1. Thus a nonzero class of units cannot belong to every $W(\Omega)$. Descending subspaces inside a fixed finite-dimensional space stabilize, and exterior squares preserve intersections. This argument uses characteristic zero. In positive characteristic a $p$-power can increase the order, so the rationalized congruence filtration need not separate. A uniform **number** of simple wedges does not impose a common finite-dimensional space.

### Higher symbols

Modulo products involving constants, the same argument gives at most $2^q$ symbols of depth $\boldsymbol b$ for one Milnor symbol of length $q\ge2$. For the first two slots use §4 to a larger depth, leaving the other slots unchanged. Next pair the first slot with the third, then with the fourth and so on. If $a$ is the desired next depth at a place and $f$ the entry being paired in, the current slot needs depth $2a+|\nu(f)|$ by (5). Choose the requisite depths backwards through this finite list. Each new pair splits into two and both returned slots attain the prescribed next depth. Alternation accounts for all permutations. This gives $4\cdot 2^{q-2}$ terms. It concerns a Milnor symbol row. The additional Quillen rows in higher weights are still present.

## 6. Verification and sources

[DepthPair](../lean/BeilinsonSoule/DepthPair.lean) proves (5) for any additive pairing satisfying the indicated symbol laws. [DepthLine](../lean/BeilinsonSoule/DepthLine.lean) proves the common rational line calculation from arbitrary products and quotients of split factors. [DepthOrders](../lean/BeilinsonSoule/DepthOrders.lean) deduces the four-symbol result for given approximation and order-choice maps. [DepthTransfer](../lean/BeilinsonSoule/DepthTransfer.lean) packs the terms on one fixed finite list and proves the difference is a boundary from the stated local lifting conditions. The construction of the approximation maps on the field and the Čech homology calculations are on paper.

[The jet replay](depth_jets.py) uses the weighted Taylor lift, joint flags and shared linear reduction of [the absolute shtuka build](COORDINATE-FLAGS.md#3-source-and-replay). It takes the elliptic function field $Y^2=X^3-X+1$ and
$$
        x=Y-1,\qquad y=(Y-X-1)/(X+1),\qquad s=X.
$$
It reconstructs one approximating polynomial for $Y$ on the selected branches, substitutes it in both functions and checks the exact split formulas and valuations. The entries in the order column are the absolute orders for $Y$ and its approximation, before taking the relative errors of $x$ and $y$.

| Points in order | Depths | Orders attained | Hermite determinant |
|---|---|---|---:|
| $(-1,1),(0,1),(3,5)$ | $1,1,1$ | $5,5,2$ | 61917364224 |
| $(0,1),(3,-5)$ | $2,1$ | $7,2$ | 4782969 |
| $(1,1),(3,5)$ | $2,3$ | $6,6$ | 68719476736 |

All seven native proofs replayed. Four altered joint tables and three incomplete shared solves were rejected. The calculation also checks the nonzero error on each opposite branch. Reproduce in a fresh directory using the pinned Python dependencies and the binary from ac628d3f.

```sh
python3 -X utf8 -IB roadmap/depth_jets.py --engine ../RE2-shtuka \
   --solver "$SOLVER" --out ../as-depth
cd lean
lake build
python3 -X utf8 -IB verify_incidence.py ../../check
```

The valuation calculations build on the [place-order approximation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/Curves/PlaceOrder/WeakApproximationFinset.lean) and [valuation ring Chinese remainder arguments](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Valuations/ReductionData/ChineseRemainder.lean) in gln. Here the simultaneous order construction is given explicitly. Compare also [the Milnor field arguments](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Reconstruction-of-Function-Fields-from-Mod-ell-Milnor-K-Theory-October-5-2026) and [the common-horizon requirement](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4/NativeTensor/S5.lean).
