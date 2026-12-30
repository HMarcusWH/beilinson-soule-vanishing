# Five rational directions and the exterior relation

29 December 2026 · Research proof for review · [Rational cover](RATIONAL-COVER.md) · [Variable bounds](VARIABLES.md)

We study a row of the [skew array](RATIONAL-COVER.md). Throughout, $k$ is algebraically closed of characteristic zero and $P/k$ is a field extension. Put $V(L)=(L^\times/k^\times)\otimes_{\mathbb Z}\mathbb Q$. Consider subfields $F_1,\dots,F_r\subset P$ of transcendence degree one over $k$, any two with compositum of transcendence degree two. We call these distinct directions. We allow a summand $T_i$ to be an **arbitrary** element of $\bigwedge^2 V(F_i)$. A relation is
$$
                      \sum_{i=1}^r T_i=0
                       \quad\text{in }\bigwedge^2 V(P).               \tag{1}
$$
Neither decomposability of $T_i$ nor a Steinberg presentation of it is assumed.

**Theorem.** For $r\le4$ every summand of (1) is zero. For $r=5$ the space of relations has dimension at most one. Every nonzero relation then has the following form. There are algebraically independent $x,y\in P$ and a single nonzero $c\in\mathbb Q$ such that, in order, the summands are $c$ times
$$
  \delta x,\quad -\delta y,\quad -\delta(x/y),\quad
  \delta((1-x)/(1-y)),\quad
  \delta\!\left(\frac{x(1-y)}{y(1-x)}\right),\qquad
           \delta f=[f]\wedge[1-f].                                \tag{2}
$$
Each of the five arguments in (2) belongs to its corresponding field $F_i$. This is the configuration of Bol's five-web. A proof recovering the arguments from (1) follows below. In particular the five-direction threshold is attained in $k(x,y)$.

## 1. Jets at a common regular point

First restrict to finite-dimensional subspaces of the source. We may choose finitely generated fields containing all the entries, adding one transcendental element in each direction as needed. Use smooth models on a dense open, and choose a common $k$-point where every function in chosen bases is regular and invertible and the maps to the indicated curves are regular with pairwise independent differentials. These are nonempty open conditions by separability and the pairwise transcendence degrees. We need invertibility only for the finitely many representatives in the bases. One can also choose two tangent vectors on the ambient model on which every pair of covectors stays independent. Choose the first vector off every kernel. On their span the initial forms of the local parameters of the curves can then be normalized to $X+\alpha_i Y$ with pairwise distinct $\alpha_i\in k$.

Apply the formal logarithm after dividing each unit by its value at the chosen point. This is additive on multiplicative classes. On the chosen finite spans it is injective even after extending scalars from $\mathbb Q$ to $k$. Indeed a relation of formal logarithms gives a relation of logarithmic differentials, first in the completed regular local ring and then in the function field by injectivity of completion on regular forms. Taking residues on a normal projective model gives the relation on divisor vectors. The divisor map on rational classes modulo constants is injective and its rank on a finite subspace is preserved over $k$.

For a relation in the direct sum of the $V(F_i)$, expand in the respective local parameters $t_i$. If all earlier coefficients vanish, then the initial coefficients of order $a\ge1$ obey the moment equations
$$
                \sum_i c_i\alpha_i^j=0\qquad(0\le j\le a).
$$
Indeed pull back to the ambient formal ring and restrict the degree-$a$ part to the chosen tangent plane. The powers $(X+\alpha_i Y)^a$ give these equations, since the binomial coefficients are nonzero. The Vandermonde rank is $\min(a+1,r)$. Thus the kernel dimension of the map $\bigoplus_i V(F_i)\to V(P)$ is at most
$$
             \sum_{a\ge1}(r-a-1)_+=\binom{r-1}{2},                \tag{3}
$$
where $u_+=\max(u,0)$ and we take $r\ge1$. The argument applies to every finite-dimensional subspace. This is the usual rank calculation for abelian relations of a planar web, in the special case of logarithms of functions.

For (1), use the exterior square of the formal logarithm map. Keep **two** independent copies of the local variables, so a wedge of series is sent to their alternating tensor. This operation is injective on the finite spans. For example, sufficiently many Taylor coefficients already give an injective map on a fixed finite-dimensional space. Order the coefficients $t_i^a\otimes t_i^b$ with $1\le a<b$ by total degree. When every lower total degree is zero, the coefficient of bidegree $(a,b)$ in the ambient relation is
$$
           \sum_i c_{i,a,b}(X+\alpha_iY)^a(X'+\alpha_i Y')^b=0 .
$$
Every moment from zero to $a+b$ occurs by splitting its exponent between the two powers. The dimension of the space in (1) is thus at most
$$
                \sum_{1\le a<b} (r-a-b-1)_+.                      \tag{4}
$$
Indeed at each bidegree one may record only the coefficients outside any first $\min(a+b+1,r)$ directions. Successive Vandermonde elimination recovers every coefficient of a relation from these recorded values. Vanishing of all the values forces the relation to be zero by injectivity of the formal expansions. This proves the dimension claims for four and five directions.

The same proof with both factors of every wedge normalized to $1$ modulo $t_i^s$ at the indicated point starts at $s\le a<b$. A nonzero relation of this kind therefore needs
$$
                              r\ge 2s+3.                         \tag{5}
$$
Here the point is fixed and is required to have the indicated differential independence. The bound is for wedges in the exterior square of the indicated deep subspace in **each direction**. A condition merely on a sum of wedges from different directions would not suffice.

## 2. The support spaces

Suppose now that (1) is nonzero with $r=5$. All summands are nonzero. Set $U_i\subset V(F_i)$ equal to the support of $T_i$, the image of contraction by all linear functionals. Each $U_i$ is finite-dimensional of even dimension at least two, and $T_i$ gives a nondegenerate alternating form on $U_i^*$. Distinct $U_i$ have zero intersection, since a common nonconstant multiplicative class would give algebraic dependence. Write $V=\sum_i U_i$, $n=\dim V$, $N=\sum_i\dim U_i$.

The injection $V^*\to\bigoplus_i U_i^*$ has isotropic image for $\bigoplus_i T_i$ by (1). Thus $n\le N/2$. By (3), $N-n\le6$. Hence $N=10$ or $12$. When $N=12$ one space has dimension four and the others have dimension two, and $n=6$. When $N=10$ all have dimension two and $n=4$ or $5$.

Two cases can be ruled out together. In both $N=12$ and $(N,n)=(10,4)$ there is an $i$ with $V=U_i\oplus U_j$ for every $j\ne i$. Choose a derivation on a finitely generated field of definition that kills $F_i$ and is nonzero on each other direction, shrinking all fields to finite ones as in §1. Such a derivation exists by pairwise independence and avoidance of finitely many proper linear subspaces. Applying it logarithmically to $V$ gives a nonzero functional with coefficients in the ambient field, vanishing on $U_i$. On a basis of any $U_j$, $j\ne i$, the ratio of its two values equals the ratio of the two logarithmic differentials on the corresponding curve. This is a nonconstant element of $F_j$. A constant ratio would make the two divisor vectors proportional over $k$ and hence over $\mathbb Q$, contradicting independence. But each $U_j$ maps isomorphically to the same two-dimensional quotient $V/U_i$. The ratios for two different $j$ would be related by a projectivity over $\mathbb Q$, contradicting algebraic independence.

Consequently $n=5$ and all $U_i$ are planes. Any three span $V$. Otherwise their sum is a four-space $H$ and the remaining two planes must have opposite exterior images modulo $\bigwedge^2H$. If both images are zero then $V=H$. If nonzero, contracting with a functional with kernel $H$ gives a common nonzero vector in the remaining two planes, also impossible.

## 3. The five planes

There cannot be a plane $D\subset V$ meeting all five $U_i$ nontrivially. If there were, take a nonzero $a_i\in D\cap U_i$ and complete it by $b_i$ so that $T_i=a_i\wedge b_i$. The $a_i$ give distinct lines in $D$. Take $X,Y$ as a basis of $D$ from two of these lines. Represent $X,Y$ by rational multiples of multiplicative classes of algebraically independent functions. Use additive notation and write $a_i=\alpha_i X+\beta_i Y$. Put $\ell u=d\log u$ on multiplicative classes. For each $i$ there is a nonconstant $r_i\in F_i$ with $\ell b_i=r_i\ell a_i$, by the divisor argument of §2.

Contract (1) with a rational functional nonzero on every $a_i$. The result gives $\sum_i c_i b_i\in D$ with all $c_i\ne0$. Taking the coefficient of $\ell X$ after applying $\ell$ gives
$$
                          \sum_i c_i\alpha_i r_i\in\mathbb Q .
$$
Choose $j$ with $\alpha_j\ne0$. On a common finite extension of the two-variable field representing $X,Y$, take the commuting derivations $\partial_X,\partial_Y$ dual to $\ell X,\ell Y$. They commute since on the base they are scalar multiples of Euler derivations on separate variables, and commute also on separable algebraic extensions. The common field exists because every direction is algebraic over a representative of its $a_i$. On the curve field of the $i$th direction, these two derivations act by $\alpha_i E_i,\beta_i E_i$, where $du=(E_i u)\ell a_i$. Apply
$$
                        \prod_{i\ne j}(\beta_i\partial_X-\alpha_i\partial_Y)
$$
to the displayed relation. All terms except $j$ vanish and the remaining nonzero scalar factor gives $E_j^4 r_j=0$. On a function field of one variable in characteristic zero the kernel of $E_j$ is $k$. Moreover $E_j u=c\in k$ implies $c=0$ by taking a residue in $du=c\,\ell a_j$ at a nonzero order of $a_j$. Iteration would give $r_j\in k$, a contradiction.

Now take $H=U_1\oplus U_2$. For $j=3,4,5$ put $L_j=H\cap U_j$, a line by §2. Contract (1) with a functional with kernel $H$. This gives a relation with all three coefficients nonzero on the $L_j$, so they span a plane $D\subset H$. Both projections of $D$ onto $U_1,U_2$ are isomorphisms. Indeed if $D$ meets one of these two planes, projecting (1) into $\bigwedge^2(V/D)$ makes the exterior image of the other zero. Then $D$ meets all five, which we have excluded.

Choose bases $X,A$ of $U_1$ and $Y,B$ of $U_2$ so that the last three lines have generators
$$
           v_3=X-Y,\qquad v_4=A-B,\qquad v_5=v_3-v_4.
$$
This uses the two projections and independent rescalings of the first two line generators. Projecting (1) modulo $D$ shows that the coefficients at $X\wedge A$ and $Y\wedge B$ are opposite. After rescaling the whole relation write it as
$$
   X\wedge A-Y\wedge B-v_3\wedge D_3+v_4\wedge D_4+v_5\wedge D_5=0.  \tag{6}
$$
In particular $U_j=\langle v_j,D_j\rangle$ for $j=3,4,5$. Contracting with a functional annihilating $H$ shows that all $D_j$ have the same nonzero image in $V/H$. Equation (6) gives
$$
       v_3\wedge(D_3-D_5-A)=v_4\wedge(D_4-D_5-Y).
$$
Thus the two parenthesized vectors have the form $s v_3+t v_4$ and $-t v_3+u v_4$. By adding multiples of $v_j$ to the respective $D_j$ we may make both zero. Explicitly add $-t v_5$ to $D_5$, $-(s+t)v_3$ to $D_3$ and $(t-u)v_4$ to $D_4$. With $Z=D_5+Y+A$ this gives $D_4=Z-A$. Add one further $v_4$ to $D_4$ to obtain
$$
             D_3=Z-Y,\qquad D_4=Z-B,\qquad D_5=Z-Y-A.               \tag{7}
$$

## 4. Recovering the functions

Use $\ell X,\ell Y$ as independent differentials. At first work inside the ambient field. The first four directions give nonconstant ratios $a,b,s,t$ with
$$
 \begin{aligned}
       \ell A&=a\ell X, & \ell B&=b\ell Y,\\
       \ell Z-\ell Y&=s(\ell X-\ell Y),&
       \ell Z-\ell B&=t(\ell A-\ell B).
 \end{aligned}
$$
All ratios are nonconstant by independence of each pair of multiplicative classes. In particular
$$
        s=ta,\qquad 1-s=(1-t)b,\qquad
          \frac{s}{1-s}=-\frac{q}{p},\qquad
                 p=1-1/a,\quad q=1-1/b.                          \tag{8}
$$
Here $p$ is in the first field and $q$ in the second. Since $s$ is in the third, $d\log(s/(1-s))$ is a multiple of $\ell X-\ell Y$. Hence comparison of the two coefficients in $d\log q-d\log p$ gives
$$
                   d\log p=\lambda\ell X,\qquad d\log q=\lambda\ell Y
$$
with a common $\lambda\in F_1\cap F_2=k$. The use of coefficients in the respective curve fields follows by forming the ratios there before extending to $P$. The number $\lambda$ is nonzero and rational by taking an order of a representative of $X$ on the first curve.

Put $x=1/p,\ y=1/q$. These functions are independent. Then
$$
\begin{aligned}
 d\log x&=-\lambda\ell X, & d\log(1-x)&=-\lambda\ell A,\\
 d\log y&=-\lambda\ell Y, & d\log(1-y)&=-\lambda\ell B,\\
 d\log(x-y)&=-\lambda\ell Z.
\end{aligned}
$$
For the last equality use $s=x/(x-y)$ in (8). Logarithmic differentials inject on multiplicative classes modulo constants, so these are equalities of classes after cancelling the log maps. Substitution in (6)–(7) gives exactly (2), allowing the common rational factor. To check field membership for a recovered argument $f$, its classes $[f],[1-f]$ lie in the indicated plane. The ratio $d\log(1-f)/d\log f=f/(f-1)$ therefore belongs to that direction's field. It recovers $f$ there. Direct exterior expansion verifies (2) in the reverse direction.

## 5. The local consequence and its scope

Consider a finite family of pure patches in [the skew array test](RATIONAL-COVER.md). Suppose all pair intersections contributing to the array have transcendence degree one. At each vertex group the incident entries according to the relative algebraic closures of these fields in the ambient field. Two different groups are in independent directions. For each group we can take the field generated by its incident subfields. This has transcendence degree one. The sums in the groups satisfy (1). When there are at most four groups all the sums vanish. When there are five and one is nonzero all five sums are the terms of (2) in the indicated fields. The bound (5) applies at a regular point with the indicated independence and a common order constraint on each group.

If every grouped sum is zero at every vertex, the array is a sum of cycles, one per relative algebraic closure. If the subfields for any one such part lie in a common pure patch, the cycle in this part is a boundary by coning to that patch. Indeed a subfield of a rational function field in finitely many variables of transcendence degree one over $k$ is rational by Lüroth's theorem and restriction to a line. Its whole exterior square belongs to $S$ by [the common rational line calculation](PLACE-MOVING.md#4-simultaneous-high-orders-with-a-bound-of-four). Copy the edge entry to the triangle with the new vertex. The new edge terms vanish by the row equations. If the chosen vertex is already present use the usual cone with repeated indices zero.

These assertions do not provide a filling of arbitrary arrays. In particular the [movement at fixed support](VARIABLES.md#4-proof-of-the-two-depth-bounds) may introduce intersections of transcendence degree at least two. Nor can the passage to one relative algebraic closure be assumed to provide a rational field containing it.

## 6. Reproduction and sources

[WebJets](../lean/BeilinsonSoule/WebJets.lean) proves the Vandermonde statement and the leading-table test for arbitrary finite direction sets. Under the moment equations at the first nonzero total degree it gives the vanishing threshold and the single scalar at equality. [WebPlanes](../lean/BeilinsonSoule/WebPlanes.lean) checks the linear correction to (7) from the contracted relation and two dual coordinates. [WebRecovery](../lean/BeilinsonSoule/WebRecovery.lean) recovers the three remaining slopes from the first two, with the denominator and subfield conditions explicit. The curve logarithms, the dimension and pencil arguments and their passage to the hypotheses of these formal lemmas are paper proofs.

[The jet replay](web_jets.py) uses the new [Encabulator](COORDINATE-FLAGS.md) on the actual exterior jets of (2) at $x=2+U$, $y=3+U+V$. The slopes, in order, are $0,1,-2,-1,-1/2$. As a control, add $U^2$ to the last argument. The initial slopes are identical. In the table $n$ is total order, and columns are the pairs of powers $a<b$ of the local parameter $f-f(0)$ with $a+b\le n$, separately for each direction. Rows are ordered exterior pairs of distinct nonconstant ambient monomials with total degree at most $n$. The omitted zero rows of larger degree do not enter the test.

| $n$ | Rows | Columns | Original rank | Perturbed rank |
|---:|---:|---:|---:|---:|
| 3 | 7 | 5 | 4 | 4 |
| 4 | 18 | 10 | 9 | 10 |
| 5 | 40 | 20 | 19 | 20 |
| 6 | 73 | 30 | 29 | 30 |

The test checks the actual coefficients of the alternating product of the two log series. In the unperturbed calculation they give a relation at every listed order. At order four the first coefficient column ceases to be in the span of the others in the perturbed calculation. Thus the leading rank alone cannot certify existence.

There are twelve moment comparisons for depths $1$ to $4$, 24 joint flag comparisons at equal or unequal slopes, one five-plane check and eight exterior jet calculations. The solver and the independent checker agreed on all 45 requests, and all 45 altered receipts failed replay. Each of the five individual orientation flips was also rejected by direct multiplication. Run with the pinned Python dependencies, the exact LF checkout at ac628d3f and a fresh output directory.

~~~sh
python3 -X utf8 -IB roadmap/web_jets.py --engine ../RE2-shtuka \
  --solver "$SOLVER" --out ../as-web
cd lean
lake build
python3 -X utf8 -IB verify_incidence.py ../../check
~~~

For the classical background see [Pereira and Pirio, exceptional webs](https://arxiv.org/abs/0806.3290), [Pirio on functional equations](https://arxiv.org/abs/math/0212146) and [the comparison with webs of conics](https://arxiv.org/abs/2401.06711). The distinction here is that the entries of (1) are rational exterior tensors. For the algebraic approach compare [gln on algebraic dependence](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Curves/DerivationLifts/AlgebraicDependence.lean), [the Milnor field reconstruction papers](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Reconstruction-of-Function-Fields-from-Mod-ell-Milnor-K-Theory-October-5-2026), and [the use of explicit correction witnesses](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer). For the graph consequence see [five-regular representatives](FIVE-REGULAR.md).
