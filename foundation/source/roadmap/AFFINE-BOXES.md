# Finite differences of an affine four-list functional

29 December 2026 · Research proof for review · [Affine cycles](AFFINE-WINDOWS.md) · [Homogeneous lemma](HOMOGENEOUS-DIFFERENCES.md) · [Replay](affine_boxes.py)

Let $k=\overline{\mathbb Q}$ and $E/k$ be elliptic. Use simple lists with distinguished point $0$, before imposing the diagonal relation. Let $f$ be any rational-valued linear functional vanishing on interpolating five-list boundaries. No regularity is assumed in the labels or the positions. Write $f_{xij}(A,B,C)$ for its value on the ordered list $0,x,i,j$ with zero distinguished, using **reciprocal scalar labels** $\infty,A,B,C$. Thus $A,B,C$ must be nonzero and pairwise distinct. Their simultaneous scaling has no effect.

**Theorem.** For general fixed positions $x,i,j$, take two scalar choices for each of $A,B,C$. For a general such box the alternating sum over its eight corners, translated by adding $z$ to each of the three scalars, has the form
$$
       C_0+\sum_{s\in\{A,A',B,B',C,C'\}}\chi_s(z+s)               \tag{1}
$$
for every $z$ with all six endpoints nonzero. Each $\chi_s:k^\times\to\mathbb Q$ is a homomorphism, determined uniquely by the box. Here and below “general” means on a nonempty Zariski open. The conclusion also holds for any fixed $x\ne0$ and general $i,j$, including the choice of order two in [the affine reduction](AFFINE-WINDOWS.md#1-one-common-point-of-order-two).

The input to this theorem is just the boundary equation for degree-two interpolation, including its signs. It does not require the functional to be odd. In (1), the constant may depend on the box. The formula controls three simultaneous differences. Identifying the global compatibility of the one- and two-variable terms that disappear under those differences remains necessary.

## 1. Four transfer equations

Write $G_p$ for a degree-two function on $E$ with poles $0,p$ and value zero at $x$. It is unique up to scaling, with second zero $p-x$. Consider it first away from the finitely many exceptional sums. Set
$$
                    R_{ij}(p)=G_p(i)/G_p(j).
$$
It is rational in $p$, for instance by using the slope of the chord from $-p$ in a Weierstrass plane cubic, subtracting its value at $x$. By [interpolation and the companion rule](FINITE-COMPANIONS.md#2-pencils-and-companions-from-labels) it has degree two and deck involution $p\mapsto x+i+j-p$. Indeed this ratio specifies the projective class on $0,x,i,j$, and for general $p$ there are exactly two realizing sums. Alternatively its zeros, poles and points over one are given below.
$$
\begin{array}{c|ccc}
 &0&\infty&1\\\hline
 p & i+x,\ j & j+x,\ i & x,\ i+j
\end{array}
$$
At $p=x$ read the rational continuation, or use the involution exchanging it with $i+j$. The same table holds with general positions substituted for $i,j$.

Fix general $p,q$. For the labels $1,h,g$ at $x,i,j$ let
$$
          r=R_{ij}(p)=\frac{h-1}{g-1},\qquad
          t=R_{ij}(q)=\frac{s h-1}{s g-1}.                       \tag{2}
$$
Here $h/g$ is an independent general parameter. The two conditions uniquely assign the two label pairs $(h,g)$ and $(s h,s g)$. Use the functions $1+\lambda G_p$ and $1+\mu G_q$ taking those values. At
$$
                           k_0=p+q-i-j
$$
their values are also in ratio $s$, second to first. This is precisely the companion rule on $0,i,j,k_0$ since they already agree up to that ratio at the first three points. Denote the first value at $k_0$ by $b$.

The two interpolating lists on $0,x,i,j,k_0$ give the same face when $x$ is deleted. By subtracting their boundaries the three differences at $x$ sum to zero with cyclic signs. In detail let
$$
    \delta_{ij}(h,g)= f_{xij}(1,h,g)-f_{xij}(1,s h,s g).
$$
Then $\delta_{ij}(h,g)+\delta_{j k_0}(g,b)+\delta_{k_0 i}(b,h)=0$.

Put $i'=2x-i,\ j'=2x-j$. The same equation holds on each of
$$
       (i',j,k_0),\qquad(i,j',k_0),\qquad(i',j',k_0)
$$
with common label choices at all occurrences. Indeed switching to the companion on $0,x,j,k_0$ in both functions changes their sums to $x+j+k_0-p$ and $x+j+k_0-q$. The required new position in the first slot is their sum minus $j+k_0$, namely $i'$. This retains the prescribed values at $x,j,k_0$. The construction for $j'$ is identical. The sums after both switches are $p+2x-i-j$ and $q+2x-i-j$ in either order. The three values at $0,x,k_0$ determine the two functions uniquely for these sums. Thus the labels $H,G$ obtained at $i',j'$ separately are also the labels on the fourth triangle.

All the constructions here take place on a nonempty open. For clarity, $p,q$ can first avoid the equalities of sums causing equal values. In each of the four triangles the positions other than $k_0$ are fixed and distinct, the first sum is a translate of $p$ or $q$, and the second a translate of the other. The sum of either with a constant coefficient cannot identically equal $k_0$ plus a fixed position. Thus the required point and fibre inequalities hold generally. Avoiding zero reciprocal values further excludes finitely many free scalar choices. The two maps in (2) are independent dominant maps in $p,q$. Consequently these identities hold for general $(r,t,h/g)$, since the finite map in the first two variables sends the exceptional locus into a proper closed subset after taking closure on the product of projective lines.

Alternate the four equations. All terms at $k_0$ cancel. The result is
$$
       \delta_{ij}(h,g)-\delta_{i'j}(H,g)
           -\delta_{ij'}(h,G)+\delta_{i'j'}(H,G)=0 .              \tag{3}
$$

## 2. A scalar form

Put $d=R_{ij}(2x)$ and $a=1-d$. For the order-two case $2x=0$ use the same ratio on the series with double pole at the origin. For general $i,j$ we have $d\notin\{0,1,\infty\}$. Define $T_0(t)=(t-d)/(t-1)$. Then
$$
                     H-1=(g-1)T_0(t),\qquad
                     G-1=(h-1)T_0(t)/d.                        \tag{4}
$$
Indeed $(H-1)/(g-1)=R_{i'j}(x+q-i)$. This degree-two function of $q$ is invariant under the involution of $R_{ij}$ by direct substitution. As a function of $t$ it has degree one. Its value at infinity is one by $q=i$, its pole is at one by $q=i+j$, and its zero is at $d$ by $q=2x$. This proves the first formula. Interchanging $i,j$ replaces $t,d$ by their reciprocals and gives the second.

Use
$$
    m=\frac1{r-1},\quad n=\frac1{t-1},\quad w=\frac g{h-g},
    \qquad h=\frac{w+1}{w-m},\quad g=\frac{w}{w-m}.
$$
For each of the four distinct position choices write its function in these coordinates as $F^{uv}_m(w)$. The following table specifies the row indices and common scalar argument of each difference in (3). The last column gives its sign.
$$
\begin{array}{c|c|c|c|r}
    &\text{first}&\text{second}&\text{argument}&\\\hline
 ij&m&n&w&+\\
 i'j&T(n)&T(m)& w/(a mn)&-\\
 ij'&D T(n)&D T(m)&-1-d(w+1)/(a(m+1)(n+1))&-\\
 i'j'&D(m)&D(n)&
   [-d w-1-a(m+n+mn)]/[(am+1)(an+1)]&+
\end{array}                                                     \tag{5}
$$
Here $T(m)=1/(am)$ and $D(m)=-(m+1)/(am+1)$. These are commuting involutions. The table follows by substitution in (4) and its scaled counterpart. In particular every entry in the argument column is affine in $w$.

## 3. Isolating one summand

Homogenize using two vectors $X=(X_0,X_1)$, $Y=(Y_0,Y_1)$ and a scalar $Z$ by
$$
          m=X_1/X_0,\qquad n=Y_1/Y_0,\qquad w=Z/(X_0 Y_0).
$$
A translation $P_h(b)$ adds $b v_h$ to $X$ and $b L_h(Y)$ to $Z$. Define $Q_h(b)$ by interchanging $X,Y$. Also write $Z(b)$ for central translation of the last coordinate. The four choices are
$$
\begin{array}{c|c|c|c}
 h&v_h& L_h(X)&\text{row of (5)}\\\hline
 \infty&(0,1)&0&ij\\
 0&(1,0)&0&i'j\\
 -1&(1,-1)&-X_0&ij'\\
 *&(-a,1)&-a X_1&i'j'
\end{array}                                                     \tag{6}
$$
In each row of (5) the summand whose index uses $m$ is invariant under $Q_h$, and the one using $n$ under $P_h$. For instance the last argument of (5) after homogenization is
$$
       \frac{-d Z-X_0Y_0-a(X_1Y_0+X_0Y_1+X_1Y_1)}
            {(X_0+aX_1)(Y_0+aY_1)}.
$$
Both numerator and denominator are unchanged under $P_*,Q_*$. All $P$ translations commute with one another, as do all $Q$ translations. The commutator of $P_h$ and $Q_l$ is central and vanishes unless $h,l$ are partners in the pairs $\{\infty,*\},\{0,-1\}$. This follows immediately from the entries $L_h(v_l)-L_l(v_h)$.

Apply the four commuting differences for $P_h(b_h)$ to (3), taking $b_*=1$. The four terms indexed by $n$ vanish. For the other four terms, expand into translates. A translate of the summand in row $l$ by the subset $I$ of the $P$ translations is invariant under adding $v_l u$ to $Y$ and adding
$$
              u\left(L_l(X)+\sum_{h\in I}
                     b_h\big(L_l(v_h)-L_h(v_l)\big)\right)        \tag{7}
$$
to $Z$. Indeed perform this change before evaluating the translate. The extra change in $Z$ seen by the original summand is exactly $u L_l(X+\sum_{h\in I} b_h v_h)$.

For each of $l=0,-1,*$ use both possible values of (7) for a pair of differences with independent increments. All six differences commute and kill the three rows in question, since the two options cover all subsets $I$. For $l=\infty$ use only the difference for subsets **containing** the partner $*$. This kills precisely those terms needed to leave, up to overall sign, the three $P$ differences of the $ij$ summand indexed by $m$. That expression is independent of $Y_1$, so the last difference acts on it by an arbitrary pure $Z$ increment, using $a\ne0$. All these identities hold jointly on opens, since each transformation with the increments fixed is invertible.

To see the remaining expression in ordinary variables put
$$
      A=Z/Y_0-X_1,\qquad B=Z/Y_0+X_0,\qquad C=Z/Y_0.
$$
The $ij$ summand indexed by $m$ becomes $f_{xij}(A,B,C)$ by homogeneity. The three $P$ differences change $A,B,C$ separately, by $-b_\infty,b_0,-b_{-1}$ respectively. Hold $X$ and these three increments general and fixed. As a function of $Y_0,Z$ their mixed difference is homogeneous of degree zero. The six remaining directions from (7), with the pure $Z$ direction, have annihilating linear forms
$$
     Y_0 A,\quad Y_0 A',\quad Y_0 B,\quad Y_0 B',
                 \quad Y_0 C,\quad Y_0 C',\quad Y_0.
$$
Indeed their slopes in the coordinates $(Y_0,Z)$ are $0,b_{-1}$, then $-X_0,-X_0-b_0$, then $X_1,X_1+b_\infty$, and finally the vertical direction. These directions are distinct for general parameters.

The [homogeneous lemma](HOMOGENEOUS-DIFFERENCES.md) now applies. Specializing to $Y_0=1$ gives (1) off finitely many translations, with uniqueness.

### No extra exceptional translations

In fact (1) holds at **every** translation for which the six endpoints are nonzero, for a general box shape. Here the shape consists of the five differences from one of the endpoints, with the position parameters fixed in the stated open. To check this enhancement, fix $Y_0=1,Z$ representing an arbitrary allowed translate. Vary $Y_1=n$. For every corner before the $P_*$ shift the first three labels are fixed, nonzero and distinct, and the pole sum $p$ can be chosen over its general ratio. Vary the second pole sum $q$ generally. The fourth label at $k_0$ is nonconstant because the first interpolant is fixed and $k_0=p+q-i-j$ varies. In the common, unscaled coordinates of the two triangles, the second value at $x$ is $C-n(B-C)$. The opposite labels at $i',j'$ are $A+(C-A)(1+an)$ and $A+(B-A)(1+an)/d$. All three are nonconstant in $n$. Thus the remaining nonzero conditions impose only finitely many exclusions. The fibre exclusions are the same as in §1 and hold for general shape and general $n$. One $Y_1$ works at all corners.

Allow $b_*$ to be general and nonzero instead of fixing it at one. At $b_*=0$ the additional copies give the same admissible data, so they too are admissible for general $b_*$. More explicitly, admissibility here can be taken on the open where every preimage under the finite ratio maps satisfies the distinctness and nonzero tests. This open contains the parameters just chosen. The last pure $Z$ increment in the isolation argument is now a nonzero multiple of the free increment. The six other directions do not change. At zero values of the last seven increments all the required evaluations are valid. They remain valid on a dense open of increments by the same reasoning.

The mixed difference of the seven directions vanishes there. Each direction is transverse to the line through the chosen point and the origin in the $(Y_0,Z)$ plane, since all seven annihilating forms are nonzero at that point. All other vertices of this last difference can therefore be put in the open where the logarithmic answer already holds. The proposed answer, homogenized by adding the term in $Y_0$ so that the characters sum to zero, satisfies that difference identically wherever defined. Subtraction gives equality at the original point too. No continuity of the functional is used.

## 4. Replay and limitations

Run from the root using the [CI pins](../.github/workflows/research.yml).

~~~sh
python -X utf8 -IB roadmap/affine_boxes.py
python -X utf8 -IB roadmap/affine_boxes.py --full --engine ../Riemann-Encabulator-2
~~~

The checks verify the coordinate changes and all the commutators over a rational function field. The geometric example runs over a finite field and separately tests the four companion triangles. Additional finite rank tests use $2x=0$ and odd inversion, which identify the first and fourth functions in (5) up to sign, and likewise the two middle functions. They use the displayed scalar equations wherever their arguments are admissible, even if a particular finite curve cannot supply the positions. They test this linear system only.

The full replay checks 220 elliptic examples. For $p=11$ the differences between the computed kernel and the proposed potential dimension are $9,12,8$ at $d=2,4,-1$. At $p=13,17$ the corresponding six gaps are zero.

In particular, pure separation into functions of the row $m$, the argument $w$ and the individual labels $h,g$ is not a justified inference from high ranks over finite fields. The [pointwise logarithmic periods](LOG-PERIODS.md) permit additional terms in characteristic zero. The [pair comparison](PAIR-TERMS.md) addresses compatibility on a general open. The first marked test remains open.
