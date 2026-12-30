# Six unit labels for a five-point class

29 December 2026 · Research proof for review · [Circle presentation](CIRCLE.md) · [Six-term geometry](SIX.md) · [One quadratic extension](SWAP.md) · [Comparison](../campaign6/Comparison.md)

The group $U$ is the complex unit circle with its ordinary multiplication, regarded as an abstract group. All functions below have values in $\mathbb Q$. In particular no boundedness, measurability or continuity is allowed as a hypothesis.

## 1. Statement

A list $x=(x_0,\ldots,x_5)$ in $U$ is **balanced** if
$$
          \prod x_i=1,\qquad \sum x_i=\sum x_i^{-1}.
$$
Call it degenerate if $x_i x_j=1$ for some $i<j$. Equal entries in any positions are allowed. Write $X$ for an unordered pair of entries in $U$, $r_X$ for its product, and $s_X$ for its sum in $\mathbb C$. A pencil at $z\in\mathbb C$, $|z|\ne1$, consists of all pairs
$$
   X=\{p,\iota_z(p)\},\qquad \iota_z(p)=\frac{z-p}{1-\bar z p}.
$$
Equivalently $s_X=z+\bar z r_X$. This is an involution of $U$, so distinct pairs in one pencil have disjoint support, with fixed points counted twice. They have distinct products since sum and product determine the pair.

For three pairs on a pencil set
$$
   L(X,Y,Z)=\kappa(r_Y X,\ r_Z Y,\ r_X Z),
           \qquad \kappa^2=(r_X r_Y r_Z)^{-1}.                 \tag{1}
$$
Consider symmetric functions $F$ of balanced lists, unchanged under simultaneous negation, odd under simultaneous inversion, and zero on degeneracies. Impose just the following condition. On each pencil let $\tau(X,Y,Z)=F(L(X,Y,Z))$. For every four pairs require
$$
   \tau(Y,Z,W)-\tau(X,Z,W)+\tau(X,Y,W)-\tau(X,Y,Z)=0.         \tag{2}
$$

**Theorem 1.** The dual of $D(\mathbb C)^-$ of [SIX](SIX.md) is the space of these functions modulo the functions
$$
           M_h(x)=\sum_{0\le i<j<6}h(x_i x_j),
           \qquad h(t^{-1})=-h(t).                           \tag{3}
$$
Under [the configuration comparison](../campaign6/Comparison.md) and [the one-extension reduction](SWAP.md), surjectivity of (3) onto the solutions of (2) is equivalent to $K_4^{(2)}(F)_{\mathbb Q}=0$ for every field $F$ of characteristic zero. It is still an open surjectivity assertion. Sections 5 and 6 give a smaller problem in which one diameter is enough.

To see that (1) is balanced, put $R=r_Xr_Yr_Z$. The product is $\kappa^6 R^3=1$ and the sum is
$$
 \kappa\big(z(r_X+r_Y+r_Z)+\bar z(r_Xr_Y+r_Yr_Z+r_Zr_X)\big).
$$
It is real by $\bar\kappa=\kappa R$. Reversing the order in (1) inverts all entries up to permutation, so $\tau$ is alternating. Indeed $X^{-1}=X/r_X$ as multisets. The three within-pair products in (1) are $r_Y/r_Z,r_Z/r_X,r_X/r_Y$. The four products across the first two pairs are $q/p$ for $p\in X,q\in Y$, with multiplicity. These facts prove nondegeneracy when the pairs are distinct. They give
$$
  M_h(L(X,Y,Z))=\Phi_h(X,Y)+\Phi_h(Y,Z)+\Phi_h(Z,X),\qquad
  \Phi_h(X,Y)=h(r_X/r_Y)+\sum_{p\in X,q\in Y}h(q/p).         \tag{4}
$$
This immediately verifies (2) since $\Phi_h$ is skew. A degenerate balanced list is stable under inversion. After omitting an inverse pair the remaining four entries have product 1 and real sum. Their first and third elementary symmetric functions agree, hence their polynomial is reciprocal. This proves the zero condition for (3).

## 2. Chart and moment

By [CIRCLE §1](CIRCLE.md#1-two-exact-statements) the dual in question has representatives $T$ on ordered five-tuples in $\mathbb P^1(\mathbb C)$. They are alternating, projectively invariant, odd under conjugation, zero on repetitions or four concyclic points, and have zero alternating sum on deleting one of six points. A line includes infinity here. The functions we divide out are the alternating deletion of a cochain $C$ on ordered quadruples with
$$
 C(\infty,0,1,u)=W(\chi u,\chi(1-u)),\quad
 W(x,y)=h(x)-h(y)+h(y/x),\quad \chi(u)=u/\bar u.
$$
This uses only the primitive argument of [SIX §5](SIX.md#5-recover-the-odd-function-from-a-primitive). The map $\chi$ identifies $\mathbb C^\times/\mathbb R^\times$ with $U$.

Normalize five points as $(\infty,0,1,u,v)$. Write
$$
 (A,B,C,D,E)=(\chi u,\chi v,\chi(1-u),\chi(1-v),\chi(u-v)).
$$
The letter $C$ now denotes a direction. Lift these directions to labels $x=(a,b,c,d,e,f)$ by
$$
 (A,B,C,D,E)=(ab,1/(ce),1/(cd),af,a/c).
$$
With product 1 imposed the inverse formulas are
$$
 a^2=ADE/(BC),\qquad (b,c,d,e,f)=(A/a,a/E,E/(Ca),E/(Ba),D/a).
$$
Thus the lift is unique up to common sign. The five-point moment is
$$
 W(A,C)-W(B,D)+W(B/A,E/A)-W(BC/(AD),E/(AD))+W(C/D,E/D).
$$
Move each minus sign into the argument using inversion. The successive products in (3), numbered from zero, are
$$
 01,23,45;\quad24,05,13;\quad35,12,04;\quad02,34,15;\quad14,25,03 .
$$
Each block records the three directions for one of the five quadruples. If one direction is 1, all three in that block are 1, precisely when that quadruple lies on a circle. Hence there is an inverse pair exactly on the excluded locus.

For a nondegenerate sextuple of product 1, put
$$
 u=A(1-C)/(A-C),\quad \bar u=(1-C)/(A-C),\qquad
 v=B(1-D)/(B-D),\quad \bar v=(1-D)/(B-D).
$$
All four denominators are nonzero by the table. The displayed conjugates are correct by inversion on $U$. These recover the four directions uniquely, and $u,v$ are nonreal and distinct by $A,B\ne1$, $A\ne B$. Direct expansion gives
$$
 \begin{aligned}
 &(A-C)(B-D)\big(u-v-E(\bar u-\bar v)\big)\\
 &\hspace{35mm}=aBC\left(\sum x_i^{-1}-\sum x_i\right).
 \end{aligned}
$$
Consequently the normalized configurations with no four on a circle are in bijection with ordered nondegenerate balanced lists modulo common sign.

## 3. Why the full symmetric group acts

For each adjacent transposition of the five projective points, conjugate afterwards. These four moves preserve $T$. In the order of the adjacent slots from left to right, the new directions and their label permutations are as follows. A listed permutation supplies the entries to be read from the previous list.

| Move | New directions | New labels |
|---|---|---|
| $A'$ | $(A,B,A/C,B/D,AB/E)$ | $baefcd$ |
| $B'$ | $(1/C,1/D,1/A,1/B,1/E)$ | $cdabfe$ |
| $C'$ | $(A,A/B,A/C,A/E,A/D)$ | $bafedc$ |
| $D'$ | $(1/B,1/A,1/D,1/C,1/E)$ | $ceafbd$ |
| $H$ | $(A,B,C,BC/E,BC/D)$ | $bacdef$ |

The first four rows follow by respectively applying $w\mapsto1/w$, $w\mapsto1-w$, $w\mapsto w/u$, and no coordinate change before conjugation.

For $H$, take the second intersection $v'$ of the line $0v$ with the circle through $1,u,v$, counting a tangency twice. The original nondegeneracy excludes $0,1,u,\infty$ as this second intersection. For $v'\ne v$, the six-term identity on $(\infty,0,1,u,v,v')$ gives $T(\infty,0,1,u,v')=T(\infty,0,1,u,v)$. Each other deletion contains one of the two indicated concyclic sets. With $D'=\chi(1-v')$ and $E'=\chi(u-v')$, the two real cross ratios give $D'/E'=D/E$ and $DE'=BC$. At tangency, the map
$$
      w\longmapsto (1-u)(v-w)/((v-1)(u-w))
$$
takes the circle to the real line. Its derivative at $v$ times $v$ is real, giving $DE=BC$ directly. Thus the last row holds also at tangency. The new list is nondegenerate since the direction change is just the label swap. This argument makes no regularity assumption on $T$.

Dropping primes when writing words, adjacent swaps of the **six** labels in order are
$$
      H,\qquad CBDHBDC,\qquad BHB,\qquad BDHBDHBDH,\qquad ABHBA .
$$
Each word can be checked in the last column. This proves full symmetry even with repeated labels. Conversely a symmetric function odd under inversion defines an alternating projective cochain by the chart and the first four rows. Extend by zero on the excluded configurations.

## 4. The only differential needed

For any nondegenerate balanced list group the entries as $(a,b),(c,d),(e,f)$ and put $A=ab$, $B=cd$ for this paragraph. Define
$$
   P=(a,b),\qquad Q=(1/d,1/c),\qquad R=(Ae,Af).
$$
Their products $A,1/B,A/B$ are distinct. The determinant
$$
 (r_R-r_Q)s_P+(r_P-r_R)s_Q+(r_Q-r_P)s_R
    =-\frac AB\left(\sum x_i^{-1}-\sum x_i\right)
$$
vanishes, so their sums are affine functions $z+w r$ of the products. Since $s/r=\bar s$ for every such pair, conjugation gives another expression $\bar w+\bar z r$. Thus $w=\bar z$. If $|z|=1$ all three pairs would contain $z$, impossible already for $P,Q$ by nondegeneracy. Now $L(P,R,Q)$ with $\kappa=B/A$ is $(a,b,e,f,c,d)$. Any grouping and any order of the three groups is available by reordering the six labels first.

It remains to identify the four terms in (2). Take four points of $\mathbb P^1(\mathbb R)$ and two distinct nonreal points $u,v$. For $t$ real set
$$
 E=\chi(u-v),\quad W_t=\{\chi(u-t)/E,1/\chi(v-t)\},\qquad W_\infty=\{1/E,1\}.
$$
Direct substitution gives $s_{W_t}=z+\bar z r_{W_t}$ with $z=(\bar v-u)/(v-u)$, including $t=\infty$. The difference of squared distances to $v,\bar v$ is nonzero since both imaginary parts are nonzero. Thus $|z|\ne1$. Conversely, given $z$ with $|z|\ne1$ choose $v=i$, $u=i-2i/(1-z)$. They are distinct and nonreal. The fractional linear map $t\mapsto\chi(u-t)/E$ identifies the real projective line with $U$, so every set of four distinct pencil pairs is obtained in this fashion.

For distinct $s,t$ finite and real, use the affine normalization $s,t\mapsto0,1$. It preserves $\chi$ on differences and gives the chart of §2. For $X=W_s,Y=W_t,Z=W_\infty$, take $\kappa=aBE/A$ in (1). Substitution gives $(b,e,f,d,c,a)$, hence
$$
        T(\infty,s,t,u,v)=F(L(W_s,W_t,W_\infty)).
$$
The equality holds on degeneracies as well. A repetition of two pairs gives a within-pair product 1, and if all three pairs are distinct (1) is nondegenerate. For a finite third real point $w$ apply the change of variable $1/(\xi-w)$. It multiplies every pair by the same element $\chi(v-w)$, including the pair for $w$ and the pair for infinity. Formula (1) is unchanged, as the scale $\kappa$ adjusts by the inverse cube. We conclude that
$$
        T(w,s,t,u,v)=\tau(W_s,W_t,W_w).
$$
The two deleted nonreal points give zero terms. With the cyclic ordering shown, the four other terms are exactly (2). With five or six real points, all terms vanish. The proof in [SIX §§3–4](SIX.md#3-two-disjoint-circles) uses only alternation, vanishing on four concyclic points and the four-term case to get the full six-term identity. Applying it here proves Theorem 1 in both directions.

## 5. Removing triples of diameters

A diameter is a pair $\{x,-x\}$. For $z=0$ every pair on the pencil is a diameter $D_r$ of product $r$, unique for each $r\in U$. A list made of three diameters of products $t,u,v$ is balanced if and only if $tuv=1$. Every such list occurs in (1), since its three products can be any cyclic ratios of $r_X,r_Y,r_Z$.

**Lemma.** After subtracting a moment (3), a solution of (2) vanishes on all lists made of three diameters. Among moments that already vanish there, it suffices to use odd $h$ satisfying
$$
                 h(x^2)=2(h(x)+h(-x)).                      \tag{5}
$$

**Proof.** Write $b(t,u)=F(D_t,D_u,D_{1/(tu)})$ using concatenation. Then $b(1,u)=0$, $b$ is symmetric, and $b(t^{-1},u^{-1})=-b(t,u)$. On the central pencil,
$\tau(D_r,D_s,D_w)=b(r/s,s/w)$.
Taking four pairs with products $tuv,uv,v,1$, equation (2) yields
$$
 b(t,u)+b(tu,v)=b(t,uv)+b(u,v).
$$
Hence $b(t,u)=g(t)+g(u)-g(tu)$ for an odd function $g$. For instance give $\mathbb Q\times U$ the abelian law $(a,t)+(c,u)=(a+c+b(t,u),tu)$, extend the identity on the first factor to an additive homomorphism to $\mathbb Q$, evaluate on $(0,t)$ and take the odd part.

Define
$$
         (\mathcal D h)(t)=h(t)-2(h(x)+h(-x)),\qquad x^2=t .
$$
For an odd $h$ this is odd. Group the fifteen terms of (3) as the three within-pair terms and three blocks of four. For the two diameters of products $u,v$ the cross terms are $2(h(y)+h(-y))$ with $y^2=uv=1/t$. Thus $M_h$ on these lists equals $\mathcal D h(t)+\mathcal D h(u)+\mathcal D h(v)$.

The operator $\mathcal D$ is onto on odd functions. On finite formal sums of basis vectors $e_t$ its transpose is $e_t\mapsto e_t-2(e_x+e_{-x})$. A kernel vector would have coefficients $c_x=2c_{x^2}$ for every $x$. Take a nonzero coefficient of largest absolute value and evaluate at a square root of its index to obtain a contradiction. Extend linearly from the image to solve $\mathcal D h=g$ on the algebraic dual, and take the odd part. This gives the first assertion. If $M_h$ vanishes on these lists, then $g=\mathcal D h$ is a homomorphism $U\to\mathbb Q$. Hence $\mathcal D g=-g$ and $M_g=0$ on balanced lists since every entry occurs five times. Replacing $h$ by $h+g$ proves the second assertion. ∎

## 6. A matching equation

Let $K(X,Y)$ be a function of two unordered pairs from $U$. Require
$$
 K(X,Y)=K(Y,X)=K(tX,t^{-1}Y)=-K(X^{-1},Y^{-1})\qquad(t\in U).
                                                               \tag{6}
$$
Require zero when either pair is a diameter or when $x y=1$ for some $x\in X,y\in Y$. For each balanced list, form
$$
       K(X,Y)+K(Y,Z)+K(Z,X)                                  \tag{7}
$$
by partitioning its positions into three pairs. Require independence of the partition, and value zero on degenerate balanced lists.

**Theorem 2.** Formula (7) gives a bijection from these functions $K$ to solutions of (2) vanishing on triples of diameters.

**Proof.** Formula (7) has the prescribed symmetry, signs and zeros. In (1), the three cross terms of (7) become the cyclic sum of $K(X^{-1},Y)$. Indeed the first two factors in (1) have product $\kappa^2 r_Y r_Z=1/r_X$ and $X/r_X=X^{-1}$. This is a skew function on pairs by (6), so its cyclic sum satisfies (2).

To recover $K$ from $F$, for $X=(a,b),Y=(c,d)$ put $P=abcd$. If $a+b-\bar c-\bar d=0$, set $K=0$. Otherwise choose $w,s\in U$ by
$$
          w^2=\frac{\bar a+\bar b-c-d}{a+b-\bar c-\bar d},
                \qquad s^2=-1/P.
$$
Set
$$
          K(X,Y)=F(wa,wb,c/w,d/w,s,-s).                     \tag{8}
$$
The sum is real, the product 1, and both square-root choices disappear by permutation and the common sign. The square for $w$ is the unique one making the sum real. This verifies (6) by replacing $w$ with $w/t$ under opposite rescalings, $1/w$ under pair interchange, and $\bar w$ under inversion. An inverse cross pair persists. If either pair is a diameter, the remaining pair after adjustment has real sum. Such a unit pair is either a diameter or has product 1. This gives the required zero by the normalization and degeneracy conventions. In the zero-denominator case the two pairs are both diameters or $X=Y^{-1}$, since a nonzero sum of two unit numbers determines their unordered pair.

For a nondegenerate balanced list in any chosen partition use §4 to realize it by (1) with that partition. If the pencil is central, all terms vanish. Otherwise it contains the unique diameter $\{t,-t\}$ with $t^2=z/\bar z$. Cone (2) from that diameter. The three terms of the resulting cyclic sum replace one pair at a time by the diameter and recompute the normalization in (1). The two retained pairs acquire opposite scales since the product of their scale factors depends only on the product of the first retained pair before forming (1). More explicitly, on replacing $Z$, the two factors $\kappa r_Y,\kappa r_Z$ have product $1/r_X$ both before and after the replacement. Each new list therefore gives exactly (8). When a retained pair is already a diameter the value is zero by the preceding argument. This proves (7) on nondegenerate lists.

For completeness, on any degenerate balanced list the sum (7) vanishes already by the other requirements on $K$. Partition its positions into inverse pairs, possible by reciprocity and the even multiplicities of $1,-1$ (product 1 and even size). Superimpose this partition on the partition in (7). In a six-cycle each term has an inverse cross pair. For a four-cycle and a common edge, the term on the four-cycle vanishes and the two terms meeting the common edge cancel by (6). With three common edges every term vanishes by inversion. This proves (7) also on degeneracies. Finally applying (7) to the list in (8) recovers the original $K$ because the terms involving the diameter vanish. ∎

Here is the remaining interpolation problem in these coordinates. For $a,b,c,d\in U$ with real sum and $P=abcd$ put
$$
 \begin{aligned}
 H_h(a,b,c,d)={}&-h(P)+\sum_{i<j}h(a_i a_j)
            +\frac12\sum_{i=1}^4 h(-a_i^2/P),\qquad
                  (a_1,a_2,a_3,a_4)=(a,b,c,d).
 \end{aligned}                                               \tag{9}
$$
An odd $h$ satisfying (5) gives $M_h(a,b,c,d,s,-s)=H_h(a,b,c,d)$ for $s^2=-1/P$, by grouping the terms meeting $s,-s$. By both theorems and the lemma the target in Theorem 1 is equivalent to the following assertion.

> For every $K$ satisfying (6), the zero conditions and the equality of all fifteen expressions (7) on each balanced list, there is one odd $h$ satisfying (5) such that $K((a,b),(c,d))=H_h(a,b,c,d)$ whenever $a+b+c+d$ is real.

The only constraints on the arguments in (9) are a real sum and membership in $U$. Equivalently, writing $a_i=e^{i\theta_i}$, the sum of the four sines is zero. The same $h$ must work on every such quadruple. The lemma does not prove this last assertion.

## 7. Exact checks

Run from the root with the pinned Python dependencies and an alpha.11 checkout of the [Encabulator](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/33286cb36dc2f90e27dacb76e0f907ab80747d94).

~~~sh
python3 -X utf8 -IB roadmap/six_labels.py --engine ../RE2-alpha11 --full
python3 -X utf8 -IB roadmap/six_labels.py --engine ../RE2-alpha11 --full \
  --solver PATH_TO_SOLVER --lean PATH_TO_LEAN_4_37_1 --out ../alpha11-six
~~~

The [script](six_labels.py) checks the permutations and tests a version of §§1–4 over $\mathbb F_p[i]$ for $p\equiv3\bmod4$. The norm-one group need not be 2-divisible. Record a scale square $r$ and six labels $l_i$, standing for formal $\sqrt r\, l_i$. Product and sum equations become $r^3\prod l_i=1$ and $r\sum l_i=\sum l_i^{-1}$. All products are $r l_i l_j$. Changing the scale by a unit is immaterial. The test uses one pencil for each norm of $z$, since multiplying all pairs by a unit carries the pencil at $z$ to the one at the rotated centre, and cancels in (1). It uses a chosen base pair when the pencil has no diameter. It does not impose (5) over these fields.

| $p$ | Normalized charts checked | Signed classes | Based relations | All relations | Relation rank | Moment rank | Moment index |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 12 | 1 | 0 | 0 | 0 | 1 | 10 |
| 7 | 1,092 | 7 | 15 | 18 | 4 | 3 | 100 |
| 11 | 9,020 | 26 | 150 | 250 | 21 | 5 | 366 |
| 19 | 99,180 | 156 | 1,836 | 4,860 | 147 | 9 | 1,810 |
| 23 | — | 305 | 4,235 | 13,310 | 294 | 11 | 3,180 |
| 31 | — | 894 | 15,225 | 63,000 | 879 | 15 | 7,696 |

The columns of the based relation matrix lie in the moment kernel by direct expansion. The exact rank routine checks both ranks and equality of the two relation ranks. In every row the based columns span the integral kernel. The second verification pivots at entries of absolute value 1 and computes Smith factors of the remaining matrix. For $p=31$ this gives 868 unit pivots and 11 further unit factors. On the other side the cokernel of the moment matrix in the free odd coordinates is cyclic of order $(p+1)(p^2+1)/4$ in these six tests. We assert no general index formula.

At $p=7$ the seven successive columns of the moment matrix are given by
$$
 M=\begin{pmatrix}
 -4&4&-2&-1&-6&-5&-3\\
  3&2& 4&-3&-3&10&-4\\
  3&6&-4&-1& 1& 0& 6
 \end{pmatrix}.
$$
The four integral cycles supplied to the joint lift rule are
$$
 (0,1,1,2,0,0,0),\ (-1,1,1,0,1,0,0),\
 (-1,0,-1,1,0,1,0),\ (-1,1,2,1,0,0,1).
$$
They generate the kernel since its last four coordinates $(i,j,k,l)$ are subject precisely to $i+k+l$ even, by eliminating the first three columns. All four have certified integer lifts with every signed row retained. The other three calls concern $t(0,1,0)$. For $t=20,50$ the separating row is $(-42,-1,45)$ modulo 100. For $t=100$ the lift is $(2,-7,0,-36,0,0,0)$. In fact the separator detects every $t$ not divisible by 100. All seven certificates passed the native formal replay and failed on changing one panel orientation.

### Lean scope

* [SixLabels](../lean/BeilinsonSoule/SixLabels.lean), [SixSymmetry](../lean/BeilinsonSoule/SixSymmetry.lean) and [SixEquation](../lean/BeilinsonSoule/SixEquation.lean) prove the chart inversion up to 2-torsion, pair formula, adjacent swaps from the five chart moves, and both polynomial identities.
* [SixPencil](../lean/BeilinsonSoule/SixPencil.lean) proves reconstruction, the triangle substitution and (4) with its cancellation.
* [SixDistribution](../lean/BeilinsonSoule/SixDistribution.lean), [SixCocycle](../lean/BeilinsonSoule/SixCocycle.lean) and [SixDiameter](../lean/BeilinsonSoule/SixDiameter.lean) prove the dual transfer argument, the odd primitive theorem for abstract abelian groups, normalization from the symmetric cocycle, its converse up to homomorphisms and formula (9).

The complex geometry, the identification with configuration homology, Theorem 2 and the field comparison are written arguments. The numerical generation of the finite matrices is checked by Python. The formal replay certifies the supplied systems. No passage from the finite-field rows to the real equation is claimed.
