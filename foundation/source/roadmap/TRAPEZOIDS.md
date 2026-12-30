# A three-variable equation for all fields of characteristic zero in weight two

29 December 2026 · Research proof for review · [Circle presentation](CIRCLE.md) · [One quadratic extension](SWAP.md) · [Projective comparison](../campaign6/Comparison.md)

This note concerns the full characteristic-zero question in **weight two and degree zero**. Over the reals the five-point generators can be reduced to trapezoids. Their signed boundary has a symmetric expression in three real variables. The unknown in the resulting interpolation problem is an arbitrary odd function of one real variable. There is no continuity, boundedness or measurability assumption.

## 1. The test

Write
$$
   r_z(t)=\frac{1+t^2-z^2}{2z},\qquad
   Q(x,y,z)=\frac{(1+x^2+y^2+z^2)^2-4(x^2y^2+y^2z^2+z^2x^2)}{8xyz}.
$$
For each odd function $h:\mathbb R\to\mathbb Q$ put $D_h=0$ on $xyz=0$ and elsewhere set
$$
\begin{aligned}
 D_h(x,y,z)={}&h\big(Q(x,y,z)\big)\\
 &+\sum_{\rm cyc}\big(h(r_z(x+y))-h(r_z(x-y))\big)\\
 &+\sum_{\epsilon_i=\pm1}\epsilon_1\epsilon_2\epsilon_3
                h(\epsilon_1 x+\epsilon_2 y+\epsilon_3 z).           \tag{1}
\end{aligned}
$$

Here is the input specification on a function $D:\mathbb R^3\to\mathbb Q$.

1. It is symmetric and odd in each variable. For real $a,b$ put
   $K_y(a,b)=D((b-a)/2,y,(a+b)/2)$. Extend $K_y$ by zero if one entry is $\infty$.
2. On five points of $\mathbb P^1(\mathbb C)$ give value zero on repetitions or when four lie on one circle, including a straight line completed by infinity. Otherwise reorder and apply a complex projectivity to write them
   $$
              (a,b,c,-y+i,y+i),\quad
          a,b,c\in\mathbb P^1(\mathbb R),\quad 0\ne y\in\mathbb R .
   $$
   Use the value
   $$
                  K_y(a,b)+K_y(b,c)+K_y(c,a)                        \tag{2}
   $$
   with the sign of the reordering. Require independence of all choices.
3. On six points with four on a circle, the alternating sum on deleting one of the six points, starting with positive sign, is zero for this rule. This only uses four potentially nonzero terms.

**Theorem.** Under the [projective comparison](../campaign6/Comparison.md#3-identifying-the-coefficient-module), the following are equivalent.

* $K_4^{(2)}(F)_{\mathbb Q}=0$ for every field $F$ of characteristic zero.
* Every input $D$ satisfying 1–3 is $D_h$ in (1) for some odd function $h$.

Every $D_h$ satisfies 1–3. Moreover it suffices to find such an $h$ separately on each finite family of evaluations of (1). The theorem does not prove that the required function always exists.

The remaining test has no field parameters, no model of a curve and no motivic term in its statement. Its points and arbitrary functions still range over the reals. In particular a finite interpolation check does not answer it.

## 2. Generation by trapezoids

Use rational alternating projective lists as in [SIX](SIX.md), with conjugation as involution. Let $T$ be an alternating, projectively invariant, conjugation-odd five-point function, zero if four points lie on a circle. Suppose its alternating sum on every six points is zero.

All five-tuples in general position admit a presentation as in condition 2. To see the same-side assertion, identify the sphere with the unit sphere in affine three-space by stereographic projection. Four points lie on one circle exactly when their affine representatives are coplanar. For the given five, the five vectors with a last coordinate 1 have one linear dependence up to scalar and all coefficients are nonzero. There are coefficients of both signs. Choose two of opposite sign. Evaluating the affine equation of the plane of the remaining three on the dependence shows that the chosen two are on the same side of that plane.

Send the circle through those three points to the extended real line and the chosen side to the upper half-plane. Write the two images as $u,v$. A real projectivity of positive determinant puts them at the same height. If their imaginary parts differ, choose $t\in\mathbb R$ with
$$
                 \frac{|u-t|^2}{\operatorname{Im}u}
                 =\frac{|v-t|^2}{\operatorname{Im}v}.
$$
The discriminant of the difference of these quadratics in $t$ is $4|u-v|^2/(\operatorname{Im}u\operatorname{Im}v)>0$. Now use $w\mapsto -1/(w-t)$. A real translation and positive dilation finish the normalization.

Form the trapezoid value
$$
              D(x,y,z)=T(\infty,z-x,z+x,-y+i,y+i).                  \tag{3}
$$
This is odd in $x,y$ by alternation. Simultaneous negation negates it, by $w\mapsto-\bar w$, so it is odd also in $z$. When $z=0$ the two base segments have the same midpoint coordinate. The four finite points lie on a circle or two of them repeat. Alternating deletion after adjoining infinity to the presentation of condition 2 gives exactly (2), since deleting either upper point leaves four on the real circle. The same formula follows from (3) if one of $a,b,c$ is infinity.

For symmetry consider two horizontal rows $a,b$ and $c+i,d+i$ of a trapezoid. Replace $a$ by $a'=c+d-a$. The value of the five-list with infinity is unchanged. Indeed insert $a'$ next to $a$ in the six-term identity. Deleting any term other than $a,a'$ leaves four points on a circle. For the deletion of infinity the three real points alone would not suffice, but $a,a',c+i,d+i$ have the same midpoint coordinate for the two segments. Repetitions cause no difficulty. For $c=-y,d=y$ this gives
$$
                         D(x,y,z)=D(z,y,x).
$$
The map $w\mapsto\bar w+i$ exchanges the two horizontal lines and negates the value by conjugation. After reordering the two pairs and making a real translation this says $D(x,y,z)=-D(y,x,-z)$. The two transpositions give full symmetry.

Conversely, an input satisfying 1–3 defines $T$ by (2). It is alternating and projectively invariant by condition 2. Under conjugation apply also the projectivity $w\mapsto-w$ to the normalized conjugate tuple. Then $a,b,c,y$ are all negated, so the value changes sign. It recovers (3). For $xyz\ne0$ the only possible circle of four in (3) would require a collinear triple of finite points or equality of the two midpoint coordinates, both excluded. If $xyz=0$ the zero convention agrees.

To see the full six-term law, its left side $R=d^*T$ is alternating with $d^*R=0$. Condition 3 supplies exactly the hypothesis at the end of [SIX §2](SIX.md#2-four-points-on-one-circle). [Sections 3–4](SIX.md#3-two-disjoint-circles) then prove $R=0$ using two triples on circles, independently of any symbol calculation. Briefly, if the circles meet, insert a point of intersection. If they do not, parametrize the two circles by phase labels at their common complex point in the complexified plane sections. Two labels on one circle and two on the other are concyclic just when the sums differ by a fixed offset. The seven-point identity allows reflecting a single label about any such opposite sum. Composing the reflections gives an exchange of two labels on the first circle while preserving $R$. Alternation gives zero. This proves the claimed correspondence of the test functions with all the stated $T$.

## 3. Converting the moment

Use the quotient group $A=\mathbb C^\times/\mathbb R^\times$ written additively. A nonhorizontal direction has unique coordinate $v$ given by $s(v)=\arg(v+i)$, where $\arg$ is the quotient map. In these coordinates $s(-v)=-s(v)$. Hence odd functions $\psi$ on $A$ correspond exactly to odd functions $h(v)=\psi(s(v))$ on the reals, extending by zero at the horizontal direction.

An odd function on quadruples of the form
$$
 C_\psi(\infty,0,1,w)
    =\psi(\arg w)-\psi(\arg(1-w))+\psi(\arg(1-w)-\arg w)
$$
gives a $T=d^*C_\psi$ of the stipulated kind, by [CORRECTION §4](CORRECTION.md#4-image-of-the-configuration-map). All the stipulated $T$ which are coboundaries are obtained in this way, by [SIX §5](SIX.md#5-recover-the-odd-function-from-a-primitive).

For (3) write
$$
 \alpha=s(x-y-z),\quad\beta=s(-x+y-z),\quad
 \gamma=s(x+y-z),\quad\eta=s(-x-y-z).
$$
The three pairs of opposite edge directions are $(\alpha,\beta),(\gamma,\eta),(0,0)$ in the order of [SIX §1](SIX.md#1-five-points). The expansion of $d^*C_\psi$ there and in §5 is
$$
\begin{aligned}
 &2(\psi(\alpha)+\psi(\beta)-\psi(\gamma)-\psi(\eta))\\
 &+\psi(\gamma-\alpha)+\psi(\gamma-\beta)
       +\psi(\eta-\alpha)+\psi(\eta-\beta)
       +\psi(\gamma+\eta)-\psi(\alpha+\beta)\\
 &+\psi(\alpha+\beta-\gamma-\eta).
\end{aligned}
$$
The first line gives the eight terms of (1). For the second use
$$
 s(u)-s(v)=s\left(\frac{1+uv}{v-u}\right),\qquad
 s(u)+s(v)=s\left(\frac{uv-1}{u+v}\right)
$$
when the denominators are nonzero. Grouping by denominators $2x,2y,2z$ gives the cyclic sum. The last line is the direction of
$$
             \frac{(z-i)^2-(x-y)^2}{(z-i)^2-(x+y)^2}.
$$
Multiply by the conjugate of the denominator. The imaginary part of the resulting numerator is $8xyz$ and its real part is the numerator of $Q$. This proves (1).

Every functional on the conjugation-minus part of the fourth projective homology has a representative of the stipulated kind by [SIX §7](SIX.md#7-a-limitation-of-the-circle-condition). Vanishing of that part is equivalent by linear separation to all of them being coboundaries. The computation just given and §2 identify this with the test of §1. The comparison with $K_4^{(2)}$ is natural for conjugation. Apply [SWAP §3](SWAP.md#3-construction-and-proof-of-1) to $\mathbb C/\mathbb R$ to finish the equivalence in the theorem.

For the finite-evaluation assertion take the vector space of finite rational sums of symbols $\langle u\rangle$ for $u\in\mathbb R$ with $\langle-u\rangle=-\langle u\rangle$. Write $M(x,y,z)$ for (1) with $h(u)$ replaced by $\langle u\rangle$. If every finite family is interpolated, any finite relation among the $M$ holds also among the values of $D$. Thus $M\mapsto D$ defines a functional on their span. Extend linearly to the full space. Its values on the symbols give the required single odd $h$.

## 4. A relation with only one change of chart

There is a useful necessary condition on $D$. For $y\ne0$, put $s=1+y^2$ and $H_y(a)=K_y(a,0)$. For nonzero $a,b$,
$$
            K_y(a,b)+K_y(s/a,s/b)=H_y(a)-H_y(b).                    \tag{4}
$$
Indeed evaluate (2) at $a,b,0$ and use the real projectivity $w\mapsto-s/w$. It exchanges the upper points and sends $0$ to infinity. Since $K_y(-u,-v)=K_y(u,v)$, the result follows. At repetitions both sides obey the same identity.

In particular, after matching $D$ with a candidate $D_h$ wherever two coordinates agree, write $D'=D-D_h$. Then for $z^2\ne x^2$,
$$
       D'(x,y,z)=D'(R x,y,R z),\qquad R=\frac{1+y^2}{z^2-x^2}.       \tag{5}
$$
In (4) take $a=z-x,b=z+x$ and use the oddness in the first variable. The two $H$ terms vanish because their first and last arguments have opposite signs and the same magnitude. The zero-coordinate cases of (5) follow directly. Permuting variables gives two further transformations. All three preserve $Q$ away from the zero coordinates, as is seen by writing its numerator as
$$
        (z^2-x^2)^2+2(x^2+z^2)(1-y^2)+(1+y^2)^2 .
$$

One limitation on using (5) is visible on the common level of $Q$ and $t=z/(xy)$. The transformations keeping $x$ or keeping $y$ preserve $t$. Write
$$
         s_0=(1+x^2+y^2-t^2x^2y^2)/(xy).
$$
On this level $s_0^2=4(1+2t Q-t^2)$. Up to paired sign changes the transformations exchange the two roots in one variable of
$$
                 1+x^2+y^2-t^2x^2y^2=s_0xy .                        \tag{6}
$$
For example the product of the two $y$ roots at fixed $x$ is $(1+x^2)/(1-t^2x^2)$, giving exactly the indicated rescaling. The resulting invariance is on these specific orbits. It implies neither constancy on the level nor the existence of the initial interpolation on equal coordinates.

## 5. Exact finite interpolation checks

Use the [alpha.11 checkout](ALPHA11.md). Run from this repository's root and also check the formal coordinate computations.

```sh
python -X utf8 -IB roadmap/trapezoids.py --engine ../RE2-alpha11 --replay roadmap/trapezoid-witness.json
(cd lean && lake build BeilinsonSoule.Trapezoid)
```

Take all unordered triples from $\{1,\ldots,b\}$ with repetitions. For each triple take (4) in every distinct position, and (2) for each of the ten choices of triple in (3) and each available rational solution of the equal-height equation. The latter step requires that both remaining points be on the same side. Choose the real triple in index order and the pair in index order. Normalize the triple to $\infty,0,1$, take a real sign change if needed, invert at the chosen root when finite, then translate and dilate. Bring the original value to the other side. Discard zero columns after signs and symmetry.

Let $U$ consist of the initial triples and all variables seen in these moves, with canonical positive coordinates in increasing order. Write $M_U$ for the moment matrix from (1), and $R$ for the first set of relations. Make all the same moves starting from **every** triple of $U$, giving columns $L$ in a larger space. Write $L_o$ for the restriction of those columns to rows outside $U$.

| $b$ | Initial | Size of $U$ | Rank $M_U$ | Rank $R$ | Deficit | Columns of $L$ | Rank $L$ | Rank $L_o$ | Deficit after lifting |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 10 | 65 | 34 | 31 | 0 | 402 | 182 | 151 | 0 |
| 5 | 35 | 241 | 114 | 122 | 5 | 1444 | 712 | 585 | 0 |
| 7 | 84 | 525 | 232 | 287 | 6 | 3076 | 1571 | 1278 | 0 |

The final deficit is $|U|-\operatorname{rank}M_U-\operatorname{rank}L+\operatorname{rank}L_o$. In each window every relation among the $M(x,y,z)$ is generated with zero net contribution on all exterior rows. Thus any admissible $D$ admits an odd interpolant on these whole sets $U$. No bound on a sufficient number of extensions for arbitrary finite sets follows.

The [script](trapezoids.py) computes every initial moment on $U$ also by deleting points and using the Gaussian rational cross ratios. It verifies all relations symbolically in the free odd space and computes exact ranks with the pinned RE2 routine. For the [witness](trapezoid-witness.json), form a left-to-right kernel basis on the columns of $M_U$. Append it to $R$ and retain the new independent columns. For each one solve for its preimage in the combinations of $L$ cancelling outside. The file records the target and the lift in the original columns of $L$, both indexed from zero. The order of $U$ is lexicographic. At each triple, the order in $L$ is the sorted permutations with $x<z$ in (4), then the charts as enumerated above, with the positive radical first and infinity before the other root if available. The supports of the lifts are $2,9,3,2,1$ and $2,11,11,8,1,1$. Substitution checks all coordinates. Flipping the first nonzero coefficient fails in every case.

[Trapezoid.lean](../lean/BeilinsonSoule/Trapezoid.lean) checks the discriminant polynomial, the signed expansion from the four given directions to the formula in (1), the invariance and involution computations, the cleared level identity for (6) and the passage from (4) to (5) with the diagonal and oddness hypotheses. It does not formalize the configurations, the comparison or the universal interpolation assertion.
