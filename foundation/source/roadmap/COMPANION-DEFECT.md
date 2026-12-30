# Correcting a closed lift on every point sum

29 December 2026 · Research proof for review · [Point sums](POINT-SUMS.md) · [Marked tests](PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation) · [Moving](CLOSED-SWITCHES.md)

Keep the rational signed spaces over $T=E(\overline{\mathbb Q})$, $V=T\otimes\mathbb Q$ and $N=\ker\delta\cap\ker\rho$. The projection $r$ retains the three residual group sums and both completion sums, with their full translation and inversion conventions. This note uses the affine functional calculations of the [first marked test](FIRST-TEST.md) and the [open moving theorem for closed switches](CLOSED-SWITCHES.md). It gives a proposed proof conditional on the written arguments there, including the modification in §2. None of the geometric assertions here is certified by the rank code.

**Theorem.** For every finite $h\in\ker\rho$ there exist finite $w$ and $n\in N$ with
$$
                      r(h-\theta w-n)=0.                            \tag{1}
$$
In particular all that remains of the second test is to handle the closed sums in $\ker r$. A zero projection in (1) is equality of signed chains on actual group labels, before taking any polynomial moment.

## 1. A functional and its companion defect

Suppose (1) fails. Separate the image of the input from $r(\operatorname{im}\theta+N)$ by a rational functional. On the signed numerical cycles [the two-period theorem](POINT-SUMS.md) lets us write the functional as
$$
               F=\tau P+\omega Q,\qquad
        \tau:T\longrightarrow\operatorname{Hom}(\bigwedge^2V,\mathbb Q)
                                                                    \tag{2}
$$
with $\tau$ odd and $\omega$ linear on the second target of (1) there. Indeed factor through the image of the two periods and extend linearly. Use the same formula also for individual switches, absorbing $r$ into the notation. Thus $F$ kills $\theta$ and $N$ and detects the proposed input. Use $F(p,q,b;l)$ for the value on three group sums with difference $l$ of the ordered completion parameters.

On $\ker\delta$, the functional factors through $\rho$ since it kills $N$. Extend this factor to a functional $G$ on all pairs of marked fibres. Use the [stars and their companions](MARKED-PAIRS.md#2-one-row-changes-and-companions). Translate the distinguished point to zero. For pole pair $U$ of sum $p$ and three other positions $i,j,k$, put
$$
     f_U(i,j,k)=G(E_U(i,j,k;0)),\qquad q=i+j+k-p .
$$
If the companion is $U'$ of sum $q$, then
$$
\begin{aligned}
 f_{U'}(i,j,k)-f_U(i,j,k)&=R(p,q;i,j,k),\\
 R(p,q;i,j,k)&=\sum_{\rm cyc}F(p,q,j;i-k).                       \tag{3}
\end{aligned}
$$
For example the first switch goes from the triple missing $k$ to that missing $i$. The third residual pair is $\{0,j\}$ and the difference of the two completion sums is $i-k$. This gives exactly the sign in (3).

The crucial feature is that $R$ is independent of the **affine** representative of the projective labels. At fixed pole pair, $f_U$ kills alternating deletion on four arms by cancellation of the edge terms defining a star. It also satisfies the diagonal relation, the signed sum over the four distinguished positions. For each three positions this is the cyclic identity for a single change of mark. All statements apply for simple lists with distinct finite scalar labels. An interpolant of degree two is considered up to affine transformation, so its pole divisor specifies it once the sum is fixed.

## 2. Passing from affine to projective data with a defect

We need the following consequence on one nonempty open of $i,j,k,p$. There are functions $Z_p(i,j,k)$, alternating in their three arguments, such that
$$
  Z_q(i,j,k)-Z_p(i,j,k)=R(p,q;i,j,k),\qquad
  \sum_{a=1}^4(-1)^{a-1}Z_p(y_1,\ldots,\widehat y_a,\ldots,y_4)=0
                                                                    \tag{4}
$$
on the corresponding general domains. We give the changes required in the earlier affine arguments. Assuming an arbitrary scalar-independent defect disappears from the box equation would skip a condition.

Average the two values of $f$ attached to each scalar four-list, with multiplicity at a coincident pole sum. Denote the result by $\bar f$. This retains odd inversion, alternating signs and the diagonal relation. On the sheet $p$ of the projective ratio it differs from $f_U$ by $R(p,q;i,j,k)/2$. In particular the five-list relation for $\bar f$ has an error independent of a simultaneous translation of the finite reciprocal labels. The reciprocal label of the distinguished point is infinity.

**The four transfers.** Follow the [affine box calculation](AFFINE-BOXES.md#1-four-transfer-equations) at an anchor $x$, including a fixed nonzero point of order two. Start with $a=(i,j,p+q-i-j)$ and sums $r=p,s=q$. At vertices of a square flip a subset $B$ of the first two positions. A flip at $m$ replaces
$$
 a_m\longmapsto 2x-a_m,\qquad
 (r,s)\longmapsto (b-r,b-s),\qquad
 b=x+a_{m+1}+a_{m+2}
$$
with cyclic indices. These substitutions commute for the two flips. For an edge from a vertex before a flip to its result use primes for the latter data. Define $C(p,q)$ as follows, suppressing $x,i,j$.

* At each vertex include $(-1)^{|B|}R(r,s;a)$.
* For every edge from that vertex with $m\notin B$ include
$$
      (-1)^{|B|}\big(R(s,s';x,a_{m+1},a_{m+2})
                      -R(r,r';x,a_{m+1},a_{m+2})\big).
$$

For the unaveraged functions, subtracting the two boundary identities at the vertex gives the three anchored differences summing to $-R(r,s;a)$. Adjacent occurrences of a shared anchored face contribute the displayed edge difference, by (3). Thus the four terms left in the alternating square have sum $-C(p,q)$.

Here is the special identity needed for (2).
$$
                         C(p,q)+C(q,t)+C(t,p)=0.                    \tag{5}
$$
It holds separately for each of $P,Q$ as a vector identity. A finite verification uses the basis of $\mathbb Z^6$ for $x,i,j,p,q,t$. Form the three squares by the rule above, replacing $R$ by its three terms in (3). For $P$ collect the coefficients of every odd label on the twofold exterior basis. For $Q$ collect every threefold exterior coordinate times both ordered twofold exterior coordinates. On these 108 terms both arrays are zero by [the integer replay](sum_identities.py). A single reversed sign fails both checks. This is a free-label identity, so it specializes also to the chosen torsion anchor. No admissibility of the auxiliary squares is required to evaluate the formal expression. Skewness in $p,q$ is immediate. Hence $C(p,q)$ splits into a function of $p$ minus the same function of $q$.

On passing to $\bar f$ each remaining anchored value acquires a constant depending on its own sheet. At these four positions its sheet is a translate of $p$ or a translate of $q$ by a fixed combination of $x,i,j$. Thus the right side of the [box equation (3)](AFFINE-BOXES.md#1-four-transfer-equations) is a sum of a function of $m$ and a function of $n$ in the coordinates of the scalar table. One can choose a sheet over each ratio separately, since the four anchored functions are now single valued. The error is independent of $w$.

**The remaining steps.** The following details identify where the exact equations are still needed.

1. In [homogeneous coordinates](AFFINE-BOXES.md#3-isolating-one-summand), $m$ uses only $X$ and $n$ only $Y$. The four $P_h$ differences kill any function of $n$. After these differences a function of $m$ still uses only $X$ and is killed by the next $Q_h$ difference. The isolated equation is therefore identical. In the proof for [every allowed translate](AFFINE-BOXES.md#no-extra-exceptional-translations), one can fix the sheets over the finitely many first ratios and let the other sheet vary generally. The excluded equalities and nonzero-label requirements are precisely those in that proof. The homogeneous lemma thus applies with the same conclusion, including an unspecified constant.
2. In [gluing pair terms](PAIR-TERMS.md) the transfer equations are in the quotient by constants, logarithms and functions of finite support. For fixed sheets the transfers hold there without error. In the comparison at equal labels on two different triangles, each individual four-list is admissible and only these quotient identities are used.
3. In [localizing logarithms](LOCAL-LOGS.md) the first use of the finite-support comparison extracts a logarithm coefficient. Constants contribute zero. The second use extracts an actual value minus its constant and logarithmic expression at an allowed translation. A transfer with a constant error holds with that same error on all allowed translates. Its expression on general translates has the identical constant error by uniqueness. Subtraction gives exactly the pointwise identity required in that comparison. Additivity of a difference through a third choice is unchanged.
4. The [interchange calculation](INTERCHANGE.md) uses coefficients at the specified centres in transfers. The error has no coefficient there. In removing the anchor the four-arm boundary for $\bar f$ now has an extra term independent of simultaneous translation. It belongs to the translation-invariant remainder in equation (10) of that calculation. The [first diagonal calculation](DIAGONAL-LOGS.md) uses the unchanged diagonal relation, and [identification of the coefficients](IDENTIFY-PERIOD.md) uses the resulting difference equations. All coefficient symmetries are those of $\bar f$, including equality on companion sheets.
5. In [the second diagonal calculation](SECOND-DIAGONAL.md), the extra term on removing the anchor is homogeneous as well as translation invariant. For a fixed projective class it is unchanged when the pole of the scalar chart varies. It enters the projective remainder only. The comparison of two diagonal identities therefore has the same right side. The two anchor extensions cover all allowed translations as there. Equivalently, on each sheet use the exact boundary for $f_U$ and change the four values by their individual constants.

Consequently on the general domain of the second diagonal formula,
$$
            \bar f=U_0\mathcal L+d^*L_0+Z ,
$$
where $Z$ is a function of the projective data. The first term is a functional on the [pointwise logarithmic period](LOG-PERIODS.md) and the second is a sum over edges of functions of the two reciprocal labels up to scaling. Undo the averaging by taking $Z_p=Z-R(p,q;i,j,k)/2$. The period and edge terms have identical values on the companion sheets. They kill the boundaries at fixed interpolant, by the logarithmic identity and double deletion. The same is true of $f_U$ before subtracting them. For general $p$ and four general arms one may choose the affine coordinate avoiding all poles and with all labels distinct. The faces meet the required open by dominance of each deletion. This proves (4).

## 3. Five free arms

Choose $x_1,\ldots,x_5,p$ generally and put $q=\sum x_i-p$. For the three remaining positions after omitting $i,j$ take the two sums $p-x_i,q-x_j$. They are companions. Alternate the first identity (4) over the five arms. Each $Z$ side vanishes by the second identity, first with one omitted index fixed and then with the other fixed. Expanding the cyclic sum in (3) and dropping its common multiplicity gives
$$
     \sum_{(i,j,k,r,s)}\operatorname{sgn}(i,j,k,r,s)
          F(p-x_i,q-x_j,x_k;x_r-x_s)=0.                            \tag{6}
$$
This is a double deletion of the type in [the projective calculation](PROJECTIVE-PERIODS.md#3-two-contractions). All parameters at every application of (4) are general on a common open. Each map to four arms and a sum, or to three arms and a sum, is dominant.

Put $z=p-q$. The contribution of $P$ to the alternating sum before applying $\tau$ is
$$
 8\sum_{i<j}(-1)^{i+j-1}
 \big(e_{x_i-x_j+z}+e_{x_i-x_j-z}-2e_{x_i-x_j}\big)\otimes A_{ij},   \tag{7}
$$
where $A_{ij}=(x_a-x_c)\wedge(x_b-x_c)$ for the remaining indices $a<b<c$. This identity is checked on the basis of $\mathbb Z^6$ for $x_1,\ldots,x_5,p$. The $Q$ sum is even in $z$ by interchanging $p,q$ and $i,j$. Its value at $z=0$ vanishes by the same replay, taking twice the five free basis vectors for the $x_i$ and their half-sum for $p$. As $Q$ uses only rational vectors, the alternating expression is a polynomial of degree at most five in the $x_i$ at fixed $z$. Its monomials use at least four distinct $x_i$, since interchanging two unused inputs reverses the sign. These assertions about polynomials can be checked in any finite-dimensional span.

Work now with $x_i,z$ as independent variables. The map from the previous parameters is finite surjective, and the formula depends only on these new variables. Remove the image of the exceptional locus. Take two arbitrary general forward differences in $x_1$ and two in $x_2$, retaining $z$ throughout. This kills the whole $Q$ contribution, as a surviving monomial would have degree at least six in the $x_i$. It kills all of (7) except the term with $\{i,j\}=\{1,2\}$, since either area variable occurs at most linearly. Write $\Delta_u f(t)=f(t+u)-f(t)$. We obtain
$$
    \Delta_{b_1}\Delta_{b_2}\Delta_{b_3}\Delta_{b_4}
              \big(\tau(t+z)+\tau(t-z)-2\tau(t)\big)=0             \tag{8}
$$
for general $b_1,\ldots,b_4,t,z$. Indeed the remaining $A_{12}$ ranges over a spanning set on any nonempty open of the other three arms. The images of points of any cofinite subset of the curve span $V$ by taking differences. Apply this one argument at a time to the two differences in the area.

Subtract the versions of the symmetric difference in (8) centred at $t+u$ with steps $u,v$. This gives the ordinary two differences with increments $u+v,u-v$ at $t$. The linear substitutions are dominant and the last isogeny is finite. Thus every sixth mixed difference of $\tau$ is zero for a general tuple of arguments and increments.

## 4. Polynomial extension and the seventh degree

Here is the precise difference principle used in this argument. If a function on $T$ with values in a rational vector space has vanishing mixed differences of order $d+1$ on a nonempty open of $T^{d+2}$, then on a cofinite subset it is a sum of diagonals of symmetric multiadditive maps of degrees at most $d$. For $d=0$ compare independent general points. In general the $d$th difference at general increments is independent of the general base point, by the same comparison. Denote the value by $A(h_1,\ldots,h_d)$. It is symmetric and additive in each slot on joint opens by composition of differences.

To extend it to an arbitrary tuple $r$, take
$$
             \Delta_{r_1}^{(1)}\cdots\Delta_{r_d}^{(d)}A(h)
$$
at general $h$, where the superscript indicates the slot. This is well defined and independent of general $h$. In one slot compare two general $h_i,j_i$ by expanding $A$ at $h_i+j_i+r_i$ in the two ways using $h_i+r_i$ and $j_i+r_i$. The two pairs of arguments are general even for fixed $r_i$. Do this at all the finitely many translates in the other slots, and then one slot at a time. Comparing via a common general tuple gives a unique value on an open. It agrees with $A$ generally. Composing differences at translated general points gives additivity for arbitrary arguments. Subtract the diagonal of this extension divided by $d!$ and induct. Each map factors through $V$ in each variable. An ordinary polynomial of these types vanishing generally is zero everywhere. For example, take its highest mixed differences and use multiadditivity, then descend in degree. This last assertion works on products of curves too by applying the one-variable assertion successively.

By oddness, $\tau$ agrees generally with a sum of degrees $1,3,5$. Replace it by this polynomial and call the resulting expression in (2) $F_0$. The finitely many exceptional arguments can be avoided in (6), since all the label arguments there are nonconstant linear forms. Now (6) holds identically by polynomial extension. Its parts of degrees $3,5,7$ hold separately by dilation. The same applies to the alternating pentad relation, which also follows directly from (1) of [the point-sum calculation](POINT-SUMS.md#1-signs-and-coordinates).

**Degree seven.** The seventh part of $F_0$ vanishes on all numerical cycles. To check this, regard it as a functional on degree-seven moments of signed chains. It kills the alternating pentad image and the powers from (6). In three columns take all the weights of total seven. For each of them take the four lists of six integer vectors specified in [the replay](sum_ranks.py), form the signed expression in (6), take that multidegree of the seventh powers and apply the stabilizer signed sum. These columns are killed by $B$. The code verifies the equality
$$
     \operatorname{rank}[K'\mid\text{four columns}]
                       +\operatorname{rank}B=\dim\operatorname{im} H_s
$$
over $\mathbb Q$. Multidegree extraction is justified by scaling the three coordinates independently in (6) and taking coefficients. All test vectors can be specialized in any three-dimensional rational subspace of $V$. In arbitrary dimension the natural span of the pentad and double-deletion tests therefore contains the kernel, by the projection argument of [§5 there](POINT-SUMS.md#5-low-degrees-in-arbitrary-rank). More explicitly one may intersect that span with the kernel before using orthogonal complements. It contains every projected kernel by the calculation in three columns. This proves the assertion. This step uses a rank test on the full signed kernel, including the two extra directions found by $Q$.

## 5. Lower moments supplied by changes of lift

Write $P_j$ for $P$ with $e_x$ replaced by $x^j$. For $w=u\wedge v\wedge t$ set
$$
       C(w)=u\otimes(v\wedge t)+v\otimes(t\wedge u)
                               +t\otimes(u\wedge v).
$$
A product by a symmetric tensor below multiplies its first factor. For a cubic triple with common sum zero denote the three rows by $A,B,C_0$, and put $\Sigma_A=\sum_{a\in A}a^2$ and likewise for the others.

**Orbit identity.** For any $w$ in the third exterior power of the span of the nine points there is a finite $n\in N$ with
$$
        P_1(n)=\tfrac{10}{3}C(w),\qquad
        P_3(n)=2(\Sigma_A+\Sigma_B+\Sigma_{C_0})C(w).              \tag{9}
$$
This strengthens the [volume calculation](PAIR-COMPLEX.md#5-a-nonzero-obstruction-for-a-fixed-choice-of-switch-lift) on the same formal orbit. Begin with the three rows $(e_{2i-1},e_{2i},-e_{2i-1}-e_{2i})$ in the free group of rank six. Use the 540 signed columns with their two ends. Make the $540$ by $20$ integer matrix $D_0$ of row vectors $a\wedge b\wedge l$ in the notation of the point-sum calculation. The identity replay does the following.

* Check both choices of sign and end for each coordinate of $D_0$ and $P$. The odd labels give 63 directions up to sign.
* Multiply the 1,080 two-slot marginal rows and the 40 unmarked rows by $D_0$. All entries vanish. Check $W=D_0^tD_0$ has rank 20.
* For every column $j$ of $D_0$ compare both moments with the right sides of (9) at $w=W_j$. For $P_1$ this gives 1,800 integer equalities after clearing the factor three. For $P_3$ it gives 16,800 integer equalities. In the symmetric basis each initial row contributes $2e_i^2+2e_ie_{i+1}+2e_{i+1}^2$ for its first index $i$.

Thus a rational combination with coefficients $W^{-1}w$ supplies the required change in formal coordinates. For any actual triple lift $w$ to the formal exterior cube and specialize. The [switch replacement rule](QUARTIC-SWITCH.md#4-extending-a-switch-by-a-fresh-fourth-mark) applies on the entire orbit. Coincident or trivial terms are collected with their signs. It suffices below to use general triples only.

Write the two lower parts of $F_0$ as $\tau_1P_1+\tau_3P_3$, with linear functionals on the corresponding symmetric tensor targets. For every general triple the value of $F$ on the orbit equals that of $F_0$. Indeed the nonzero label directions in the formal orbit avoid the finite exceptional set on a common open. Nonemptiness follows also by [full rank over the span of the exceptions](GENERIC-TRIPLES.md). The degree-seven part has just been shown to kill every numerical cycle. Since $F$ kills $N$, equation (9) gives
$$
   H_0(w)+H_2(w,\Sigma_A+\Sigma_B+\Sigma_{C_0})=0,                \tag{10}
$$
where $H_0(w)=\tfrac{10}{3}\tau_1 C(w)$ and $H_2(w,S)=2\tau_3(S C(w))$. The equation holds for all the indicated $w$ on a common open of triples. To pass to unordered rows one may impose every ordering at once on the finite cover.

Fix three general points $a,b,c$ and take $w=a\wedge b\wedge c$. In the plane model of sum zero take $A$ through $a,b$ and let $B$ be a general line through $c$. Let $C_0$ run in the pencil through $A,B$. This parameterization dominates the space of triples, since every general triple can be so marked. Equation (10) shows $H_2(w,\Sigma_{C_0})$ is constant along the general part of such a pencil. These are all general lines through $A$ in the dual plane, since $A$ does not contain $c$.

Repeat with $A'$ through $a,c$ and $B'$ through $b$. We obtain the same constancy on pencils through $A'$, with the harmless sign of $w$ reversed. The two projections from $A,A'$ give coordinates on an open of the dual plane. On a common nonempty open the function depends separately on each one of the two coordinates alone. It is constant there by comparing through a common general value of one coordinate. This uses a joint open in the two coordinates, obtained from the two parameterizations above. No continuity of the function is needed.

Now $C_0=(u,v,-u-v)$ for general $u,v$. The polynomial $H_2(w,u^2+v^2+(u+v)^2)$ is constant generally and hence everywhere. Setting $u=v=0$ gives constant zero, and taking $v=0$ and polarizing gives $H_2(w,S)=0$ for every $S$. Equation (10) gives $H_0(w)=0$. General $a,b,c$ suffice by trilinearity.

These conclusions kill the entire lower part on numerical cycles. In dimension three the possible $P_1$ images on degree-three cycles have dimension at most one by the rank calculation. For $P_3$ on degree-five cycles it is at most six. Equation (9), now used purely on formal labels, attains the full spaces $C(w)$ and $SC(w)$, respectively. Indeed send the first four basis vectors to vectors spanning three-space and vary the last two freely. Subtract the choice with both zero to obtain every square in $S$ up to a nonzero factor. For nonzero volume $w$, multiplication by $C(w)$ is injective on the symmetric algebra, by taking a nonzero wedge coordinate. This gives all six directions. Arbitrary substitutions into the formal marginal identities give numerical cycles since the deletion is identically zero. For higher dimension the two inclusions in these natural spaces follow by projecting to three columns. For example, take the orthogonal complement of the subspace generated by $SC(w)$ in the moment target. It is stable under every orthogonal projection on $V$. Vanishing of all projections in that complement suffices here because the moment target $\operatorname{Sym}^3 V\otimes\bigwedge^2V$ is spanned by $x^3\otimes(y\wedge z)$, each using at most three vectors. Work in a finite span at each application. This completes the proof that $F_0$ kills numerical cycles.

## 6. Removing the exceptions

The difference between $F$ and $F_0$ uses only finitely many exceptional arguments of $\tau$. The functions $l$ and $p_i-p_j$ avoid these points on a nonempty open of switches. By [moving a closed lift](CLOSED-SWITCHES.md) the proposed input can be put in that open modulo $\operatorname{im}\theta+N$. Its value under $F$ is unchanged. Its projection is a numerical cycle, so its value is now zero. This contradicts separation and proves (1).

In particular, given the written [first-test argument](FIRST-TEST.md), every class in the elliptic quartic problem can be represented by a finite marked lift closed on all actual rows and with **zero projection as a chain** to point sums. The individual differences with equal labels in such a lift need not be closed. The remaining equation is
$$
           \ker\rho\cap\ker r\ \subseteq\ \operatorname{im}\theta+N .
$$
No step in (1) asserts this inclusion.

## 7. Reproduction

```sh
python -X utf8 -IB roadmap/sum_identities.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/sum_ranks.py --engine ../RE2-alpha11 --full
```

The first command also checks the 30 surviving odd labels of (7) and the 1,640 nonzero ordered tensor entries of the formal $Q$ sum in (6). In particular $Q$ alone does not satisfy (6). The second command checks the signed degree-seven spanning tests in §4 and the lower dimensions in §5. These replays have no test for the last inclusion in §6.
