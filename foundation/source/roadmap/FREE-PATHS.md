# Free paths, cyclic functions and the extra two degrees

29 December 2026 · Research proof for review · [Semisimple lists](FREE-GROUPS.md) · [Two directions](TWO-DIRECTIONS.md)

There is an explicit filling after forgetting the base point condition on the **unknown** in the [word test](FREE-GROUPS.md#5-characteristic-zero). Its size is at most twice the size of the input realization on a cycle with all restrictions zero. The same move fills the sum of a cyclic input and its vertex interchange in the cyclic complex. To recover the original test one must control the part changing sign under interchange.

This note also identifies the cost of allowing all cyclic matrix coefficients in place of virtual traces. At any positive degree $n$ their simplicial homology is
$$
 H_n(\mathcal T)\simeq
 \bigoplus_{j=0}^{\lfloor(n-1)/2\rfloor} H_{n-2j}(\mathscr X)\{j\}
 \ \oplus\
 \begin{cases}
 F\{(n+1)/2\},& n\ {\rm odd},\\
 0,& n\ {\rm even}.
 \end{cases}                                                       \tag{1}
$$
The braces multiply the action of the $k$th power operation by $k^j$ for every $k\ge1$. In particular no virtual trace cycle acquires a false primitive by allowing cyclic matrix coefficients. The calculation does not give a dimension bound on $H_n(\mathscr X)$.

## 1. Paths and operations

Work over an algebraically closed field $F$ of characteristic zero. In simplicial degree $s$ use the graph of $s+1$ parallel edges $a_i:0\to1$ for $0\le i\le s$. Use paths with formal inverse steps, identifying insertion or removal of adjacent inverse steps, with composition in written order. Its loops at either vertex form a free group of rank $s$. For example at $0$ take the basis $a_{i-1}a_i^{-1}$ for $1\le i\le s$. Deleting a label on restriction reproduces the bar faces on this basis. Repetition reproduces the degeneracies.

Write $R_{uv}$ for the space of representative functions on paths from $u$ to $v$. These are finite linear combinations of matrix coefficients of finite-dimensional representations of the graph with every arrow invertible. They can be written as a single coefficient by direct sum. Equivalently a function is a linear form on the path space in some finite-dimensional quotient of the groupoid algebra. Indeed one direction uses the image of the algebra in endomorphisms, and the other its regular representation. On any nonempty graph every path space with given endpoints is a copy of the group after a choice of one edge.

Use three simplicial spaces
$$
 R=R_{00}\oplus R_{11},\qquad
 E=\bigoplus_{i=0}^s R_{10},\qquad
 \mathcal T=\{f\in R: f_0(a_i p)= f_1(p a_i)\text{ for every }i,p\}.
$$
The subscript on $f$ records the vertex. Thus $\mathcal T$ consists of functions invariant under cyclic rotation, including change of vertex. Put $\mathscr X\subseteq\mathcal T$ for the span of ordinary characters as in [FREE-GROUPS §5](FREE-GROUPS.md#5-characteristic-zero). For all spaces pull paths back along maps of label sets, with the marked edge of $E$ sent along the same map. In particular a face of $E$ forgets the component of the deleted label.

Define $\Psi^k f(w)=f(w^k)$ on loops. On $E$ view its $i$th coefficient as a function of $w=a_i p$ at $0$. Thus
$$
           (\Psi^k\theta)_i(p)=\theta_i\big(p(a_i p)^{k-1}\big).
$$
All these functions remain representative since a matrix entry of a power is a sum of products of entries, and products use tensor representations.

## 2. A based filling of twice the size

Use Moore cycles, those functions zero on every proper deletion. The simplicial normalization theorem permits this in positive degrees. For $f\in R_{uv}$ such a cycle, add a new first label $*$. On a path from $u$ to $v$ erase all occurrences of $*$ and its inverse. Reinterpret the remaining **labels** as an alternating path starting at $u$, ignoring their former orientations. Give the value of $f$ on this path if the resulting endpoint is $v$, and zero otherwise.

Removal of two inverse steps either removes two erased letters or two consecutive equal labels, hence is respected. This is a representative function. For an original realization with spaces $U_0,U_1$ use $U_0\oplus U_1$ at **each** vertex. The new edge acts by the identity. Each old edge acts by the involution switching the summands using $a_i$ and $a_i^{-1}$. Use the old initial vector on the $u$ summand and the old functional on the $v$ summand. In a row-vector convention the product reads from left to right. The path rule follows even for an unreduced path.

The face omitting $*$ is the input. All other faces vanish since erasure cannot introduce an old label. The alternating boundary is therefore exactly the input. In particular $H_j(R)=0$ for $j>0$, with $H_0(R)=F^2$ by evaluation on the constant loops.

The same construction fills $E$ in **all** degrees. For each old $i$ erase the new label in the $i$th coefficient and set the new coefficient to zero. A face deleting $i$ forgets that coefficient. In degree zero this last observation handles the lack of an original face condition.

For $f\in\mathcal T$ use on **both** vertices the sum of the two loop readouts after erasure, zero on an odd length. This is cyclic. A single rotation of an old letter switches the two starting points in the sum. A rotation of the new letter changes nothing. Define $\iota$ by switching the vertices and reversing the orientation of every letter without reversing the order of the word. The boundary just constructed is
$$
                            f+\iota f.                              \tag{2}
$$
It belongs to $\mathscr X$ at the level of the filling if $f$ is in $\mathscr X$, by taking the ordinary trace on the doubled representation. Thus $\iota$ acts as minus the identity on the positive homology of both spaces. No division by a word length occurred.

## 3. Projection onto ordinary characters

There is a natural retraction $P:\mathcal T\to\mathscr X$. For a loop $w$ write
$$
                    f(w^m)=\sum_{\lambda} p_\lambda(m)\lambda^m,
                    \qquad  m\ge1 .
$$
Here the sum is finite over distinct nonzero scalars, the $p_\lambda$ are polynomials, and the expression is unique. Existence follows by Jordan form. For uniqueness apply powers of the shift minus each unwanted scalar, which preserve the degree and nonvanishing of the polynomial at the retained scalar. Set
$$
                         P f(w)=\sum_\lambda p_\lambda(0)\lambda .
$$
This operation respects all restrictions and powers. Colliding eigenvalues after a power simply add their polynomials.

To see that the answer is a character combination, work in one corner of a finite-dimensional algebra $B$ realizing $f$ as a trace functional $\ell$, so $\ell(ab)=\ell(ba)$. We can use the actual image of the loop algebra. Split off a semisimple subalgebra $S$ mapping isomorphically to $B/\operatorname{rad}B$ by Wedderburn–Malcev. Write $\pi:B\to S$ for the projection. For $b$ the image of a loop, $P f$ gives $\ell(b_{\rm ss})$ by Jordan decomposition in the algebra. The semisimple element $b_{\rm ss}$ is conjugate by a unit to $\pi(b_{\rm ss})$. Indeed for the spectral idempotents $e_\lambda$ of $b_{\rm ss}$ the sum $\sum_\lambda e_\lambda\,\pi(e_\lambda)$ is the identity modulo the radical and intertwines the two systems. Also $\pi(b_{\rm ss})$ is the semisimple part of $\pi(b)$ since both parts are polynomials and the nilpotent part remains nilpotent. On $S$ a trace functional is a combination of matrix traces. Thus $\ell(b_{\rm ss})=\ell(\pi(b))$. This proves the assertion and $P$ fixes every ordinary character.

We use only the elementary splitting case over $F$. For completeness, lift the diagonal matrix units of the quotient to pairwise orthogonal idempotents by spectral projection at $1$ successively in the complementary corners, using nilpotence of the radical. For each block lift the two units joining diagonal $i$ to diagonal $1$ in the appropriate corners. Normalize one lift so their product in corner $1$ is the identity, which is possible modulo a nilpotent ideal. Their product in corner $i$ is an idempotent equal to the identity modulo that ideal, hence the identity there too. Products through position $1$ now give all matrix units.

Put $N=\ker P$. There is an exact sequence of simplicial spaces, compatible with the indicated powers,
$$
  0\longrightarrow\mathcal T\longrightarrow R
       \xrightarrow{\delta}E\xrightarrow{B} N\{-1\}
       \longrightarrow0.                                          \tag{3}
$$
Here $(\delta f)_i(p)=f_0(a_i p)-f_1(p a_i)$. The proof of the last two assertions of exactness occupies the next sections.

## 4. The marked derivative

Let $A$ be the groupoid algebra. Use all path functions as linear forms on the corresponding corners, extended by zero to other corners. For $\theta\in E$ define a bilinear form $\tau(a,b)$ on $A$ with
$$
 \tau(a_i,p)=\theta_i(p),\qquad \tau(e_u,p)=0,\qquad
 \tau(ab,c)=\tau(a,bc)+\tau(b,ca),                                 \tag{4}
$$
where $e_u$ is the constant path at $u$. Explicitly sum over occurrences of letters in the first argument. An occurrence $a_i$ in $r a_i t$ contributes $\theta_i(t b r)$ against $b$. An occurrence $a_i^{-1}$ in $r a_i^{-1}t$ contributes $-\theta_i(a_i^{-1} t b r a_i^{-1})$. These formulas are zero for incompatible paths and cancel on inverse pairs. They prove (4) and uniqueness. Set
$$
                          B\theta(w)=\tau(w,1).
$$
This is cyclic by (4). It is representative. For example take a finite-dimensional quotient $A\to D$ realizing all the $\theta_i$ at once. In the second variable $\tau$ factors through $D$. In the first variable the map $a\mapsto\tau(a,-)\in D^*$ is a derivation into the dual bimodule. The homomorphism to $D\ltimes D^*$ given by the quotient map and this derivation has finite-dimensional image. This proves the required finiteness. The formulas commute with label maps and give $B\delta=0$, since $\delta f$ yields $\tau(a,b)=f(ab)-f(ba)$.

In the sum for $B\theta(w^k)$ each occurrence in $w$ contributes $k$ copies with $k-1$ further turns around the loop inserted in the complement. This works also for an inverse step. Consequently
$$
                   B\Psi^k\theta=k^{-1}\Psi^k B\theta .             \tag{5}
$$
For fixed $w$, the expression $\Psi^m\theta$ in this calculation is an exponential polynomial in $m$ by finite dimensionality and invertibility. Thus every polynomial coefficient of $B\theta(w^m)$ is divisible by $m$. Section 3 gives $P B=0$.

We use the following elementary deformation. A finite quotient $r:A\to D$ with nonzero vertices is a two-by-two matrix algebra over its corner, since any one of the arrows and its inverse identify the two vertices. Choose a splitting as in §3 in one corner and copy it across via that arrow. It gives a semisimple projection $\pi$ preserving vertices. There is a polynomial family $r_z:A\to D[z]$ with
$$
    r_z(a_i)=\pi r(a_i)+z\big(r(a_i)-\pi r(a_i)\big),\quad
    r_z(e_u)=r(e_u).                                                \tag{6}
$$
The inverses are polynomials by the finite geometric series in the radical. All images of paths have a uniform degree bound since a product with at least the nilpotence index many positive-degree factors vanishes. Hence a coefficient of a path function built by applying a fixed linear form to $r_z$ is representative, by reducing modulo a sufficiently high power of $z$. Polynomial integration from zero to one below is just the rule $z^j\mapsto 1/(j+1)$.

For $f\in\mathcal T$ choose a quotient $r$ through which $f$ factors as a trace $\ell$. On paths off the diagonal take zero. Then
$$
  f(w)-P f(w)=\int_0^1\frac{d}{dz}\ell(r_z(w))\,dz=B\theta(w),\qquad
            \theta_i(p)=\int_0^1\ell(r'_z(a_i)r_z(p))\,dz .
$$
Here a prime differentiates the indicated **fixed argument**. The formula for inverse occurrences is exactly the derivative of the inverse. The value at zero is §3, and differentiation at a product proves the equality. This proves surjectivity in (3).

## 5. Integrating a zero cyclic sum

Suppose $B\theta=0$. Then $\tau$ of (4) is skew because $\tau(ab,1)=0$. It factors in the second variable through a finite quotient $r:A\to D$ realizing the $\theta_i$, hence in **both** variables through the same quotient. Write $\sigma$ for the resulting skew form on $D$. It satisfies (4) with arbitrary products in $D$ and vanishes on the vertex idempotents in the first position. We have to find a representative $h$ with
$$
                     \tau(a,b)=h(ab)-h(ba).                         \tag{7}
$$

On the semisimple subalgebra this holds. To verify it, let $d(x)=\sigma(x,-)$ there, restricted also in the second variable. This is a derivation with values in the dual. Choose $\sum_j u_j\otimes v_j$ with $\sum_j u_jv_j=1$ and $\sum_j x u_j\otimes v_j=\sum_j u_j\otimes v_j x$. In each matrix block take $\sum_i e_{i1}\otimes e_{1i}$. For $\lambda=\sum_j u_j d(v_j)$ the derivation rule gives $x\lambda-\lambda x=d(x)$, using the dual bimodule structure $(a\lambda b)(c)=\lambda(bca)$. Taking $-\lambda$ gives (7) for this restriction. Pull back along $r_0$.

For the difference between $r_0$ and $r_1$ we give the full primitive. Use the cut derivatives on paths
$$
 \partial_i(a_j)=[i=j]e_0\otimes e_1,\qquad
 \partial_i(a_j^{-1})=-[i=j]a_i^{-1}\otimes a_i^{-1},\qquad
 \partial_i(ab)=\partial_i(a)b+a\partial_i(b)
$$
with the outer bimodule actions. They vanish on constant paths. The two formulas respect inverse cancellation. Write $\sum b'\otimes b''=\partial_i b$, with the sign included in the sum. Put
$$
             h_z(b)=\sum_i\sum_{\partial_i b}
                  \sigma\big(r_z(b'),r'_z(a_i)r_z(b'')\big).          \tag{8}
$$
This is supported on loops, by the corner support in (4). Each polynomial coefficient is representative. Indeed the images of $\partial_i b$ under $r_z\otimes r_z$ are derivations with values in the outer bimodule. Work modulo $z^M$ with $M$ exceeding the degree bound for each of the two factors together and $r'_z(a_i)$. A square-zero extension by their direct sum then realizes all the required coefficients in finite dimension.

Use (4) on the first argument of $\sigma$. From the cuts in $b$ the difference $h_z(ab)-h_z(ba)$ receives
$$
 \begin{aligned}
 &\sum_i\sum_{\partial_i b}
 \big[\sigma(r_z(a)r_z(b'),r'_z(a_i)r_z(b''))
        -\sigma(r_z(b'),r'_z(a_i)r_z(b'')r_z(a))\big]\\
 &\hspace{18mm}=\sigma\big(r_z(a),r'_z(b)\big).
 \end{aligned}
$$
The cuts in $a$ give $-\sigma(r_z(b),r'_z(a))$. By skew symmetry the total is the derivative of $\sigma(r_z(a),r_z(b))$. Add $\int_0^1 h_z\,dz$ to the semisimple functional. This proves (7), hence $\theta=\delta h$. This finishes the proof of (3).

## 6. The homology calculation

Write $U=\delta R$. By §2 and the first short exact sequence in (3),
$$
 H_j(U)\cong H_{j-1}(\mathcal T)\quad (j\ge2),\qquad
 H_1(U)=0,\qquad H_0(U)=F.
$$
Indeed $H_0(\mathcal T)\to H_0(R)$ is the diagonal $F\to F^2$. Both faces of any degree-one function evaluate the same two constant loops. The second exact sequence and the vanishing for $E$ give
$$
 H_j(N)\cong H_{j-1}(U)\{1\}\quad (j\ge1),\qquad H_0(N)=0.
$$
Splitting off $\mathscr X$ by §3 yields (1) by induction. All comparisons commute with the power operations with precisely the twist (5).

For example $H_4(N)\simeq H_2(\mathscr X)\{1\}$. In testing the image of a trace cycle one must distinguish the kernel $N$ in (3) from the entire cyclic space. In particular a solution by unrestricted **based** coefficients from §2 does not suffice.

## 7. A different equation on a supplied input

There is a useful exact test avoiding a cyclicity constraint on the primitive itself. Suppose $f\in\mathscr X_n$ is a Moore cycle, $n>0$, considered in $R_n$ at both vertices. Let $h\in R_{n+1}$ be the based filling of §2. Then $\delta h$ is a Moore cycle in $E_{n+1}$ because its first face is $\delta f=0$. Use §2 once more to fill it by $t\in E_{n+2}$. The function $g=Bt\in N_{n+2}$ is a Moore cycle. Under the two connecting isomorphisms of §6 it maps to $f$, with the convention that the new face is first each time. Thus the original virtual trace equation has a solution if and only if $g$ bounds in $N$. Equivalently,
$$
            \text{there exists }y\in E_{n+3}
                 \text{ with } B(\partial y)=g .                    \tag{9}
$$
Use unnormalized chains for this last equation. Surjectivity in (3) gives both implications. Entries in $y$ are arbitrary finite-dimensional path coefficients. There is no cyclicity condition on them. The price is a sum over all cuts in the output and two extra degrees. A solution is finite, and can be verified by finite-dimensional word spans as in [FREE-GROUPS §5](FREE-GROUPS.md#5-characteristic-zero). This reformulation has no asserted bound for the required size of $y$.

## 8. A product and an explicit formula for the two shifts

Use the negative eigenspaces $\mathcal T^-,\mathscr X^-$ of $\iota$ and grade the complex by the number of labels $d=s+1$, so that the differential still deletes one label. Add a copy of $F$ at $d=0$ for the empty alphabet. The degree-one spaces are zero since there is just one edge. By (2) this keeps all the positive simplicial homology.

Record an element by its values on even words starting at $0$, extending it by zero on odd words. Now orientation is forced by the starting vertex. Cancellation deletes two adjacent equal labels. Rotating a word by one place **negates** its value. Conversely any such function that has a finite matrix realization on words gives an element of $\mathcal T^-$. For this converse, the span of functions obtained by left translations is finite dimensional and each generator acts on it as an involution by cancellation. Use the same involutions for both directions of the graph and take opposite readouts at the two vertices.

For functions on disjoint consecutive alphabets put
$$
          (f*g)(w)=f(w_{\rm first})\,g(w_{\rm second}),              \tag{10}
$$
where a subscript erases all labels of the other alphabet. This product is associative. It respects cancellation and the negative rotation rule. For matrix realizations let every letter act by the identity on the other factor and take tensor products. In particular it preserves $\mathscr X^-$. To see this last point directly for a character minus its interchange, double the spaces as in §2 and insert the grading operator $+1,-1$ in the trace. In (10) grade by the product of the two gradings. The letters are odd involutions for that grading, so restriction to the two summands on even words gives a difference of ordinary traces. Constants in degree zero act as scalars.

Deletion obeys the signed product rule by the ordering of the alphabets. The induced product on homology is graded commutative. Indeed an adjacent exchange on a Moore cycle acts by minus one. Pull back the function along the relabeling using three consecutive letters $i,j,i$ in place of $i,j$. Only the two deletions of $i$ contribute, with the same sign, proving the assertion. Products of Moore cycles are Moore cycles. The power operations in positive degrees respect (10). If a subword $u$ is odd, even powers of $u$ give zero by rotation through $u$, and odd powers are zero by definition. Thus powering before erasure introduces no new terms. Extend the operations to fix scalars in degree zero.

For letters $Y,X$ in this order let $m$ on an even word be the number of occurrences of $X$ in odd positions minus the number in even positions. This is the exponent of $XY^{-1}$ in the loop at $0$. Put
$$
                      b(w)=2m\,[m\text{ is even}].                   \tag{11}
$$
The value is zero on odd words. This lies in $N^-_1$. Indeed it has the required rotation sign and is a sum of the two sequences $m$ and $m(-1)^m$. These have two-dimensional unipotent and signed unipotent realizations, with zero projection under §3. It represents the generator of $H_1(N)$ of §6. Lift along $B$ by taking only the $X$ component, with value $2$ on $p$ when $Xp$ has even exponent, and zero otherwise. The inverse cut evaluates on the inverse traversal transported around the same loop, so the signed sum gives (11). Its boundary in $E_0$ is $2$ on the unique reduced path. This represents the image of $(1,-1)$ under $\delta$ in the quotient of $F^2$ by the diagonal. Thus $b$ has weight one in homology.

**Product theorem.** With homology graded by the number of letters and the empty-alphabet units included,
$$
                     H(\mathcal T^-)=H(\mathscr X^-)[b],
                  \qquad |b|=2.                                    \tag{12}
$$
Here polynomial means that multiplication by $b$ identifies the entire source with the positive-degree homology of $N^-$, shifted as displayed, with no kernel.

To prove this, take a Moore cycle $f\in\mathcal T^-_n$ with $n>0$. The construction of §7 works also for this cyclic input. Insert first $X$ and then $Y$. The defect $\delta h$ has only its $X$ component. At an old letter the sign of cyclic rotation is exactly the sign change between the two readouts, including when the parity test gives zero. At $X$ the defect on $p$ is twice $f$ on the word remaining after erasing $X$. Lift to $t$ by erasing $Y$, giving zero when the number of erased $Y$ letters is odd. This is the based filling of §2 on paths with opposite endpoints. We claim the following equality of functions,
$$
                              Bt=b*f.                               \tag{13}
$$

For a loop at $0$, consider an occurrence of $X$ after $r$ old letters and $j$ new letters, counting both $X,Y$ as new. Its sign in the marked derivative is $(-1)^{r+j}$. In the inverse case the two extra inverse steps disappear on erasure. The old word is read after a cyclic shift by $r$ letters, so the additional sign is $(-1)^r$. The net sign is $(-1)^j$, precisely its sign in computing $m$. If the old word is odd, both sides vanish. Otherwise the new word is even and the parity of $m$ equals that of the number of $Y$ letters. Summing proves (13).

By §6 the connecting isomorphism takes the class of (13) to the class of $f$. It follows that multiplication by $b$ is an isomorphism onto the indicated kernel in degrees at least four. Degree three of the kernel is zero and degree two was just checked on the unit. This proves (12) using the retraction of §3. It gives (1) with an explicit generator for every shifted summand.

The grading in (12) places the strong vanishing question on the strict side $d>2q$. A sufficient condition in characteristic zero at the first weight of failure is that this graded algebra have no power eigenvector of weight $q$ in degree $d>2q$. Multiplication by $b$ preserves $d-2q$. Thus suspension by (13) neither improves a degree inequality nor proves it. The assertion needed just for the conjecture concerns the specific stable image of [FREE-GROUPS §4](FREE-GROUPS.md#4-a-stable-injection-and-proof-of-2).

## 9. Checks and their scope

```sh
python -X utf8 -IB roadmap/path_cuts.py --engine ../RE2-alpha11
(cd lean && lake build BeilinsonSoule.PathCone BeilinsonSoule.PathTurns BeilinsonSoule.CyclicCuts)
```

The [arithmetic check](path_cuts.py) uses the [alpha.11 engine](ALPHA11.md). It starts with the algebra of words on $r$ generators truncated just before length $d$. It uses all pairings on positive lengths adding to $d$, imposing skew symmetry and (4). A commutator primitive in the same quotient gives zero there. Allowing length $d$ gives the following exact dimensions of the required spaces, all attained.

| $r$ | lengths $d$ | dimensions in order |
|---|---|---|
| 2 | 2 to 8 | 1, 4, 10, 24, 50, 108, 220 |
| 3 | 2 to 5 | 3, 16, 57, 192 |
| 4 | 2 to 4 | 6, 40, 186 |

The script also checks (8) on the spanning family, using the deformation multiplying each generator by $z$, with the denominator $d$ cleared. It rejects a sign error at every size. Independently it checks (13) on all $25+625+15625+390625$ even words of lengths two through eight on five letters, comparing coefficients of reduced cyclic words with the rotation sign. Of the words of length eight, $11256$ give nonzero values and $77952$ detect omission of the parity condition.

[PathCone](../lean/BeilinsonSoule/PathCone.lean) checks the linear realization after erasure, both kinds of faces, involutivity of the doubled edge maps and cancellation of consecutive equal labels. [PathTurns](../lean/BeilinsonSoule/PathTurns.lean) proves the scan formula for all lengths, with the negative rotation and odd-vanishing hypotheses explicit. [CyclicCuts](../lean/BeilinsonSoule/CyclicCuts.lean) proves the identity for the derivative in §5 for a skew form with the product rule and letters equipped with the two factors of their cut. It does not formalize the passage through finite quotients, polynomial integration, cyclic homology or the comparison with algebraic $K$-theory.
