# Normalizing the reflection at a fixed origin

29 December 2026 · Research proof for review · [Reflection](REFLECTION.md) · [Low lines](CUBIC-ROWS.md#2-low-lines) · [Projective circles](CIRCLE.md)

The point of the calculation is that a degree-two cross-ratio contributes three directions with four entries each. Repartitioning those entries can lead to different degree-two pencils. We show that the full signed consistency on these splittings follows from a single family of five-line relations. This uses all points, including torsion points. The resulting correction also puts a functional on all cubic rows in a simple form.

## 1. Statement

Use $F=k(X)$ for an elliptic curve over $k=\overline{\mathbb Q}$, with origin fixed. Write $T=X(k)$, $\sigma(x)=-x$ and $A=F^\times/(F^\sigma)^\times$. For a function $f$ write $\arg f$ for its class in $A$. Use the four- and five-point orders, deletion $d$ and the odd translation quotient of [REFLECTION](REFLECTION.md). In formulas with an actual quadruple $Q$, let $f$ denote its normalized last coordinate after sending the first three to $0,\infty,1$. For any odd $\psi:A\to\mathbb Q$ write
$$
 M_\psi(Q)=\psi(\arg f)-\psi(\arg(1-f))+\psi(\arg((1-f)/f)).
$$
If the ordered zero, pole and one fibres are $D_1,D_2,D_3$, this is the cyclic sum of $\psi$ on the three directions with divisors $D_i-D_j$.

Take a rational functional $L$ on the projected five-lists, zero on six-boundaries and on lists of degree at most two. We will also use a choice zero on all two-face switch lists $E_s$ of [REFLECTION §3](REFLECTION.md#3-the-edge-as-two-maps-of-degree-two). For testing the elliptic map one may make these choices by [CUBIC-CIRCUITS §§3–4](CUBIC-CIRCUITS.md#3-every-edge-circuit-is-filled). Indeed compose a rational functional on the target with the projected comparison on cycles. These vanishings agree on intersections since a cycle made up of low lists and edges has zero value there. Extend linearly from cycles plus this span. The elementary result below is independent of the comparison once such an $L$ is given.

Define on actual quadruples
$$
 R(Q)=\tfrac12L[0,\infty,1,f,f\circ\sigma],\qquad V=R-M_\psi.
$$
Write $G(P)$ for the unique fibre containing the point $m$ on a cubic pencil $P$ of sum $m$. Let $B(G_0,G_1,G_2,G_3)$ be the five-list of the four constant values in this order followed by the pencil function. Repetitions give zero.

**Theorem.** There is an odd $\psi$ for which $V$ is zero on every quadruple of degree at most two. If $L$ also vanishes on the edges, the same choice can be extended in length six so that, on *every* cubic row,
$$
            V(G_1,G_2,G_3)=L B(G(P),G_1,G_2,G_3).                     \tag{1}
$$
In particular $V$ vanishes there whenever the point $m$ occurs. The value in (1) is independent of the normalization on directions once these vanishings hold. No generic exclusions or extra conditions on $L$ are used for these statements.

The right hand side for rows with none of the three fibres through $m$ is the part still to control. Every $B$ can be put in (1) by translating the curve. If $a$ is a point in the first fibre, solve $2t=a-m$ and translate the labels by $t$. Then $a+t=m+3t$. This observation concerns the five-list. The cochain $R$ itself uses a chosen origin.

## 2. Solving a difference equation

We prove the algebraic assertion for **any abelian group** $T$. For $g:T\to\mathbb Q$ set $\Delta_x g(t)=g(t+x)-g(t-x)$. For a family $(g_x)$ put
$$
            (\partial g)_{xy}=\Delta_y g_x-\Delta_x g_y.
$$

**Lemma.** Suppose $J_{xy}:T\to\mathbb Q$ are odd in the function argument and
$$
             \Delta_u J_{xy}=\Delta_y J_{xu}-\Delta_x J_{yu}
                       \quad(x,y,u\in T).                              \tag{2}
$$
There are functions $g_x$ with $\partial g=J$.

**Proof.** Call a shift a period if it fixes all functions $J_{xy}$. Subtracting a gradient preserves (2) by commutation of differences. We first make any finitely many $2u$ into periods by subtracting gradients, without requiring the intermediate functions to be odd. Work with the current $J$ and its period subgroup $P$.

If $a=2u$ has infinite order modulo $P$, solve $\Delta_u b_x=J_{xu}$ with $P$-invariant $b_x$. On each $a$-orbit in $T/P$ choose one initial value and use
$$
                   b_x(t+a)-b_x(t)=J_{xu}(t+u)
$$
in both directions. By (2), $\Delta_u(J-\partial b)_{xy}=0$, which gives the new period. Equivalently, on finitely supported vectors of the quotient the difference $[t]\mapsto [t+a]-[t]$ is injective, so dualizing solves the equation on all functions.

If $na\in P$ for some positive integer $n$, put
$$
                   b^{(i)}_x(t)=-\sum_{j=0}^{i-1}J_{xu}(t+ja+u).
$$
By (2), $\partial b^{(i)}$ is $J$ minus its translate by $ia$. Subtract the gradient of $n^{-1}\sum_{i=0}^{n-1} b^{(i)}$. The result is the orbit average, with period $a$. Both constructions retain all previous periods.

Given a finite family of desired equalities, include $2t$ for each argument $t$ in them. Now $J-\partial g$ agrees at $t$ and $-t$. Taking the odd part in $t$ amounts to taking the even part of $g_x$. This solves the finite family. For the simultaneous solution take the row vectors for $\partial$ in the free rational space on ordered pairs $(x,t)$. Every finite relation between them holds on the right hand sides by what was just proved. Extend the resulting functional on their span to the whole space and evaluate on basis vectors. This proves the lemma.

## 3. Four marked directions

Let $H(x,y,z)$ be odd in each variable and symmetric in the last two. Write
$$
 F_H(x,y,z,w)=H(x,y,w-z)-H(x,z,w-y)+H(x,w,z-y).
$$
Assume
$$
 F_H(x,y,z,w)-F_H(y,x,z,w)+F_H(z,x,y,w)-F_H(w,x,y,z)=0.              \tag{3}
$$
Then one can write
$$
           H(x,y,z)=S(x,y,z)+g_x(y+z)-g_x(y-z),                      \tag{4}
$$
where $S$ is totally symmetric and odd in each variable. The $g_x(t)$ can be chosen odd in $x$ and even in $t$.

Indeed set $J_{xy}(t)=H(x,y,t)-H(y,x,t)$. Adding (3) at $w$ and $-w$ gives exactly (2) with $u=z,t=w$. Apply §2. Make $g$ even in the function argument, as in that proof. Project also to its odd part in the label. This retains the identity by taking its part odd in both labels. The difference in (4) is now symmetric in the last two slots and has skew part in the first two slots equal to $J$. Thus $S$ has all the claimed symmetries.

If $H(x,y+a,z+a)=H(x,y,z)$ whenever $2a=0$, then the same holds for $S$ by (4). In particular $S$ is unchanged on adding two-torsion to **any two** places. Associate the four entries
$$
             (x+y+z,\ x-y-z,\ -x+y-z,\ -x-y+z).                       \tag{5}
$$
They have sum zero. When $T$ admits division by two, every $(a,b,c,d)$ of sum zero arises by choosing halves $x$ of $a+b$ and $y$ of $a+c$, then $z=a-x-y$. The different choices are covered by the two-torsion invariance. The three adjacent transpositions in (5) arise from $(x,-z,-y),(y,x,z),(x,z,y)$. Hence $S$ is a well-defined function of the unordered four entries, odd under simultaneous negation. An opposite pair gives value zero since one of $x,y,z$ then has order dividing two.

For $r=y+z$, $s=y-z$ the two terms in (4) following $S$ are $g_x(r)-g_x(s)$. They therefore disappear in a cyclic sum over three pair coordinates. This is the entire correction needed in degree two.

## 4. Realizing the data on low lines

Return to $T=X(k)$. A fibre of a degree-two system of sum $2x$ is
$$
                         A_x(r)=[x+r]+[x-r].
$$
Write $v(A,B,C)$ for $R$ on the ordered row of three such fibres. It is alternating. By [the circle identity](REFLECTION.md#2-a-circle-identity-at-a-variable-centre), $R(dL_0)=L(L_0)$ whenever four points of $L_0$ are on a projective circle for $\sigma$. If $L_0$ has four constants followed by the degree-two map, this value is zero by hypothesis. Thus $v$ is a cocycle on fibres for alternating deletion. More explicitly take the average $D$ of the doubled points $2[u]$ with $2u=2x$, and put
$$
       \ell_{2x}(A,B)=v(D,A,B),\qquad
       v(A,B,C)=\ell_{2x}(B,C)-\ell_{2x}(A,C)+\ell_{2x}(A,B).
$$
The average means the average of the values. Set
$$
                 H(x,y,z)=\ell_{2x}\big(A_x(y+z),A_x(y-z)\big).
$$
This has the half-invariance of §3 by inspection. It is symmetric in $y,z$ since $A_x$ is even. A sign change in either $y$ or $z$ interchanges the fibres, and changing all signs acts by $-1$ on $R$ by inversion. This gives all the parities.

Use the [normalized stable bundle](CUBIC-ROWS.md#2-low-lines). Index a low line by the negative of its degree-zero class so the contact of lines $a,b$ is $a+b$. The row on four lines $a,b,c,d$, in the order of the partitions pairing $d$ with $a,b,c$, has three fibres
$$
        ([a+d]+[b+c],\ [b+d]+[a+c],\ [c+d]+[a+b]).
$$
These are the zeros of the respective products of determinants on the pairs of lines. They have sum $a+b+c+d$. Coincident lines give a repeated fibre, interpreted by alternation.

Choose any $x_1,\ldots,x_4\in T$, take $2e=\sum x_i$, and use the five low lines
$$
                    e-2x_1,\ e-2x_2,\ e-2x_3,\ e-2x_4,\ e.
$$
The first four have sum zero. Their degree-two map is invariant under $\sigma$, hence they are on a circle. Consequently $R$ of the boundary is zero, since $L$ kills lists of low degree. The face omitting $e$ gives zero by repetition in $R$ itself. After omitting $i$ let $j,k,l$ be the surviving indices in order. The other four lines have sum $2x_i$. The three fibre coordinates $r$ at $x_i$ are
$$
                -x_j+x_k+x_l,\quad x_j-x_k+x_l,\quad x_j+x_k-x_l.
$$
Thus the three terms of $v$ give exactly $F_H(x_i,x_j,x_k,x_l)$. If lines coincide the equality still follows by the equal-fibre convention and cancellation of identical deletions. This proves (3), with no choice of compatible halves required.

## 5. The length of a direction

For $f$ of positive degree $d$ with zeros $A_0$ and poles $B_0$, start with
$$
                         D=A_0+\sigma B_0 .
$$
Here addition means union with multiplicities. This divisor has degree $2d$ and sum zero. Delete all pairs $[u]+[-u]$, including doubles at fixed points. Call the remainder the reduced divisor and its size the length. Constants have empty remainder.

The remainder is unique and completely classifies $\arg f$. In fact $D-\operatorname{div}f=B_0+\sigma B_0$ is pulled back from the quotient line. Divisors pulled back from the line are exactly those with equal coefficients on each free orbit and even coefficients at each fixed point. Two effective divisors differ by such a pullback exactly when they have the same remainder, by comparing coefficients. A difference of function divisors that is pulled back comes from degree zero on the line. All degree-zero divisors on the line are principal, so the ratio of the two functions is invariant up to a constant, itself invariant. This proves both implications. Keeping parity at the four branch points is necessary.

Conversely every reduced divisor of even size $2d$ and sum zero occurs. Split off $d$ of its entries as $A_0$ and write the other half as $\sigma B_0$. These two divisors $A_0,B_0$ have equal sum and equal degree, hence they are linearly equivalent. They are disjoint by reduction. Their ratio realizes the direction. Inversion in $A$ negates the point labels of the remainder.

For length four use the value $S$ of §3 on the four entries and at length zero put zero. There is no reduced length two. This defines an odd $\psi_4$, taken zero at greater length for now. Formula (5) with $r=y+z,s=y-z$ is precisely
$$
                       A_x(r)+\sigma A_x(s).
$$
When there is cancellation the entries have an opposite pair, so §3 gives zero as required. Thus (4) and cyclic cancellation give $R=M_{\psi_4}$ on all degree-two quadruples. Both are zero on constants.

## 6. Cubic partitions

Suppose now that $L$ vanishes also on the switch lists. Let $v'=R-M_{\psi_4}$. It retains the circle identity $v'(dL_0)=L(L_0)$ on a list with four points on a circle. Indeed $M_\psi$ is alternating, and this alternating sum is zero for every odd $\psi$, as in [CIRCLE §1](CIRCLE.md#1-two-exact-statements). One can see it directly after moving four points to the fixed field. The moments on each triple of those points with the fifth are cyclic sums of the three differences of their direction labels as seen from the fifth, with the same overall sign. Each pair cancels on the four triples and the all-fixed face gives zero.

For a reduced divisor $D$ of length six make any split $D=A_0+\sigma B_0$ into two parts of length three. With $m$ the common sum of $A_0,B_0$, these are two disjoint fibres determining a cubic pencil $P$. Neither contains $m$, since its other two points would sum to zero. Set $C=G(P)=U+[m]$ with $U$ a pair of sum zero. Define
$$
                       \psi_6(D)=v'(A_0,B_0,C).                        \tag{6}
$$
This is independent of the partition. Exchange one entry $a$ of $A_0$ with one entry $-b$ of $\sigma B_0$. The new fibres differ from the original three by the switch in the slots $a,b,m$ with shift $-a-b$. The third becomes $U+[m-a-b]$, which is the distinguished fibre of the new pencil. Equal entries exchanged leave the split unchanged. Otherwise the five-list $E_s$ of the switch has four points on a circle for $\sigma$, since one of its low rows has fibre sum zero. Apply the circle identity for $v'$ to its full boundary. The three low rows vanish for $v'$ by §5 and $L(E_s)=0$. This gives equality of the two values in (6). Single exchanges connect all partitions using labelled slots, including in the presence of multiplicities. Swapping the two fibres replaces $D$ by $\sigma D$ and reverses the sign. Thus (6) defines an odd function on directions of length six.

Extend $\psi_4$ by (6) and use zero on all remaining lengths. If one cubic fibre contains $m$, call it $C$. The direction of $A_0/B_0$ in divisor notation has length six. Each of the other directions has length at most four since $C$ contains an opposite pair. Thus $V=R-M_\psi$ is zero on this triple. For any other cubic triple apply the circle identity to $B(G(P),G_1,G_2,G_3)$. Every face but the first gives zero, proving (1).

In particular, changing the functional on cubic rows used to extend a functional on cycles can still change (1). Its independence from the angular choices for *fixed* $L$ should not be read as a vanishing statement.

## 7. Verification

The algebraic symmetrization is proved with arbitrary abelian group and rational values in [AnglePeriod](../lean/BeilinsonSoule/AnglePeriod.lean), [AngleCochain](../lean/BeilinsonSoule/AngleCochain.lean) and [AngleFour](../lean/BeilinsonSoule/AngleFour.lean). In particular `Angle.primitive4` starts with (3), the parities, the last transposition, the half-invariance and an arbitrary section of doubling. It constructs a function on four entries, proves the adjacent transpositions, negation and cancellation on the sum-zero locus, and proves the equality of cyclic sums. Its proof includes the infinite interpolation in §2. The elliptic realization of (3), the length classification, the passage through cubic pencils and the projective comparison are mathematical arguments outside those Lean files.

Use [alpha.11](ALPHA11.md#4-replay) as follows, with the last invocation optional.

~~~sh
(cd lean && lake build BeilinsonSoule.AngleFour)
python -X utf8 -IB roadmap/angle_normal.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/angle_normal.py --engine ../RE2-alpha11 --solver PATH --lean PATH --out ../alpha11-angles
~~~

The [test](angle_normal.py) also checks (3) directly on seven finite groups. It uses just the parity and last transposition in choosing variables. The columns on the symmetric and difference sides of (4) are kept separately before taking the joint rank.

| Cyclic factors | Variables | Symmetric | Differences | Joint | Relations (3) |
|---|---:|---:|---:|---:|---:|
| 7 | 18 | 10 | 9 | 16 | 2 |
| 11 | 75 | 35 | 25 | 55 | 20 |
| 12 | 75 | 35 | 25 | 55 | 20 |
| 3, 3 | 40 | 20 | 16 | 32 | 8 |
| 4, 4 | 126 | 56 | 36 | 86 | 40 |
| 2, 6 | 40 | 20 | 16 | 32 | 8 |
| 15 | 196 | 84 | 49 | 126 | 70 |

The joint and last ranks add to the number of variables. A reversed sign is detected in each system. The check of (5) covers 729, 54, 2,048 and 2,916 image tuples with 1, 4, 16 and 16 lifts each. These are counts of the images of (5), since finite groups of even order need not admit division by two.

The native all-cutoffs sweep uses the integer product of streams, with $(db)_0=b_0$ and $(db)_n=b_n-b_{\lfloor n/2\rfloor}$ for $n>0$. Along $0,1,2,4,8,\ldots$ its inverse gives the successive partial sums in the positive direction of §2. Another copy with negative increments supplies the negative direction. This tests that scalar recursion, not the global interpolation. The formal producer and independent checker certify the filtered inverse and give a separator modulo two when the diagonal is replaced by two. They reject changed lag coefficients when replaying the proofs.
