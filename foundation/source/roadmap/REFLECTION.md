# A formula using the reflection of the omitted pair

29 December 2026 · Research proof for review · [Switch map](CUBIC-CIRCUITS.md#5-the-map-on-complete-triples) · [Circle homotopy](SIX.md#7-a-limitation-of-the-circle-condition) · [Numerical projection](POINT-SUMS.md)

Let $X/k$ be elliptic over $k=\overline{\mathbb Q}$ and put $F=k(X)$. Write $C_j$ for rational alternating projective lists of length $j+1$, modulo the projective group and constant lists, then modulo translations and with odd inversion. Use $d$ for alternating deletion, beginning with positive sign. In degree four take values in $C_4/d C_5$ unless otherwise indicated. Write $T$ for a cubic row, that is, the class of a projective quadruple, with three ordered fibres.

We give a formula for the map of [CUBIC-CIRCUITS §5](CUBIC-CIRCUITS.md#5-the-map-on-complete-triples) on the remaining inputs of [COMPANION-DEFECT §6](COMPANION-DEFECT.md#6-removing-the-exceptions). This part can be used without the proposed reductions to those inputs. The formula concerns cycles of lists. Its interpretation in $K$-theory requires the comparisons used for that map.

## 1. Statement

Let $s=(U_1,U_2,U_3;m,n)$ be an oriented switch, with $p_i$ the sum of the two points in $U_i$, so $m+n=\sum_i p_i$. Write $P_b$ for the pencil at the end $b=m,n$, with ordered fibres
$$
          G_i^b=U_i+[b-p_i].
$$
Every finite input below uses a common extra fibre $G_*^b$ per pencil, disjoint from the indicated fibres. Choose these equivariantly with a finite average if needed. The index $b$ in this notation always refers to a particular pencil, not just its sum. Write $f^b_{jk}$ for the rational function having zero, pole and one fibres $G_j^b,G_k^b,G_*^b$, respectively. For $p\in X(k)$ put $\sigma_p(x)=p-x$ and
$$
            R_p(f)=\tfrac12[0,\infty,1,f,f\circ\sigma_p].
$$
Use zero on repetitions. In a cyclic sum take $(i,j,k)=(1,2,3),(2,3,1),(3,1,2)$. Define
$$
     J(s)=\sum_{\rm cyc}\big(R_{p_i}(f^m_{jk})-R_{p_i}(f^n_{jk})\big).       \tag{1}
$$
In the marked complex let $\rho$ take the six signed marked pairs of fibres, let $\delta$ be the difference of the two complete triples, and let $r$ retain the three pair sums and two end sums as a signed chain. The maps use the same translations and sign as in [PAIR-COMPLEX](PAIR-COMPLEX.md).

**Theorem.** For $h\in\ker\rho$, $J(h)$ is a cycle. If in addition $rh=0$, a projective representative of $\Phi(\delta h)$ equals
$$
                                  -\tfrac13 J(h)                          \tag{2}
$$
modulo six-boundaries. In particular its class is independent of the extra fibres. The proof gives the correction when $rh\ne0$ as well.

The new cycle has only one kind of term. Each consists of three fixed constants, a cubic function determined on a marked row, and its reflection in the sum of the **omitted** pair. This sum is not determined by the row. The problem of showing that (1) has zero value remains.

A separate [normalization of the reflection functional](ANGLE-NORMAL.md) compares all three splittings of the four-entry directions and gives a dual formula when the reflection centre is fixed.

When choosing extra fibres, use the action of translations and inversion on the finitely many orbits of pencils involved. The stabilizer is finite since translations fixing the sum are killed by three. Avoid the support of all the terms transported to a representative and average over its stabilizer. This procedure gives equivariant finite rational combinations of total coefficient one. We use linearity in that choice throughout.

## 2. A circle identity at a variable centre

Apply $R_p$ to a quadruple by normalizing its first three entries to $0,\infty,1$. This defines an alternating map before projecting the source by translations or inversion. Indeed the even Klein four group preserves the normalized value, and the remaining permutations are induced by permuting the first three entries. Their normalizing maps commute with the involution. Constant quadruples give zero. Applying a translation or inversion simultaneously to the reflection and tuple gives the corresponding sign in the target. For example translation by $t$ carries $p$ to $p+2t$. In particular the operation is defined on a **flag** with specified centre. Projecting the tuple alone in the source would be incorrect.

Call a projective circle for $\sigma_p$ a projective image of the line over the fixed field $F^{\sigma_p}$. If four entries of a five-list $L$ are on such a circle, then
$$
                                  L= R_p(d L).                           \tag{3}
$$
Use the actual faces on the right before the signed projection. Move the four entries to the fixed field, make them the first four, and append the reflection of the last entry. In the boundary of this six-list the first four terms are twice the right hand side. The two remaining terms sum to $-2L$ since reflection acts by $-1$ after projection. This also proves (3) for fixed or repeated entries. It is the chain version of [SIX §7](SIX.md#7-a-limitation-of-the-circle-condition).

We record the differential. For an actual rational function $g$ put
$$
          N_p(g)=g/(g\circ\sigma_p),\qquad
          [g]_p=[0,\infty,1,N_p(g)].
$$
This notation uses a quotient by the reflected function. It is unrelated to the subspace $N$ of simultaneous kernels. For a quadruple with normalized entry $f$ one has
$$
   d R_p(f)=[0,\infty,1,f]
      -\tfrac12\big([f]_p-[1-f]_p+[(1-f)/f]_p\big).                    \tag{4}
$$
Normalize the first three faces of the five-list after first interchanging the first two slots in both the source and the row convention. Their last coordinates are $N_p(f/(1-f)),N_p(1/(1-f)),N_p(1/f)$ in that order with $\infty,0,1$ as frame. The two interchanges contribute cancelling signs. Inverting the last coordinate negates the row. The remaining two terms give the first row in (4).

Here is a direct cycle check, independent of (3). The first term in (4) cancels in $J(h)$ by $\rho h=0$, since it is determined on the retained row. The symbols for $1-f$ and $(1-f)/f$ are determined by the marked rows $(U_i,U_k;P_b)$ and $(U_i,U_j;P_b)$, respectively. Their divisors are $G_*^b-G_k^b$ and $G_*^b-G_j^b$. Scalars in $k^\times$ have no effect. Thus the cyclic sums of these terms also cancel by marked closure. The symbols $[f^b_{jk}]_{p_i}$ agree at the two ends of each individual switch. Indeed
$$
 \operatorname{div}(f^m_{jk}/f^n_{jk})=
       [m-p_j]+[n-p_k]-[m-p_k]-[n-p_j].
$$
The positive and negative divisors are two different fibres of the full degree-two pencil of sum $p_i$. Their quotient is invariant under $\sigma_{p_i}$, including the case of double points. This proves the claimed cancellation as functions, with no possible constant of sign $-1$.

## 3. The edge as two maps of degree two

For an index $i$ and any $a$ let
$$
                          D_i(a)=[a]+[p_i-a].
$$
Write $L_i$ for the projective row of degree two with ordered fibres
$$
                 U_i,\quad D_i(n-p_j),\quad D_i(m-p_j),               \tag{5}
$$
using cyclic order. The three are distinct since the sums $p_i$ are distinct, $m\ne n$, and the fibres on each end are disjoint. The same row with the other choice $k$ instead of $j$ has the opposite sign, since it exchanges the two last fibres.

Set $p=p_1,q=p_2,r'=p_3,u=p+q-m,v=p+q-n$. Take the two functions $A,B$ of degree two specified by
$$
 \begin{array}{c|ccc}
        &0&\infty&1\\ \hline
   A &[v]+[n-q]&[u]+[m-q]&U_1\\
   B &[v]+[n-p]&[u]+[m-p]&U_2 .
 \end{array}
$$
Each row of this table consists of distinct fibres of the full pencil of its sum. Take the five-list $E_s=[0,\infty,1,A,B]$. We claim that its actual differential, including the low faces, is
$$
                   d E_s=T_m-T_n+L_1+L_2+L_3,                         \tag{6}
$$
where $T_b$ is the ordered cubic triple at $b$.

In fact the first face, reordered evenly as $[1,\infty,B,A]$, has normalized function $(A-1)/(B-1)$. The zero and pole divisors are $G_1^m,G_2^m$. They are disjoint by assumption. To see the cancellation count, the two poles of $A$ and $B$ have just the common point $u$ counted once in their greatest common subdivisor, since $p\ne q$. The two functions also agree at $v=m-r'$, where both are zero. Thus their ratio after subtracting one takes value one at $v$. The fibre must be $G_3^m$ since the first two fibres determine the pencil. The second face gives $T_n$ by inverting $A,B$. The last three faces in order with their signs have normalized functions $B/A,B,A$ with signs $+,-,+$. The zero and pole divisors of $B/A$ are $D_3(n-p),D_3(m-p)$. Its one divisor is $U_3$. Indeed the coincidence divisor of $A,B$ has degree four. In $(A-1)/(B-1)$ one subtracts the common pole $u$ from it to obtain the one divisor, and in $B/A$ one subtracts both $u$ and $v$. These divisor calculations hold with multiplicities. This proves (6).

In particular $E_s$ is a two-face lift in the sense of [CUBIC-CIRCUITS §1](CUBIC-CIRCUITS.md#1-a-two-face-list-is-a-switch). Each of the three low faces lies on a circle for its own reflection, since a degree-two function with fibre sum $p_i$ is fixed by $\sigma_{p_i}$. Formula (3) therefore applies to the **same** list $E_s$ for any of the three choices of centre.

## 4. Summing the terms

For each end let $B_b$ be the four constants in the order $*,1,2,3$ followed by the pencil function. Thus
$$
     d B_b=T_b-\sum_{\rm cyc}[\infty,0,1,f^b_{jk}].
$$
Indeed the triple of remaining constants after deleting $i$ is ordered cyclically as $j,k,*$. A representative of the map on $h$ is the sum with its coefficients of
$$
                                  B_m-B_n-E_s .                        \tag{7}
$$
Its projected boundary vanishes by (6) and marked closure. The definition of $\Phi$ uses precisely this cone on each pencil. The edge choices do not affect its value, by [the edge circuit calculation](CUBIC-CIRCUITS.md#3-every-edge-circuit-is-filled).

Apply (3) to all three terms of (7), with the same $p_i$, and sum over the three choices of $i$. The copies of $T_m,T_n$ cancel before taking any quotient on rows. For the deletion terms of $B_b$ which retain $U_i$, both the function and the reflection are determined on that retained marked pair. They cancel in the full sum on $h$. More explicitly the two centres from a retained pair $j,k$ contribute the sum $R_{p_j}+R_{p_k}$ on the ordered deletion row. This is compatible with the row sign. The only other contribution from these deletions is $-J(h)$.

To evaluate the low terms, for each index $j$ and centre $p_i$ choose $D_j^*$ of sum $p_j$ by averaging the doubled points $2[x]$ for $2x=p_j$. On fibres $Y,Z$ of the degree-two pencil of this sum put
$$
                  H_{ij}(Y,Z)=R_{p_i}(D_j^*,Y,Z),
$$
where the arguments of $R$ here denote ordered fibres. For four such fibres the five-list with their four constants and this degree-two function is zero in $C_4$, since its own reflection fixes the list. Apply (3) with centre $p_i$ to this zero class, using the actual faces and dropping the constant face. This proves
$$
          R_{p_i}(Y,Z,W)=H_{ij}(Z,W)-H_{ij}(Y,W)+H_{ij}(Y,Z).          \tag{8}
$$
If $i=j$, $R_{p_i}(L_j)$ is already zero by repetition. Otherwise use (5) with $p_i$ as the subtracted label, multiplying by $\epsilon_{ji}=+1$ for $i$ next after $j$ cyclically and $-1$ otherwise. The last two terms of (8) now involve $U_j$ and one of the pairs $D_j(b-p_i)$. Their signed difference cancels on $h$ by marked closure. In detail the ordered retained pair $(j,i)$ contributes with the cyclic sign when $i$ follows $j$. Reversing this order reverses the sign and supplies the other ordered summand. Together they are an alternating cochain on the two retained entries.

The contribution still to be subtracted from $-J(h)$ is thus the value on $rh$ of the chain
$$
     \mathcal L(p_1,p_2,p_3;m,n)
          =\sum_{j\ne i}\epsilon_{ji}
             H_{ij}\big(D_j(n-p_i),D_j(m-p_i)\big).                   \tag{9}
$$
This has precisely the signed translation, inversion, permutation and end-reversal conventions of $r$. In particular the computation gives
$$
                  3\sum_h(B_m-B_n-E_s)=-J(h)-\mathcal L(rh)
                             \quad \text{in } C_4/d C_5,             \tag{10}
$$
where $\sum_h$ denotes the weighted sum on $h$. This proves (2). The explicit five-lists in (9) have two nonconstant entries, each of degree two. Neither their individual cycles nor their vanishing are required.

## 5. A test on triangles of end parameters

Fix an ordered pair $V,W$ of residual divisors of sums $q,r'$. For every admissible $b$ the two completed fibres determine one pencil. Use the extra fibre fixed on that pencil and denote its function $f^b_{VW}$ by $f_b$. Form the skew array
$$
     A_{VW}(b,c)=R_{b+c-q-r'}(f_b)-R_{b+c-q-r'}(f_c).
$$
Reversing the two residual divisors negates the array as well. The contribution to $J$ at this pair is exactly $A_{VW}(m,n)$. Its arguments can be any vertices of the array, without requiring the third residual pair to be admissible for the edge. For a finite set of vertices we choose all necessary extra fibres compatibly.

Each marked row condition is a zero sum of coefficients incident to a vertex. To see this in the signed quotient fix a representative *unordered* pair $V,W$, order it, and average the signed graph over its finite stabilizer, with a sign if the two entries are exchanged. The marked row at this representative is then an ordinary boundary at the vertex $b$. Thus at each representative the skew array is being evaluated on a graph cycle. Cone the cycle at one extra admissible vertex $v$. One can equivalently use
$$
                A_{VW}(m,n)+A_{VW}(n,v)+A_{VW}(v,m)                 \tag{11}
$$
on the old edges, summing with their old coefficients. This follows by cancellation at each old vertex and works for any common choice of $v$ within that representative. Values of $v$ with the required pencil exist since only finitely many parameters are excluded.

The class to be tested is the **sum** of (11) in (2). The individual expressions (11) need not be cycles. In particular (4) retains the auxiliary-fibre terms. A proposed contraction which pairs only the first two fibres of each function has to account for those terms too.

## 6. Proof scope and replay

[Reflection.lean](../lean/BeilinsonSoule/Reflection.lean) checks the three-centre sum, (10) in an arbitrary abelian group, and the cancellation from (4). Clear denominators in the input and encode negative coefficients by end reversal. The hypotheses keep the one-centre identities, the single-row differential, the equal opposite contributions and the evaluations of the marked boundary explicit. The realization by elliptic functions, the circle homotopy and the motivic comparison are outside this Lean file.

Use the [release checkout](ALPHA11.md#4-replay) and the project Python pins.

~~~sh
python -X utf8 -IB roadmap/reflection.py --engine ../RE2-alpha11
~~~

The [finite check](reflection.py) takes the [five-pencil control](MIXED-LIFTS.md) and a second cube using $y-595x$ over the specified residue field, with the same four marks and the same additional point. It checks the identities of ordered cross ratios on all five faces of the edge, including the inversions, at 14 test points. It checks the reflected differential and equality of the paired quotients using 13 points and the fourteenth for normalization. Each of the 32 pentad sums is zero in both arrays. Changing one sign is detected in each block. After verifying opposite occurrences on the actual pairs and ends, one has 80 distinct switches on each side.

The two cubes have identical numerical labels but different pairs. On the combined 160 columns the 320 marked rows have rank 130. The 12,480 evaluated rows have rank 130, also rank 130 when stacked with the marked rows. The numerical labels alone have rank 80. Stacking them with either system gives rank 145, leaving 15 directions. RE2 checks these ranks over the rationals. Sampled function values here are labels for rational incidence matrices. No functional equality in characteristic zero is inferred from sampled values.
