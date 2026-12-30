# Two moving letters and the obstruction at the fixed faces

29 December 2026 · Research proof for review · [Regular families](REGULAR-PATCHES.md) · [Projective comparison](../campaign6/Comparison.md) · [Finite calculations](UNPAIRED-EXAMPLES.md)

This note takes up the reduction on pp. 20–23 of the supplied *Beilinson–Soulé with RE2* brief. It adds a common moving letter for the entire terminal chain, the exact remaining quotient, a two-letter theorem with a converse, and a restriction to generators. The [examples](UNPAIRED-EXAMPLES.md) include a fixed chain with twelve distinct elliptic five-list orbits and a nonzero four-boundary before projective identifications. It has a legal filling. The quotient for arbitrary inputs remains to be determined.

## 1. Statement

Let $X$ be a nonempty set on which a group $G$ acts. Put $C_j=\bigwedge^j\mathbb Q[X]$ and $P_j=(C_j)_G$. Use the augmented deletion differential $d$ starting with plus. Repetitions give zero, and coinvariants quotient by all differences of translates. Adjoin letters $g t_i$ indexed by $i\in\mathbb N$, $g\in G$, with action $h(g t_i)=(hg)t_i$. Take alternating coinvariants of lists on this larger set as well. A moving letter is specified by **both** its index and label. In the geometric application $X=\mathbb P^1(F)$, $G=\mathrm{PGL}_2(F)$.

Write $B=\ker(d:C_4\to C_3)$, $J M=\langle gm-m:g\in G,\ m\in M\rangle$ for a $G$-module $M$, $u=t_0$, $v=t_1$. Put $[c,u]$ for appending the letter to every summand of $c$ with its coefficient. Fix any group generating set $U\subset G$, which need not contain the inverses of its members. The allowed columns for the following result are just
$$
                 d[Q,g u,v]\qquad(Q\in X^4,\ g\in U\cup\{1\}).        \tag{1}
$$
Discard repeated $Q$. No other moving letters occur and the second label is always the identity.

**Theorem 1.** Suppose $c\in B$. The following conditions are equivalent.

1. $[c,u]$ bounds in the whole alternating labelled complex, allowing every six-list.
2. $[c,u]$ is a finite rational combination of (1).
3. $c\in J B$.
4. For some, equivalently every, $a\in C_5$ with $da=c$, the class of $a$ in $P_5$ belongs to $dP_6$.

The list $[c,u]$ is a cycle in coinvariants precisely when $c\in J C_4$. Consequently
$$
 D_G(X)=\frac{\ker(d:P_5\longrightarrow P_4)}{dP_6}
       \simeq \frac{B\cap J C_4}{J B}.                                  \tag{2}
$$
A proof of $B\cap J C_4=J B$ for the projective action would answer the degree-four question. In general it is essential that the differences in the denominator have **closed** arguments. Closing the sum of differences is exactly the weaker condition in the numerator.

**Proof.** The operation of prepending any point $p\in X$ satisfies
$d[p,w]=w-[p,dw]$, also when $p$ occurs in a summand. It contracts the augmented complex before passing to coinvariants. Thus $d:C_5\to B$ is onto, with kernel $dC_6$, and $d(J C_5)=J B$. This proves (2), and the equivalence of 3 and 4.

For 1 implies 4, evaluate every $g t_i$ at $g p$. This commutes with the group action, alternation and deletion. It is permissible for images to coincide. The evaluated class is represented by $[c,p]$, and $d[c,p]=c$ because $dc=0$. This proof of necessity does not require injectivity under a function field extension.

For sufficiency let $b\in B$. Then
$$
              d[b,z,w]=[b,w]-[b,z].                                  \tag{3}
$$
In coinvariants $[b,g u]=[g^{-1}b,u]$, so that
$$
       [(g^{-1}-1)b,u]=d\big([b,u,v]-[b,g u,v]\big).                    \tag{4}
$$
The differences on the left with $g\in U$ span $J B$. Indeed $(gh-1)b=(g-1)hb+(h-1)b$ and $(g-1)b=-(g^{-1}-1)gb$. The objects acted on remain closed. This proves 3 implies 2, and 2 implies 1 directly. Finally $d[c,u]=c$ proves the assertion on cycles. $\square$

The construction works without dividing by the order of the group. With $G=\mathrm{PGL}_2(F)$ one can take for $U$ translations, nonzero scalings and inversion. For instance when $c\ne0$ the map $z\mapsto(az+b)/(cz+d)$ is
$$
           \frac ac+\frac{bc-ad}{c^2}\frac1{z+d/c}.
$$
Each group element uses at most four factors. Alternatively if $g$ fixes or interchanges two marked points, work in their coordinates. Formula (4) only needs two columns for each four-list in the closed argument. The finite cost for a *given* witness in $J B$ does not bound the cost of finding such a witness.

## 2. A finite linear formulation

After dividing by alternation, remove the simultaneous action on lists involving $v$ by setting its label to the identity. Normalize lists involving only $u$ in the same manner. Suppose a combination of (1) has coefficients $a_g\in C_4$. Deleting a fixed point leaves two letters, so the coefficient on these rows is $d a_g$ separately for each $g$. Deleting the first or the second variable gives the two remaining row families. Thus a filling of $[c,u]$ by (1) is **exactly** a finite solution of
$$
           d a_g=0,\qquad \sum_g a_g=0,\qquad
                   -\sum_g g^{-1}a_g=c.                              \tag{5}
$$
There is no loss through an odd stabilizer in the mixed rows. A variable index is unique in each such word and its label determines the simultaneous transport.

For finite $U_0\subset U$ and a fixed set of four-lists, impose all three blocks, including every four-list introduced by $g^{-1}$. Failure of the resulting system separates that menu only. Success gives an explicit filling. This is a useful way to exploit the computation of closed four-lists **before** the last equation. Equivalently, choose a point $p$. On all fixed four-lists avoiding $p$, the elements
$$
                b_Q=d[p,Q]=Q-[p,dQ]
$$
(one order per unordered set) give a basis of $B$. Indeed the coordinate avoiding $p$ is private, and a closed chain supported only on words containing $p$ is zero by coning. In this basis (4) requires at most ten six-lists per coefficient. With $X$ infinite one may avoid a prescribed finite set of points in the choice of $p$.

There is also a dual formulation. An arbitrary alternating function $f$ on fixed four-lists annihilates all outputs of (5) exactly when $d^* f$ on five-lists is invariant under $G$. In fact invariance means the functional vanishes on $(g-1)dC_5=(g-1)B$ for each $g$. Such a functional vanishes on $B\cap J C_4$ precisely if it is the sum of a $G$-invariant function and a coboundary from three-lists. To see the converse direction, extend its restriction to $B$ from the image of $B$ in $P_4$ to all of $P_4$. Subtract that invariant extension and factor the result through $d:C_4\to C_3$. There are no regularity or boundedness assumptions.

## 3. From moving five-lists to one letter

Work now over $k=\overline{\mathbb Q}\subset F$. Take independent $t_i$ over $F$ and $\Omega=F(t_i\mid i\in\mathbb N)$. Use the paired five-lists of [the graph construction](FIVE-REGULAR.md), starting with $M$ signed summands. Each contains five different indices. More generally the argument works for a cycle of words with the same positive number $m$ of moving entries, no repeated index in a word, and all other entries in $X=\mathbb P^1(F)$. Pairing means cancellation already in the labelled complex, up to simultaneous projectivity over $F$ and alternation.

**Proposition 2.** From an initial cycle with $m=5$ one obtains a single chain $[c,u]$, where $u$ is a common fresh variable, $c\in B\cap J C_4$, and $|\operatorname{supp} c|\le120M$. The cost is at most $206M$ six-lists, each with at most four fixed entries. A further filling of this chain, if one exists at all in the labelled complex, can use just (1) with one additional fresh variable.

**Proof.** Order the variable indices increasingly, carrying the sign. Normalize the first moving label to the identity. For every surviving variable sublist in that normalization choose a point in $X$ avoiding all existing fixed entries in the finitely many occurrences. The first moving label determines the transport back to each original word. The choice is well defined even for different orders of the fixed entries.

Prepend the resulting point $p_W$ to each word $W$. In $[p_W,dW]$ the terms deleting a fixed point cancel globally. Their variable sublists are unchanged, and the face identifications use exactly the transport just specified. They cannot pair with a moving deletion, which has fewer variables. Hence, subtracting $d[p_W,W]$ in the sum leaves a cycle with $m-1$ moving entries and at most $m$ words per old word. At $m=5,4,3,2$ this uses at most $(1+5+20+60)M=86M$ six-lists and gives at most $120M$ terms.

Normalize the last remaining label in each summand to the identity and put it last. The result is $\sum_i[c_i,t_i]$. Fixed deletions give $dc_i=0$ separately in **free alternating** chains, since an identity moving label admits no nonidentity transport. Moving deletions give $\sum_i c_i\in J C_4$. Use (3) with a single unused $u$ for all $i$. Subtracting the boundaries of $-\sum_i[c_i,t_i,u]$ leaves $[\sum_i c_i,u]$, at cost at most $120M$. The last assertion is Theorem 1. $\square$

The proof shows why choices of a fixed fifth point can be used *formally* for the purpose of testing the obstruction. The primitive $[p,c]$ is never required to define a rational patch. For example, on an elliptic curve apply [degree descent](DEGREE-DESCENT.md) to its projected class. Subtracting an actual fixed six-boundary changes its free four-boundary by zero. Every change of fixed representatives by a projectivity is accounted for by (4) applied to their four-boundary. Consequently the class of a terminal input can be represented by $[d a',u]$ with a fixed **degree at most three** representative $a'$ of a cycle in $P_5$. All the mixed columns used for this transfer are of the form (1). The degree restriction on $a'$ does not extend to an arbitrary transport witness.

## 4. Realizing the formulas by triangles

In the [rational cover](RATIONAL-COVER.md) use the family of all purely transcendental fields over $k$ of degree at most three in the sense of transcendence degree, with Steinberg spaces $S$ on intersections. For an ordered four-list $Q=(a,b,c,z)$ put
$$
 R(Q)=\frac{(z,b)(c,a)}{(z,a)(c,b)},\quad
 s_Q=\delta R(Q),\quad L_Q=k(R(Q)),
 \qquad \delta f=[f]\wedge[1-f].
$$
Here $(a,b)$ denotes a two-by-two determinant of homogeneous columns. Brackets on functions mean their classes in $(\Omega^\times/k^\times)\otimes\mathbb Q$. Reordering changes $s_Q$ by the sign, and the sum over the signed four-faces of a five-list is zero, by the five-term identity. For a five-list $W$ let $P_W$ be the field of all its cross ratios and set
$$
                   A(W)=\sum_{Q<W}[W:Q] s_Q [P_W,L_Q].
$$
The signs are incidence numbers in the displayed order. This expression is alternating in $W$ and invariant under simultaneous projectivity. The central terms of its boundary vanish by five-term balance, and the leaf terms cancel on a paired cycle. Replacing a direct edge $s_Q[P_W,P_{W'}]$ by its two legs through $L_Q$ costs one triangle, since $R(Q)$ belongs to both fields.

For a six-list $Y$ with field of ratios $H_Y$, use
$$
       -\sum_{W<Y,\ Q<W}[Y:W][W:Q]s_Q [P_W,H_Y,L_Q].                   \tag{6}
$$
This has boundary $A(dY)$. Indeed the $[P_W,H_Y]$ sides vanish by five-term balance, and the $[H_Y,L_Q]$ sides by the two orders of deletion. The other sides have exactly the desired sign. The coefficient is a Steinberg symbol on the triple intersection by $L_Q\subset P_W\subset H_Y$. Repeated vertices of a triangle give zero. No patch on a seven-list is used.

For these arguments it matters that **every** mixed word considered has distinct variable indices and at most four fixed entries. With at most three fixed entries, normalize them and enough moving entries to $\infty,0,1$. Each remaining entry is an invertible linear fractional function of its own independent variable over the field of the other normalizing data. The normalized ratios are algebraically independent, and every cross ratio is a rational function in them over $k$. With exactly four fixed entries normalize three of them. The fourth becomes $c_0\in F$, and the remaining variables are independent over $F$. Either $c_0\in k$ or $c_0$ is transcendental over $k$. This proves pure transcendence for each field in (6) and its faces, with at most three free parameters. In contrast, the primitive in condition 4 may have nonrational field, and (6) has not been applied to that primitive.

Under [the rational comparison](RATIONAL-COVER.md#4-why-three-variables-suffice-in-degree-four) the last obstruction is exact also for the star of the terminal cycle. Its class corresponds first to the projective class of $[c,u]$ over $\Omega$. This class is the image of the class of $a$ from Theorem 1, since $d[a,u]=[c,u]-a$ in the unrestricted projective complex. The map on the fixed class is injective, for example by specializing finitely many variables of a proposed projective boundary, avoiding the finitely many poles, collisions and zero determinants. This use of specialization is separate from the formal evaluation in Theorem 1. Thus (1) suffices even if the given solution was an unrelated family of rational triangles. This last assertion uses the comparison on paper.

Nothing here asserts that the finite-prime reduction for a [regular family](REGULAR-PATCHES.md) can be applied directly to these mixed triangles. For $F=k(E)$ an elliptic function field and $c_0$ nonconstant, a regular patch containing $c_0$ would contain $F$ and hence could not be rational. The two reductions allow different choices of representatives.

## 5. Joint moves and avoidance

Suppose $b_i\in B$, $\sum_i b_i=0$ in the fixed frame. For individually moving $u_i$ take a partition $I=A\sqcup D$, choose two independent fresh variables $v,w$, and put $r=\sum_{i\in A} b_i$. Then
$$
 \sum_i[b_i,u_i]=d\left(
  -\sum_{i\in A}[b_i,u_i,v]-\sum_{i\in D}[b_i,u_i,w]-[r,v,w]\right).     \tag{7}
$$
This follows at once from (3). It also explains when a single hub suffices. The two-hub version allows the columns at different summands to be prescribed in advance. If a connected graph of hubs is allowed, send each load to its assigned hub and then towards a root along a spanning tree. The signed coefficient on an edge is the sum of the closed loads in the corresponding subtree. The residue at the root is the total load. Every pair of adjacent hub letters must have different indices. No independence of all the original $u_i$ is required.

For $b_i=\pm d\alpha_i$ formula (7) includes the case of two opposite fixed five-lists from p. 23 of the brief. More generally it only asks that their **four-boundaries** cancel. Theorem 1 goes further by allowing cancellation modulo $J B$. It is enough to find a fixed six-boundary relation in the projective quotient even if none of its fixed fields can be used as a patch.

There is an avoidance move independent of whether the cycle vanishes. Given a fixed five-list $\alpha$ we have
$$
                         d\alpha=d[p,d\alpha]                           \tag{8}
$$
in free chains. If $G=\mathrm{PGL}_2(F)$ and $F$ is infinite, one can replace $\alpha$ this way avoiding any finite set of forbidden five-list orbits, with all new entries distinct within each list. For each of the five retained quadruples and each ordered target, three retained points determine the only possible projectivity. Its preimage of the remaining specified target point excludes at most one $p$. Also exclude the entries of $\alpha$. The identity is useful for changing a window. It does not show that the new orbits are admissible, or give a decreasing order.

## 6. Different fixed points and an interface condition

One sufficient condition for the two-letter solution does not require the group of all transports to have a finite orbit. Suppose
$
     c=\sum_i(g_i-1)w_i,\qquad z_i=d w_i,\qquad
                   \sum_i(g_i-1)z_i=0.
$
Partition the indices into parts $I_j$. For each part suppose its transports preserve a rational zero-chain $p_j$ of augmentation one. One point or the uniform average over a finite orbit suffices. Put $e_j=\sum_{i\in I_j}(g_i-1)z_i$. Then
$
                      c\equiv\sum_j p_j\wedge e_j\pmod{JB}.           \tag{9}
$
In fact $w_i-d[p_j,w_i]=p_j\wedge z_i$ for $i\in I_j$, and $d[p_j,w_i]$ is closed. Invariance gives the formula. Thus zero defect at each part suffices.

On a rooted tree of the parts, for each nonroot $j$ put $r_j=\sum e_l$ over the subtree at $j$ and write $\pi(j)$ for its parent. The sum in (9) is
$
                 \sum_{j\ne\mathrm{root}}(p_j-p_{\pi(j)})\wedge r_j .
$
This follows by subtracting child sums and using $\sum e_j=0$. Each summand is closed. Suppose $p_{\pi(j)}=h p_j$ for some $h$ fixing $r_j$ and preserving a zero-chain $p_*$ of augmentation one. Then the summand is $(1-h)((p_j-p_*)\wedge r_j)$ with closed argument. If $h$ interchanges the two chosen chains, use their average for $p_*$. More generally split $r_j$ as a finite sum of closed arguments and apply this condition to each, with different $h$ and $p_*$. These formulas require an actual equality on each indicated argument before taking coinvariants.

A further useful case is an interface carried by an unordered fixed quadruple. Suppose $h$ interchanges two anchor points and realizes an even permutation of that quadruple. Then its alternating four-boundary is invariant, so this boundary can be used as $r_j$ or as any one of its pieces. For the anchors 0 and infinity, the involution $z\mapsto a/z$ does this on each list $(x,a/x,y,a/y)$ of distinct nonzero finite points.

[MovingSeams](../lean/BeilinsonSoule/MovingSeams.lean) treats the individual and summed corrections, finite weighted averages from the invariance condition, and the two sufficient interface tests on actual chains. The formula for summing over an arbitrary rooted tree is on paper.

## 7. Formal scope and provenance

The [brief](UNPAIRED-EXAMPLES.md#5-reproducibility) suggested the one-word replacement and the two-term bypass. For the argument on arbitrary spaces we used the finite-chain viewpoint of [the subdivision proof in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/Topology/BarycentricSubdivision/Boundary.lean), compared [elementary expansions in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/312.md), and separated the transport witness and its verification as in [zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4).

Run from the root with the pinned Lean environment.

~~~sh
cd lean
lake build BeilinsonSoule.MovingStar BeilinsonSoule.MovingSeams
~~~

[MovingFaces](../lean/BeilinsonSoule/MovingFaces.lean) treats the signed deletions, (7) for five-boundaries with rational weights, and (8). [MovingStar](../lean/BeilinsonSoule/MovingStar.lean) proves the boundary identity of (6), including its balance error, in arbitrary additive coordinates. [MovingChains](../lean/BeilinsonSoule/MovingChains.lean), [MovingTransport](../lean/BeilinsonSoule/MovingTransport.lean) and [MovingNaturality](../lean/BeilinsonSoule/MovingNaturality.lean) construct the free complex, the exactness and transport identities and the quotient test. [MovingLabels](../lean/BeilinsonSoule/MovingLabels.lean) proves necessity by evaluation and sufficiency with two letters. [MovingAlternation](../lean/BeilinsonSoule/MovingAlternation.lean), [MovingCriterion](../lean/BeilinsonSoule/MovingCriterion.lean), [MovingGenerators](../lean/BeilinsonSoule/MovingGenerators.lean) and [MovingTerminal](../lean/BeilinsonSoule/MovingTerminal.lean) include all adjacent swaps, arbitrary generators and arbitrary terminal cycles closed modulo alternation. In the last theorem use $T$ equal to the sum of the four-list alternation and fixed translation submodules. The formalized equivalence does not assume either side. It also does not prove that either side holds for projectivities. Field geometry, initial pairing choices and the comparison with motivic groups remain on paper.
