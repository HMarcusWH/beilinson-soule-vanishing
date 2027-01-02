# Why arbitrary embeddings do not suffice

There are clean primitive triples in every degree $d\ge 2$ for every integer $c\ge2$ if one allows arbitrary split and scaled embeddings. The class survives all stages of a natural block tower. In degree four at $c=5$ the construction gives a single integral circuit. Its two maps are **not** the pair prescribed in [FullCircuits](../FullCircuits.lean). This example tests the logic of a proposed argument. It does not contradict Beilinson–Soulé.

## Groups and the nonzero class

Let $V$ be the even sign changes on $d$ coordinates, $G=\mathbb Z^d\rtimes V$ and $H_m=G^m\rtimes S_m$. The transition $H_m\to H_{m+1}$ appends an identity block. Put $D=\operatorname{diag}(c,1,\ldots,1)$. Take $J:G\to H_2$ as the first block and $L:G\to H_2$ as the second block precomposed with $(v,e)\mapsto(Dv,e)$. This is a homomorphism since $D$ commutes with $V$. Both maps are injective and their images meet trivially.

For commuting translations $u_1,\ldots,u_d$ write $P(u)$ for the alternating sum of all permutations of the increments. We use successive right-invariant increments $x_i x_{i-1}^{-1}$, so deleting an intermediate vertex replaces consecutive increments $u,v$ by $vu$. Commutativity cancels the internal faces in transposition pairs. The two end faces cancel by cyclic rotation. Take $z=2P(e_1,\ldots,e_d)$ on the standard basis.

Let $p(h)$ be the translation vector of $h^{-1}$ in the $m$ blocks. On a homogeneous tuple take the sum over blocks of the determinants of the $d$ vectors $p(h_i)-p(h_0)$ projected to that block. This is invariant under common right translation because the resulting affine transformation permutes the blocks and preserves volume on each one. The alternating face sum vanishes by the affine determinant identity, obtained by expanding in a repeated column of ones. This cocycle pairs with the image of $z$ by $2(-1)^d d!$ in every $H_m$. Thus the class survives at all stages. The same test applies to the inclusion at any later rank.

## Explicit primitive witness

Let $S_i(u,v)$ mean the signed shuffle in which the $i$th step is replaced by the two-step word $u,v$ in that order. All remaining steps are singletons. Use the sign of the permutation of the $d+1$ ordered positions times $(-1)^{i-1}$ for one-based $i$. Deletions coalescing steps from different slots cancel in pairs. A deletion of a singleton at the first or last position cancels with the opposite end by rotation. The remaining deletions give

$$
\partial S_i(u,v)=P_i(u)+P_i(v)-P_i(u+v).
$$

For the three maps to $G^2$, put $\ell_i=(e_i,0)$ and $r_i=(0,e_i)$. Split each diagonal step $\ell_i+r_i$ in turn using $-2S_i(\ell_i,r_i)$, branching on the previous choices. The resulting boundary is $\Delta_\#z$ minus twice the sum of all $P$ with one of $\ell_i,r_i$ chosen at each position. The two constant choices give the required axis terms.

For each mixed word choose one left slot $i$ and one right slot $j$. Flip signs $i,j$ in the first factor alone. This is an element $g$ of $G^2$ changing just the selected step $u=\ell_i$ to $-u$. Inserting $g$ at each cut with alternating signs, conjugating the later increments by $g$, gives a prism $R$ with $\partial R=P_i(-u)-P_i(u)$. Consequently

$$
\partial\big(S_i(u,u)+S_i(-u,2u)-R\big)=2P_i(u).
$$

Add these terms for every mixed word to complete $a$. The subdivision $-u,2u$ keeps the three partial sums distinct, even in the unnormalized bar model. Every other coordinate moves in at most one step. The prism changes the sign component once, which keeps its two halves disjoint.

## Second witness

Telescope $-2S_1(ke_1,e_1)$ from $k=1$ through $c-1$ in the first block. Its boundary is $J_\#D_\#z-cJ_\#z$. Add the conjugation prism for the block exchange on $J_\#D_\#z$ to obtain $b$ with

$$
\partial b=L_\#z-cJ_\#z.
$$

All these tuples have distinct entries. In the prism, the permutation component distinguishes the two halves. The two image subgroups separate all cycle edges in both orders.

## Exact circuit check

[control.py](control.py) constructs every ordered term and collects all face coefficients. It builds the simultaneous matrix with disjoint row blocks for $\partial z$, $\Delta z-i_1z-i_2z-\partial a$ and $Lz-cJz-\partial b$. For any other solution on the same slots divide each unknown by its nonzero known coefficient. The resulting equations have coefficient sum zero. Every two-slot row forces equality of the two new unknowns, so contract all these equalities and repeat.

| $d,c$ | Support $z,a,b$ | Equations | Variables after round 1 | Variables after round 2 |
|---|---|---:|---:|---:|
| $3,2$ | 6, 372, 36 | 945 | 7 | 1 |
| $4,2$ | 24, 4,260, 180 | 12,144 | 15 | 1 |
| $4,3$ | 24, 4,260, 240 | 12,312 | 15 | 1 |
| $4,5$ | 24, 4,260, 360 | 12,648 | 15 | 1 |

A single scalar remains, establishing the circuit property in these cases. No general minimality claim is needed. The last case has the scalar $7-2=5$ of the degree-four stable test at representative rank seven. The abstract groups and maps differ.

For that example the three primitive graphs have 48, 912 and 384 edges, respectively. The two image graphs have 24 edges each. Every graph has one component, with translation rank four. To compute the rank, the code traverses the finite sign and permutation image of a set of loop generators. For every transition from one representative to another it multiplies by the inverse of the arrival representative. These translations generate the kernel by telescoping along a word, including inverse edges. Their rational rank is computed by integer elimination.

[check_control.py](check_control.py) constructs the full minor from the successful contractions. The independent RE2 checker verifies a nonzero minor of size 4,643 modulo a prime and the rational kernel vector. The native solver also computes rank 14 on the remaining 336 by 15 system. The check rejects a duplicated minor row. See the [run record](../../../checks/2027-01-01-transport/README.md).
