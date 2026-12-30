# Identifying the logarithm coefficients

Research proof for review · 29 December 2026 · [Diagonal normalization](DIAGONAL-LOGS.md) · [Period](LOG-PERIODS.md)

Keep the notation and hypotheses of the diagonal normalization. Put $T=E(\overline{\mathbb Q})$, $H=\operatorname{Hom}(\overline{\mathbb Q}^{\times},\mathbb Q)$, and $D_v=1-T_v$ with $T_v g(p)=g(p-v)$. All general domains below contain a nonempty Zariski open. We need no regularity of the values of any cochain.

**Theorem.** There is an odd function $U:T\to H$ such that, after changing $b_{ij}$ by terms constant in $p$, the logarithm coefficients in [the general triangle formula](INTERCHANGE.md#4-forgetting-the-auxiliary-position) are
$$
 \beta_{i|jk}(p)=U(p-i-j)+U(p-j)-U(p-i-k)-U(p-k).                 \tag{1}
$$
This is evaluation of [the pointwise period](LOG-PERIODS.md#1-the-period-on-a-four-list). With the distinguished entry first and the other scalar labels in reciprocal coordinates, two minus signs cancel. One moves the distinguished entry past three entries, the other inverts the argument of a homomorphism.

## 1. Integrating a difference equation on an open

Let $B(p,y)$ take values in a rational vector space for general $(p,y)\in T^2$, and suppose
$$
              D_z B(p,y)=D_y B(p,z)                              \tag{2}
$$
for general $p,y,z$. Then, on an open of pairs,
$$
              B(p,y)=g(p)-g(p-y)+c(y).                           \tag{3}
$$
We will also use this assertion with auxiliary parameters. The open of pairs can be chosen jointly with those parameters, though the functions need not vary regularly.

View $B$ as an edge integral from $p$ to $p-y$ with direction $y$. Restrict to pairs for which the equation holds on a dense open in $z$. Restrict the directions too so (2) with either direction fixed holds on an open of base points and other directions, and so it holds for a general split $y=u+(y-u)$ at general base points. These are open conditions by taking coefficients in the free variables or using openness of a projection from a product. For general $u,v$ the sum
$$
         B(p,u)+B(p-u,v)-B(p,u+v)
$$
is independent of the general base point $p$. Applying $D_z$ gives zero by (2), and $p,p-z$ are independent. Require also this property on a general split of each retained direction. This last condition is achieved on a nonempty open by the invertible change $(u,v)\mapsto(u,u+v)$.

We show that the integral is zero on every finite rational relation with zero endpoint boundary and zero net count of each direction. Clear denominators and traverse negative edges in reverse, retaining their prescribed directions and multiplying their values by $-1$. The resulting balanced finite graph decomposes into closed walks. Each walk can be translated to a general common base without changing its integral. For an original edge this is (2) with a fresh translating direction $z$, and the terms involving $B(\cdot,z)$ telescope on the walk. The translating direction for a given walk can be chosen to put its initial vertex at the common base, since there are only finitely many restrictions on that base. Concatenate the walks there.

Choose one general split for each distinct direction used, reusing it for every occurrence. Replace each edge by the corresponding two edges, reversing the path for a negative occurrence. The difference of integrals cancels by the zero direction counts and the base independence just proved. Choose these splits before the common base is fixed. Each pair of distinct new directions can be made admissible for (2) at general bases, both within each split and across different splits. Directed steps now commute by (2). For reversed steps use the same square based at a translated vertex. Only finitely many intermediate translates of the common base are needed in reordering the word, so the common base can be chosen to permit all of them. Opposite traversals of the same direction cancel. This proves the claimed zero integral.

Consequently $B$ factors linearly through the map from the free rational space on the retained edges to the direct sum of the free spaces on vertices and directions sending
$$
          (p,y)\longmapsto ([p]-[p-y],[y]).
$$
Extend the resulting linear map to the full direct sum. This is (3). The proof only shrank the original domain by open projection and finite intersections before testing arbitrary finite words. The choices depending on a word change no domain. This proves the assertion with parameters as well.

## 2. Two integrations and a sign projection

Write $i=x+u,j=x+v,k=x+w$ and abbreviate $B_{uv}(p)=b_{ij}(p)$. By (6) of [the transition calculation](INTERCHANGE.md#3-the-edge-coefficients) and §1,
$$
       B_{uv}=D_v g_u+c_{uv},\qquad B_{uv}(x+u+v-p)=B_{uv}(p).    \tag{4}
$$
Take $g_{-u}(-p)=-g_u(p)$ by averaging, and make all further choices with the corresponding odd sign. The reflection in (4) gives
$$
       g_u(p)+g_u(x+u-p)\quad\text{constant in }p,                 \tag{5}
$$
since $D_v$ of this expression vanishes for general $p,v$.

The zero total coefficient says that $B_{uv}-B_{vu}$ sums to zero over the three cyclic pairs. Choosing a general base index yields functions $t_u$ with
$$
       D_v g_u-D_u g_v=t_u-t_v-c_{uv}+c_{vu}.                     \tag{6}
$$
Apply $D_w$ and sum cyclically. The left side vanishes by commuting differences and the constants disappear. Fix a general $w=w_0$. The result reads
$$
 D_{v-w_0}(t_u-t_{w_0})=D_{u-w_0}(t_v-t_{w_0}),
$$
after cancelling a common translation and a sign. Apply §1 to the function indexed by $u-w_0$. We obtain
$$
 t_u-t_v=(T_u-T_v)P+d_u-d_v
$$
for a single function $P$ and constants $d_u$ in the base variable. Indeed $D_{u-w_0}G-D_{v-w_0}G=(T_u-T_v)(-T_{-w_0}G)$. We may take $P$ odd since the left side is odd under simultaneous inversion. Hence $F_u=g_u-P$ satisfies
$$
          D_v F_u-D_u F_v=K(u,v)                                  \tag{7}
$$
with $K$ constant in the base variable. It is skew and $K(-u,-v)=-K(u,v)$.

It is important that (7) alone does not say $K=0$. Replace $F_u$ by
$$
                 \widehat F_u=(F_u-T_u F_{-u})/2.
$$
Since $T_u D_{-u}=-D_u$, (7) gives
$$
 D_v\widehat F_u=D_u F_v+\tfrac12(K(u,v)-K(-u,v)).
$$
Thus the change in each $D_v F_u$ is constant in $p$. The skew difference of the new family is $-(K(-u,v)+K(u,-v))/2=0$. Apply §1 again to obtain $\widehat F_u=D_u V+e_u$, with $V$ odd after averaging. Substituting into (4) gives, up to constants in $p$,
$$
 B_{uv}=D_v(M+T_u N),\qquad M=P+V,\quad N=-V.                    \tag{8}
$$

## 3. Recovering a single odd function

The reflection in (4) also holds for the right side of (8) since the discarded constants are unchanged. By the argument for (5),
$$
 (M+T_u N)(p)+(M+T_u N)(x+u-p)
       =(M-T_xN)(p)-(M-T_xN)(p-x-u)
$$
is constant in $p$ for general $u$. This uses the oddness of $M,N$ and $2x=0$. It follows that $D_v(M-T_xN)$ is constant in $p$ for general $v$. Thus (8) becomes
$$
              B_{uv}=D_v(T_x+T_u)N
$$
up to constants. Put $U=-N$. Then the right side is
$$
    U(p-i-j)+U(p-j)-U(p-i-x)-U(p-x).
$$
Subtracting the expression for $k$ proves (1). Extend $U$ oddly on any missing arguments, taking zero on fixed points of inversion.

All omitted constants can be absorbed into the pair terms $N_{ij}$ of the general triangle formula, since the changes to $\beta_{i|jk}$ have the form $c_{ij}-c_{ik}$. In the anchored formula they cancel from transitions. Consequently, subtracting a functional of the actual pointwise period leaves zero $b$ coefficients after choosing the integration constants. The $\alpha$ coefficients at the auxiliary anchor and the alternating defect in the lifts still require attention.
