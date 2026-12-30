# Interchange of logarithmic transitions

Research proof for review · 29 December 2026 · [Localized formula](LOCAL-LOGS.md) · [Lean comparison](../lean/BeilinsonSoule/Interchange.lean)

Work with $x$ of order two and the notation of the localized formula. The hypotheses here are those before the diagonal relation. We prove that the lifts in that formula can be chosen with
$$
      W^i_{rs}(y)-W^i_r(y/s)-W^i_s(y)=a^i(r,s),                    \tag{1}
$$
where $a^i$ is an alternating biadditive function of two multiplicative arguments. In particular the homomorphism in $y$ on the right can be removed. The scalar term $a^i$ is kept.

## 1. The extension and the geometric rectangle

Fix a general position $i$. Use $H=\operatorname{Hom}(k^\times,\mathbb Q)$, an additive rational vector space. In (1) of [the preceding result](LOCAL-LOGS.md) take $W^i_1=0$ and write $h(r,s)$ for the homomorphism part of its defect. This does not change transitions between distinct labels. Associating three arguments in two ways and noting that dilation changes a logarithm only by a constant gives
$$
 h(r,s)+h(rs,t)=h(s,t)+h(r,st).
$$
Hence the following is a central extension of the abelian multiplicative group,
$$
        (r,\alpha)*(s,\gamma)=(rs,\alpha+\gamma-h(r,s)).
$$

Put $j=x+y$ and
$$
  X_y(p)=\frac{A-B}{C-B}=\frac{R_{ij}(p)}{R_{ij}(p)-1}.
$$
Here $A,B,C$ are the interpolated reciprocal labels at $x,i,j$, with infinity at the distinguished origin and pole sum $p$. This nonconstant rational function is invariant under $p\mapsto i+y-p$. For two pole sums $p,p'$ take the first-slot transition between $A,A'$ at fixed $B,C$. Its scalar ratio is $X_y(p)/X_y(p')$. Write $e_y(p,p')\in H$ for the coefficient at centre $B$ of the residual in (2) of [the localized formula](LOCAL-LOGS.md). It is independent of the affine normalization of $B,C$, since a simultaneous translation moves the centres and a dilation leaves their homomorphisms unchanged.

In the extension put
$$
 F(p,y,z)=\left(\frac{X_y(p)}{X_y(p-z)},\ e_y(p,p-z)\right).
$$
Composition of transitions gives
$$
 F(p,y,z+u)=F(p,y,z)*F(p-z,y,u).                                  \tag{2}
$$
Indeed consecutive first-slot differences of $f$ add, and the lift at $B$ contributes precisely $-h$ to the composite coefficient. The lift at $C$ contributes no logarithm at $B$.

There is also a symmetry
$$
                      F(p,y,z)=F(p,z,y).                          \tag{3}
$$
To see it take positions $i,j=x+y,k_0=x+z$ and the transfer with pole sums $p$ and $q=i+y+z-p$. In the first edge, $q$ is equivalent to $p-z$ by the involution of $X_y$ and in the second to $p-y$ by that of $X_z$. The ratio $(A-B)/(A'-B)$ is common to both edges. At the label $B$ of $i$, the third edge has no logarithmic term. Equality of the remaining coefficients follows from the transfer with its opposite edge signs. The localized formula is essential here because it precludes a stray centre $B$ on the third edge.

## 2. Interchange

Expand $F(p,y+v,z+u)$ by (2) and (3), first splitting the second argument and then the third. Reverse this order in another expansion. With
$$
 P=F(p,y,z),\quad Q=F(p-z,y,u),\quad
 R=F(p-y,v,z),\quad S=F(p-y-z,v,u)
$$
the equality reads
$$
         (P*Q)*(R*S)=(P*R)*(Q*S).
$$
By associativity and cancellation $Q*R=R*Q$. [The Lean theorem](../lean/BeilinsonSoule/Interchange.lean) checks precisely this step using only the six named subdivision equations and the cocycle identity.

These identities occur simultaneously on a nonempty open in $p,y,z,u,v$. Each individual transition and symmetry used for the subdivision is pulled back along a surjective linear change to its free parameters. For general $p,y,z$ the first coordinate of $Q$ varies nontrivially with $u$, and by (3) the first coordinate of $R$ varies nontrivially with $v$. Thus the pairs of first coordinates cover a nonempty open in $(k^\times)^2$. It follows that $h(r,s)-h(s,r)$ vanishes there. The difference is biadditive, by the cocycle identity. It vanishes identically since every element of $k^\times$ is a quotient of two points in any fixed cofinite subset. Apply this first in the second input and then in the first.

The extension is now abelian and splits. For example tensor the extension of abelian groups with $\mathbb Q$, extend the identity on the kernel $H$ to a linear retraction, and compose with the map to the rationalization. If $(r,t_r)$ is a splitting, then $t_{rs}=t_r+t_s-h(r,s)$. Add the homomorphism $t_r(y)$ to $W^i_r(y)$. This kills $h$ and affects only constants and the designated centre in the localized formula. The remaining constant is an ordinary rational 2-cocycle. Subtract its alternating part, one half the commutator. What remains is a symmetric cocycle, removed by the same splitting argument using constants in the lifts. Make the choices odd under $i\mapsto-i$. This proves (1).

## 3. The edge coefficients

Use $\chi(u)$ for applying a homomorphism to a multiplicative argument. Since the lift defects are now constant, the logarithm coefficients in (2) of [the localized formula](LOCAL-LOGS.md) add under composition of transitions. At $A$ the coefficient depends only on the first ratio, since an intermediate transition starting at a different label has no such centre. At $A'$ the sign is opposite. At $B$ it is a difference of values, by choosing a reference first ratio, and at $C$ it is the negative of that on the reversed edge. Use affine equivariance of these coefficients and the two choices of pole sum. Thus the four terms are
$$
 \alpha_{ij}(p)(z+A)-\alpha_{ij}(p')(z+A')
 +[b_{ij}(p)-b_{ij}(p')]\,(z+B)-[b_{ji}(p)-b_{ji}(p')]\,(z+C),       \tag{4}
$$
where $\alpha,b$ take values in $H$. Both are invariant under the companion involution. Take $\alpha_{ji}=-\alpha_{ij}$ and both families odd under simultaneous inversion of positions and pole sum. The choice of $b_{ij}$ permits an arbitrary constant in $p$. At $A$ the transfer on a triangle gives
$$
                  \alpha_{ij}(p)+\alpha_{jk}(p)+\alpha_{ki}(p)=0. \tag{5}
$$
At $B$, as in (3), writing $b^i_y(p)=b_{i,x+y}(p)$ and $D_z f(p)=f(p)-f(p-z)$ gives
$$
      D_z b^i_y(p)=D_y b^i_z(p),\qquad b^i_y(i+y-p)=b^i_y(p).     \tag{6}
$$

There is a useful symmetry up to terms independent of $p$. For a general triangle of arms $i,j,k$, put
$$
                 \beta_{i|jk}(p)=b_{ij}(p)-b_{ik}(p).             \tag{7}
$$
Then $\beta_{i|jk}(p)=\beta_{i|jk}(i+j+k-p)$ by (6). Compare the same coefficient after taking $i$ as distinguished and $0$ as the first arm, translating by $-i$ to restore the origin. We claim
$$
 \beta_{i|jk}(p)-\beta_{-i|j-i,k-i}(p-2i)
          \quad\text{is independent of }p                         \tag{8}
$$
on the general domain. Indeed put $y=j-x,z=k-x$. Oddness and the reflection of (6) turn the left side into the difference at $y,z$ of
$$
                     b^i_y(p)+b^i_{i-y}(p-y).
$$
Applying $D_w$ for general $w$ to this sum gives $b^i_w(p)-b^i_w(p-i)$, independent of $y$, by (6) twice. Thus the difference is constant for general $p$, since $p,p-w$ are independent. This use of a general $w$ avoids any need to evaluate the functions at the potentially exceptional index $i$. All equalities are on Zariski opens, and the same proofs allow intersections with the finitely many transformed opens.

## 4. Forgetting the auxiliary position

We record an exact formula that uses no assumption on $a^i$. Define $U_i(A,B)=W^i_{A-B}(B)$. By (1),
$$
 L_i(A,A';B)(z)=U_i(z+A,z+B)-U_i(z+A',z+B)
                    -a^i((A-B)/(A'-B),A'-B).
$$
For $f_{ij}(A,B,C)$ subtract
$$
 U_i(A,B)-U_j(A,C)
       +\alpha_{ij}(p)(A)+b_{ij}(p)(B)-b_{ji}(p)(C).             \tag{9}
$$
By (4), the remaining change under $A\to A'$ is invariant under translating all four scalars, wherever defined. Hence the remainder is a function $N_{ij}(B,C)$ plus a translation-invariant function of all three labels. One can choose a reference admissible ratio and take the change from that ratio at a general simultaneous translation where neither first label vanishes. This change is well defined, and subtracting it leaves a value independent of the first label, even when the reference label would be zero before translation. Take $N_{ji}(C,B)=-N_{ij}(B,C)$ by averaging.

For general $i,j,k,p$, take reciprocal labels $Y_i,Y_j,Y_k$ on the three positions, realized by the pole sum $p$. Let $f_{ijk}$ denote evaluation on these three arms with the origin distinguished. Use the boundary on the four arms $x,i,j,k$ to express it as the cyclic sum of the three evaluations with anchor $x$, whose label is obtained by the same interpolant. In (9) the $U_i$ terms cancel, as does the label at $x$ by (5). Thus
$$
 f_{ijk}(Y)=
       \sum_{\rm cyc} N_{ij}(Y_i,Y_j)
       +\sum_{\rm cyc} \beta_{i|jk}(p)(Y_i)
       +P_{ijk}(Y),                                                \tag{10}
$$
where $P$ is invariant under common translation. More precisely the difference formula obtained from (10) holds between any two allowed translates for which the anchor value is also nonzero. We can and do restrict to the common open where both interpolants give admissible extensions. The error $P$ could still change under a common dilation. The next issue is whether the logarithm coefficients of (10) can be normalized to have sum zero in $H$.
