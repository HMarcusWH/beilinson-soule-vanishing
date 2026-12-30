# A second use of the diagonal relation

Research proof for review · 29 December 2026 · [Identifying the period](IDENTIFY-PERIOD.md) · [First diagonal argument](DIAGONAL-LOGS.md)

Keep the hypotheses and notation of the preceding calculations. The coefficient module for the functional is $\mathbb Q$. In the initial coordinates all scalar labels are finite and pairwise distinct. Reciprocal labels are taken with the distinguished scalar at infinity and are defined up to simultaneous scaling.

**Theorem.** For any alternating functional $f$ on simple lists respecting translation of positions, odd inversion, the diagonal relation and the interpolating five-list boundaries, there is a functional $U$ on the [pointwise logarithmic target](LOG-PERIODS.md) with the following property. For general $i,j,k,p$, the ordered list with distinguished zero, remaining positions $i,j,k$, projective sum $p$ and reciprocal scalar labels $Y_i,Y_j,Y_k$ satisfies
$$
     (f-U\mathcal L)_{ijk}(Y)
       = N_{ij}(Y_i/Y_j)+N_{jk}(Y_j/Y_k)+N_{ki}(Y_k/Y_i)
          +P_{ijk}(p).                                           \tag{1}
$$
This holds for every allowed affine representative of these projective labels. The functions $N$ change sign on reversing the edge and inverting its argument. $P$ has the same value at the companion sum. The open concerns the positions and pole sum. The theorem does not impose an extra open condition on the common translation of the reciprocal labels.

Consequently on this open a cycle with zero projective image as a chain and zero pointwise logarithmic period is a boundary after the stated relations. The proof uses algebraic duality of rational spaces, so this conclusion concerns finite sums even though the indexing sets need not be finite.

## 1. The alternating defect in ordinary labels

Subtract the functional of the pointwise period supplied by [the identification theorem](IDENTIFY-PERIOD.md). It respects all the hypotheses. Denote the result again by $f$ in the proof. In (4) of [the transition calculation](INTERCHANGE.md#3-the-edge-coefficients) we can take $b_{ij}=0$. Indeed evaluation of the pointwise period gives exactly the calculated $b$ terms on the anchored edge as well, by (8) of the identification proof. Its coefficients at $x$ are included in $\alpha$.

Write $\omega_i(r,s)$ for the remaining alternating biadditive defect in (1) of [the interchange proof](INTERCHANGE.md). It is odd in the position $i$. We have
$$
           W^i_r(y)=\omega_i(r,y)+Q_i(y)-Q_i(y/r).
$$
The first term has the prescribed defect. For the remaining exact cocycle $C$, take $Q_i(y)=C_y(y)$ and compose $y/r$ with $r$. On the anchored edge with labels $A,B,C$ subtract the two terms
$$
 -Q_i(B/(A-B))+\omega_i\left(\frac{A-B}{C-B},\frac{B}{C-B}\right) \tag{2}
$$
and their negatives with $i,B$ and $j,C$ exchanged. Also subtract $\alpha_{ij}(p)(A/(C-B))$. The difference of the remainders between $A,A'$ at fixed $B,C$ is independent of simultaneous translation. This follows directly by substituting the formula for $W$ into [the localized equation](LOCAL-LOGS.md). In the alternating term the ratio of the two first arguments in (2) is $(A-B)/(A'-B)$, and the change of denominator in its second argument contributes only a constant independent of translation. Every subtracted term is homogeneous. Thus the remaining difference depends just on the two projective ratios. It is a difference of values of a function of one ratio, by composition through any third ratio after one common generic translation avoiding zeros. The anchored remainder therefore has the form $N_{ij}(B/C)+P_{ij}(p)$, with the skew conventions obtained by averaging.

In the cyclic sum of the three anchored evaluations, the $Q_i$ cancel. By (5) of the interchange proof the $\alpha$ terms sum to a translation-invariant expression, also homogeneous, and so depend only on the projective class with the chosen anchor extension. For the two alternating contributions based at $i$, use the same second argument $Y_i/(Y_j-Y_i)$ in both, absorbing their difference into a function of the projective data. The quotient of the two first arguments is $(Y_k-Y_i)/(Y_j-Y_i)$. Thus we obtain (1) with the following **additional** sum on its right,
$$
     \sum_{\rm cyc}\omega_i\left(\frac{Y_k-Y_i}{Y_j-Y_i},
                                           \frac{Y_i}{Y_j-Y_i}\right).     \tag{3}
$$
Since the first argument is unchanged under a common translation, the stated absorption into $P$ uses only biadditivity.

Take the common open on which both pole sums permit all the required edge ratios and distinct anchor fibres, and the sums differ. At a general simultaneous translation both anchor extensions work, so both give the same $P$. They cannot give the same reciprocal value at $x$: two distinct degree-two maps cannot agree at five distinct points, since the pullback of the diagonal has degree four. Both values are finite since $x$ is in neither pole fibre. Therefore at least one of the two values is nonzero for every admissible representative. This justifies the full scalar domain of (1) with (3) still included.

## 2. A closed triangle expression

Use four positions $a,b,c,d$ with scalar labels $t_a,t_b,t_c,t_d$. Compare these labels to $1/t_a,\ldots,1/t_d$ on the open of distinct nonzero values. Put
$$
 u_{ab;c}=\frac{t_b-t_c}{t_a-t_c},\qquad
 u'_{ab;c}=u_{ab;c}\frac{t_a}{t_b}.
$$
For the distinguished position $a$ and arm $b$ the first argument in (3) is $u_{ab;d}/u_{ab;c}$, and the change in the second argument is multiplication by $t_b/t_a$. In the diagonal sum the contribution from this ordered pair attached to the face $a,b,c$ is therefore
$$
          \omega_{b-a}(u_{ab;c},u'_{ab;c})
$$
with the sign of the permutation $a,b,c,d$. Reversing $a,b$ reverses the sign of the permutation and of $\omega$, and inverts both arguments, so it doubles the term. The terms $P$ are unchanged.

For the three positions $a,b,c$ put
$$
 M_{abc}(t)=\sum_{\rm cyc}
       N_{b-a,c-a}\left((t_c-t_a)/(t_b-t_a)\right).
$$
The diagonal relation before and after the scalar change now says the alternating deletion sum of
$$
 H_{abc}(t)=M_{abc}(1/t)-M_{abc}(t)
          +2\sum_{\rm cyc}\omega_{b-a}(u_{ab;c},u'_{ab;c})        \tag{4}
$$
on the four positions is zero. This holds for general positions and scalar labels. Each triangle expression is homogeneous in $t$, and taking the three reciprocals negates it. The functions $M_{abc}(t)$ depend on $t$ only through $u_{ab;c}$.

## 3. Separating a position

Replace $a$ by another general position $\tilde a$ carrying the same label. The difference $H_{abc}-H_{\tilde a b c}$ is a sum of a function of $t_a/t_b$ and a function of $t_c/t_a$. Indeed use a fourth position $d$ and the zero deletion sums for both triples, keeping $t_a,t_d$ fixed and varying $t_b,t_c$ independently. The fourth-position term on $b,c,d$ cancels. Normalize $t_a=1$ by homogeneity after choosing the fixed labels generally. The resulting separation holds on a nonempty open in the two ratios. Antisymmetrize under taking reciprocals, so each of the two functions changes sign under inversion.

Write $u=u_{ab;c}$ and $w=u_{ca;b}$. The three cyclic ratios in the order $ab;c,bc;a,ca;b$ are
$$
          u,\qquad \frac1{1-u},\qquad 1-\frac1u.                 \tag{5}
$$
In what follows $w=1-1/u$ is the third. The same formulas hold for the primed ratios. The parameters $u,u'$ vary independently on an open: $t_a/t_b=u'/u$, and the first equation in (5) determines $t_c$ after fixing the common scale. In (4) the $bc$ term drops out of the position difference. Thus
$$
 m(u')-m(u)+B(u,u')+D(w,w')
                 =r(u'/u)+s(w'/w)                               \tag{6}
$$
on a nonempty open, for some scalar functions and alternating bilinear forms, in multiplicative notation. In particular
$$
              B=2(\omega_{b-a}-\omega_{b-\tilde a}).
$$
Here $r,s$ change sign under inversion. We show that (6) forces $B=0$.

## 4. A scalar lemma

Sum (6) around a general ordered triple $u_0,u_1,u_2$. Set
$$
 K(u_0,u_1,u_2)=
   B(u_1/u_0,u_2/u_1)-r(u_1/u_0)-r(u_2/u_1)+r(u_2/u_0).
$$
The equality just obtained says $K$ equals the negative of its counterpart in $w_0,w_1,w_2$. Each is alternating and satisfies the four-point deletion identity, since it is a cyclic sum of skew pair functions. Extend $r,s$ arbitrarily with the stated inversion symmetry off their domains. The first expression is invariant under simultaneous multiplication of the $u$'s, the other under simultaneous multiplication of the $w$'s. In coordinates $z_i=1/u_i$ these are dilations about zero and one.

Consequently $K$ is invariant under general affine changes of the $z_i$ on a common open. To check the domain, use a general dilation about one, requiring the original triple and its image to lie in the open of comparison. Then apply a dilation about zero, for which the first formula is invariant everywhere on nonzero arguments. Compositions of these two maps cover a nonempty open of the affine group. Thus on general triples $K$ is a function only of $(z_1-z_0)/(z_2-z_0)$: in coordinates consisting of this ratio, a base and a nonzero scale, two independent general choices of base and scale give the same value. On the open of ratios with dense fibres this definition is unambiguous by inserting an intermediate general choice. Denote the resulting function on triples by $\Phi$. It still satisfies alternation and the four-point identity for general variables.

Put $G(p,q)=\Phi(0,p,p+q)$. This uses the ratio formula, so it is defined for general $p,q$. By affine invariance, translating four independent general points to start at zero gives
$$
 G(p,q)+G(p+q,r)=G(q,r)+G(p,q+r).
$$
Reversing the three points and applying the affine map $z\mapsto p+q-z$ shows $G(q,p)=-G(p,q)$. The commutator of the displayed cocycle identity is additive in either input, by the three permutations of that identity. Thus $G$ is separately additive on general triples of arguments. This implies $G(2p,q)=2G(p,q)$ generally without specializing an identity to a diagonal: compare $G(2p+h,q)$ expanded using $2p,h$ and using $p,p+h$, with $h$ general. Similarly in the other input. But $G(2p,2q)=G(p,q)$ by homogeneity. Hence $G=0$ on an open.

It follows that $B(v,w)=r(v)+r(w)-r(vw)$ on an open of independent $v,w$. The right side is symmetric and the left alternating, so $B$ vanishes there. Biadditivity gives vanishing everywhere as in [the interchange argument](INTERCHANGE.md#2-interchange).

For general positions, (6) now gives $\omega_{b-a}=\omega_{b-\tilde a}$. Hence $\omega_i$ is constant for general $i$. Oddness forces that constant to be zero. After restricting the common open of positions, (3) disappears. This proves (1).

## 5. What follows on this domain

On an affine cycle supported in the stated open the three pair terms cancel by affine deletion. If its projective image as a chain is zero, the $P$ terms cancel too. If its pointwise period is zero all admissible functionals annihilate it. Any nonzero class of such a cycle in the quotient by the listed relations would be detected by a rational linear functional on that quotient, a contradiction.

The use of the diagonal relation requires the functional to be well defined for every choice of distinguished entry. The cycle on which (1) is evaluated should have the deletion and projection properties **before** imposing that relation, as supplied by the [projective reduction](PROJECTIVE-PERIODS.md). Extending this result to unrestricted input requires a moving or extension argument.

## 6. Checks

The next step using this general-domain result is [the first-test argument](FIRST-TEST.md). Reproduce the algebra checks from the repository root with [alpha.11](ALPHA11.md#4-replay).

~~~sh
python -X utf8 -IB roadmap/diagonal_checks.py
python -X utf8 -IB roadmap/diagonal_checks.py --full --engine ../RE2-alpha11
~~~

[The replay](diagonal_checks.py) expands (4) on rational scalar labels in the exterior square of the formal prime coordinates, retaining the unordered point pair. The two sides agree on 60 nonzero coordinates and reversing the sign at one pair fails. It verifies the period signs on 20,736 inputs modulo 12. It also checks [the coefficient equations](IDENTIFY-PERIOD.md) allowing all arguments on the cyclic groups of orders 4, 6, 8 and products with factor orders (2,3), (4,2) and (2,2,2). The respective kernel dimensions are 5, 12, 21, 12, 16 and 0, spanned by odd point potentials and the constant terms described there. These finite equations do not verify the open-set argument.
