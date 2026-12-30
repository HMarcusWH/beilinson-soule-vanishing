# Localizing the residual logarithms

Research proof for review · 29 December 2026 · [Pair gluing](PAIR-TERMS.md) · [Box equation](AFFINE-BOXES.md)

Keep the notation and hypotheses of the pair gluing theorem. We now return to actual rational-valued functions. Put
$$
 \delta f_{ij}(z)=f_{ij}(z+A,z+B,z+C)-f_{ij}(z+A',z+B,z+C).
$$
All labels in either evaluation must be nonzero and distinct. Restrict the positions and the two projective ratios to a single general open. The four scalars $A,A',B,C$ themselves need only be distinct and meet these two ratio tests.

**Theorem.** For each general $i$ there are functions $W^i_r:k^\times\to\mathbb Q$ for $r\in k^\times$ such that
$$
 W^i_{rs}(y)-W^i_r(y/s)-W^i_s(y)=a^i_{r,s}+h^i_{r,s}(y),           \tag{1}
$$
where $a$ is constant and $h:k^\times\to\mathbb Q$ is a homomorphism. Use the notation
$$
 L_i(A,A';B)(z)=W^i_{(A-B)/(A'-B)}((z+B)/(A'-B)).
$$
The residual difference is of the form
$$
 \delta f_{ij}(z)-L_i(A,A';B)(z)+L_j(A,A';C)(z)
       =c+\sum_{t\in\{A,A',B,C\}}\chi_t(z+t).                      \tag{2}
$$
Here $c$ and the four homomorphisms may depend on the input. Equality holds for **every** $z$ with $z+A,z+A',z+B,z+C$ nonzero. The lifts $W^i$ can be taken odd in $i$. There is no continuity hypothesis. The point of the assertion is the absence of extraneous logarithm centres and of arbitrary exceptional values in (2). The possible defect (1) is retained.

## 1. Choosing coherent representatives

Take the functions $U_i$ of [the gluing theorem](PAIR-TERMS.md). Their differences $U_i(A,B)-U_i(A',B)$ are equivariant under translations and dilations. Indeed any two choices of the odd $U_i$ differ by functions of $B$ alone. Subtract the two decompositions and compare the edges $(i,j)$ and $(-i,j)$ at the same labels. In the difference between the two answers the term based at $j$ cancels and the term based at $i$ doubles. Varying $A$ to $A'$ leaves its value unchanged as soon as both ratios are admissible, and a common general $C$ ensures this for any $A,A',B$. Apply this uniqueness to each affine transform of the decomposition. Thus as in (5) of that note,
$$
 U_i(A,B)-U_i(A',B)=T_B D_{A'-B}\,C^i_{(A-B)/(A'-B)},
 \qquad C^i_{rs}=D_s C^i_r+C^i_s
$$
in $\mathcal M$. In contrast with the comparison of two partners there is no reason at this stage for $C^i$ to vanish.

Lift these classes to functions on $k^\times$ modulo constants and homomorphisms of the argument. The kernel of this lift space mapping to $\mathcal M$ is a space $N$ of finitely supported arrays indexed by $t\in k^\times$, with entries in $\mathbb Q\oplus\operatorname{Hom}(k^\times,\mathbb Q)$. At $t$ use the indicator of $-t$ and the functions $\chi(1+y/t)$, set to zero at $y=-t$. This description is direct by uniqueness of the logarithms. A dilation $D_s$ takes the entry at $t$ to that at $st$ without changing its coefficient.

We give an elementary lifting argument. Choose arbitrary lifts $B_r$ in this space of functions modulo constants and homomorphisms. Put $\partial_r=D_r-1$ and
$$
 A(r,s)=\partial_r B_s-\partial_s B_r\in N .
$$
Choose $e=2$. In $N/\partial_e N$, identified by summation on the $\langle e\rangle$-orbits, $\partial_u A(e,v)=\partial_v A(e,u)$. The finite-support observation of [§1 there](PAIR-TERMS.md#1-invariants-and-a-dilation-cocycle) applies on $k^\times/\langle2\rangle$ with the independent elements $3,5$. Thus $A(e,v)=\partial_v K$ modulo $\partial_e N$ for a common $K\in N$. Replace $B_e$ by $B_e+K$. Adjust every other $B_v$ by an element of $N$ so that $\partial_e B_v=\partial_v B_e$ exactly. The defect $B_{rs}-D_s B_r-B_s$ belongs to $N$ and is now killed by $\partial_e$. Finite support makes this operator injective there. The adjusted lifts give (1) on choosing actual representatives. Make the choices odd in $i$.

Denote the left side of (2) by $E_{ij}(A,A';B,C)(z)$. It is a constant plus finitely many logarithms with arbitrary centres and a function of finite support on the allowed domain. Its defect of additivity in the transition $A\to A'\to A''$ is supported, as a logarithmic expression, only at $B,C$ and constants, by (1). Its cyclic sum on a triangle transfer vanishes, since the $L_i$ cancel in pairs. On taking differences in both $B,C$ it satisfies the [exact box identity](AFFINE-BOXES.md#no-extra-exceptional-translations), since the $L_i$ again disappear. All these assertions hold for actual evaluations wherever the labels required for the identity are nonzero.

## 2. A finite-support comparison

We need the following elementary variant of the gluing argument. Let $e_{ij}(A,A';B,C)$ take values in a rational vector space for admissible distinct **nonzero** labels. Assume the following conditions.

1. It is skew under $(i,B)\leftrightarrow(j,C)$, odd under simultaneous inversion of the positions, unchanged by simultaneous scaling and additive in the transition $A\to A'$. Set the trivial transition to zero.
2. It satisfies the triangle transfer sum whenever the required labels are nonzero and the edge ratios admissible. Its mixed difference in $B,C$ vanishes for general box shapes at every allowed translate.
3. For each fixed configuration it is zero at all but finitely many simultaneous translations.

Then, after shrinking the open of positions and ratios if necessary, there exist odd families $u_i:k^\times\setminus\{1\}\to V$ of finite support in the argument, with
$$
 e_{ij}=u_i(A/B)-u_i(A'/B)-u_j(A/C)+u_j(A'/C).                 \tag{3}
$$

**Proof.** By additivity choose an arbitrary primitive in $A$ for each $B,C$, averaging for the sign symmetries. Its box sums vanish by the second condition. The common-replacement proof of [§2 of the gluing theorem](PAIR-TERMS.md#2-pair-potentials-and-signs) applies on the nonzero labels. The shape open can be imposed on a triple independently of the common translation, because the box identity holds at every allowed translate. Fresh auxiliary labels can also avoid zero. We get
$$
             e_{ij}=\Delta U_{ij}(B)-\Delta U_{ji}(C)
$$
where $\Delta U(B)=U(A,B)-U(A',B)$. We can again take $U_{ij}$ odd in $i$ and even in $j$, using the exchange $B,H$ in the four triangles.

Here are details on the nonzero restrictions for that exchange. For an arbitrary fixed unequal nonzero $A,B$ one may choose the first and second pole sums generally. Then $C$ is determined by the first ratio, and $A'$ by the second. They vary through a dense open in two variables. The fourth label at $k_0$ varies nontrivially with the second pole sum, and both opposite labels vary by the formulas of the box theorem. One may also prescribe $A,H$ instead, using the switched first position $-i$ as the starting point. This interchanges $B,H$ and preserves the form of (3) of the gluing theorem, since $d=R_{ij}(0)$ is unchanged by $i\mapsto-i$. For a fixed prescribed label the good choices in either construction therefore occupy dense opens in the common parameter surface. More explicitly the surface projects birationally to $(A',C)$ with $A,B$ fixed, since the two equations solve linearly for $H,G$. The surface with $A,H$ fixed has the same property. Hence the exchange argument is available with $A,B$ fixed and general $A',H$, including the choice of common auxiliary labels for any finite bipartite cycle. This justifies the unary splittings without any extension across zero.

Comparing $(i,j)$ and $(-i,j)$ at the same labels now gives
$$
              2\Delta U_{ij}(B)=e_{ij}-e_{-i,j}.
$$
For any $A,A',B$ one can choose a common general $C$. Thus the left side is scaling invariant and has finite support under common translation. Write $U_{ij}(A,B)=u_{ij}(A/B)$ up to a function of $B$ alone, by scaling to $B=1$. The function $u_{ij}$ is constant off a finite set. Indeed put $v(y)=u_{ij}(1+1/y)$ on $k^\times\setminus\{-1\}$ and assign any value at $-1$. For any $r\in k^\times$ the function $v(y/r)-v(y)$ has finite support, by taking $y=(B+z)/(A'-B)$ and $r=(A-B)/(A'-B)$. The finite-support observation on the multiplicative group with independent elements $2,3$ gives a single finitely supported function having these differences. Subtracting it leaves a constant. We may therefore take every $u_{ij}$ finitely supported.

For general $i,j,k_0$ set $v=u_{ij}-u_{i k_0}$. Subtracting the transfers for the two signs of $i$ gives
$$
       v(A/B)-v(A'/B)+v(A/H)-v(A'/H)=0.                          \tag{4}
$$
Fix any $\eta=A/B$ different from zero and one and vary $p$ with $q=i+j+k_0-p$. Using (6) of the gluing theorem,
$$
      A'/B=1-(1-\eta)/r,\qquad
      H/B=\eta+(1-\eta)\beta .
$$
Both are nonconstant. So is $A'/H$. Otherwise $\beta$ would be a constant plus a multiple of $1/r$, whereas its values at the poles $p=x,i+j$ of $r$ differ for general positions. Indeed $R(-k_0)\ne R(k_0)$ generally by the deck involution. All three of the other arguments of (4) can therefore avoid the finite support of $v$. The required labels at $j,k_0$ are nonzero generally because the ratios $R_{ij}(p),R_{i k_0}(p)$ are nonconstant. All required edge ratios are general as $p$ varies, using the companion formulas also for $-i$. Thus $v(\eta)=0$ for every $\eta$. Comparing via a common general partner as before proves (3). $\square$

## 3. Removing extra centres and exceptional values

For a fixed configuration of nonzero labels take $e_{ij}$ to be the logarithm coefficient of $E_{ij}$ at centre zero, that is, the homomorphism applied to $z$. It satisfies the hypotheses of §2. In particular (1) gives additivity since neither $B$ nor $C$ is zero. The box identity has no centre at zero when all box endpoints are nonzero. The transfer identity holds off finitely many shifts, which suffices by uniqueness of the logarithms. A translation of a fixed configuration merely moves the finite set of centres, and scaling leaves each coefficient unchanged. The signs hold by the choices of the lifts.

For the resulting functions $u_i$ with values in homomorphisms, use
$$
 H_i(y)=\sum_{t\in k^\times\setminus\{1\}}
                 u_i(1-1/t)(1+y/t).
$$
A homomorphism at a zero argument is assigned the value zero for this construction only. The sum is finite. Add $D_r H_i-H_i$ to $W^i_r$. This preserves (1) and changes $L_i$ by
$$
          H_i((z+B)/(A-B))-H_i((z+B)/(A'-B)).
$$
The logarithm coefficient at zero in this change is $u_i(A/B)-u_i(A'/B)$. Thus (3) removes the coefficient there. Translation removes every centre outside $\{A,A',B,C\}$.

For the new residual expression, let $e_{ij}$ be its value at $z=0$ minus the value there of its uniquely determined constant and logarithmic expression. All four centres are now nonzero. This is scaling invariant because change of scale in each logarithm is absorbed by the associated constant. It has finite support under translation. Equation (1) and the transfer give additivity and the triangle identity at zero whenever the required labels are nonzero. Here one uses actual transfers at zero and the corresponding identity of logarithmic expressions, the latter obtained from general translations. The box equality at every allowed translate gives the mixed-difference assertion. Apply §2 again, this time with rational-valued $u_i$. Set
$$
 H_i(y)=u_i(1+1/y)
$$
at $y\ne0,-1$, using zero at the remaining arguments. The same change $D_r H_i-H_i$ is now finitely supported and corrects exactly the value at zero. Translation proves (2) at every allowed argument.

**Scope.** This reduces the first-variable transition on a common open to four logarithmic coefficients, a constant and the coherent one-position terms (1). It does not show that (1) can be made zero, identify the four coefficients with [the pointwise period](LOG-PERIODS.md), or extend to all configurations.
