# Pointwise logarithmic periods and their cancellation

29 December 2026 · Research proof for review · [First test](FINITE-COMPANIONS.md#3-the-finite-first-test) · [Earlier tensor](FINITE-LIFT.md) · [Replay](log_periods.py)

Write $k=\overline{\mathbb Q}$, $T=E(k)$ and $V=k^\times\otimes_{\mathbb Z}\mathbb Q$. In $V$ put $\log u=u\otimes1$ in additive notation, so $\log(-u)=\log u$. These are multiplicative classes. No analytic logarithm is chosen. Put
$$
          D=\mathbb Q[T]/\langle e_r+e_{-r}: r\in T\rangle ,
$$
where $e_r$ denotes a basis symbol before the quotient. In particular $e_r=0$ at the four points killed by two. The map $e_r\mapsto r$ to $T_{\mathbb Q}$ retains only the linear component.

**Theorem.** There is an explicit homomorphism
$$
      \mathcal L:H_4(C^{(2)})\longrightarrow D\otimes_{\mathbb Q}V
$$
whose restriction to the symmetric rectangle subgroup $H_0$ is surjective. Thus for an actual switch error the whole logarithmic period can be set to zero with a finite correction, before the projective and affine reductions. This includes arbitrary overlap and the derivative convention. The result strengthens the earlier cancellation with target $T_{\mathbb Q}\otimes V$.

In particular it is too strong to require that every simple cycle with zero projective image should bound **before** allowing the rectangle subgroup. Section 6 gives such cycles with nonzero logarithmic period. Finite fields of labels have zero rationalized multiplicative group and miss this issue.

## 1. The period on a four-list

Use the [distinguished lists](FINITE-COMPANIONS.md#1-labelled-lists) of the first test. Let $a,b,d$ be the arms in that order, $c$ the distinguished last entry and $p$ the pole sum of a realizing degree-two function. Write $\xi_{ac}=\log(\lambda_a-\lambda_c)$ with scalar labels $\lambda$. At a double point use the logarithm of the derivative in a fixed invariant tangent coordinate. Put
$$
 \mathcal L[a,b,d,c\mid4]=
 \sum_{\mathrm{cyc}(a,b,d)}
     (e_{p-a-b}+e_{p-b-c}-e_{p-a-d}-e_{p-d-c})\otimes\xi_{ac}.        \tag{1}
$$
Always keep the sign for putting the distinguished position last.

- **Independence of choices.** The coefficients sum to zero. A change of affine coordinate on the values has no effect. Fix the tangent coordinate once and use its translate on the whole curve. Replacing the sum $p$ by $a+b+d+c-p$ exchanges complementary pairs and changes the sign of their symbols, leaving (1) unchanged. These are all choices by [the companion rule](FINITE-COMPANIONS.md#2-pencils-and-companions-from-labels).
- **Signs.** The answer alternates in the arms. The coefficient of a given logarithm is unchanged on exchanging its two positions while changing which is distinguished, except for the permutation sign. This proves cancellation in the diagonal relation. At a repeated point the two choices of distinguished copy are negatives and two equal arms give zero. Translation fixes (1). Inversion negates it, including on derivatives since $\log(-1)=0$.
- **Boundaries.** For fixed $p$ the coefficient at the pair $a,c$ is a difference of two terms, one depending on $b$ and one on $d$. In the boundary of a degree-two five-list, the three contributions with $a,c$ retained telescope at the same $p$. This works with the two copies distinguished as positions when present.

Map $D\to T_{\mathbb Q}$ by $e_r\mapsto r$. The coefficient in (1) becomes $2(d-b)$. This projected formula is independent of $p$ and so extends to unrestricted labels, including on their boundaries. By [the mixed tensor isomorphism](FINITE-COMPANIONS.md#4-homology-with-unrestricted-labels), it factors through the old mixed tensor. Section 5 identifies the normalization.

## 2. Evaluation on ordered markings

Consider two disjoint complete rows $F,G$ with respective marks $r,a$, common sum $m$ and $U=F-[r]$. Use a normalized function $f_U$ with poles $U$. Normalize by residues $1,-1$ in a fixed invariant differential, or by the leading coefficient at a double pole. Either choice of order at two distinct poles gives the same multiplicative classes. For an ordered marking put
$$
  W(F,r;G,a)=\sum_{y\in G-[a]}(e_{a-r}+e_{y-r})\otimes
              \log(f_U(a)-f_U(y)),                              \tag{2}
$$
with multiplicities and the derivative convention above. This is a calculation on the ordered space, before imposing the exchange sign.

For $G=\{a,b,c\}$ and $p=s(U)$, changing the second mark from $b$ to $a$ cancels the shared $a,b$ logarithm. Since $r=a+b+c-p$, the remaining value on $B_U(a,b;c)$ is
$$
       (e_{p-b-c}+e_{p-a-b})\otimes\xi_{ac}
       -(e_{p-a-c}+e_{p-a-b})\otimes\xi_{bc}.
$$
Summing on a star gives (1). Consequently on a sum of symmetric rectangles with total residual image zero, (2) computes the period of the associated class in $H_0$ by [the star decomposition](MARKED-PAIRS.md#5-all-remaining-errors-are-sums-of-stars) and [the identification with homology](FINITE-COMPANIONS.md#3-the-finite-first-test). The new calculation uses (2) on every ordered marking, including those from the exchanged rectangle.

## 3. A four-triangle relation

Embed $k$ in $\mathbb C$, uniformize the elliptic curve in the chosen differential, and write $L(v)=\log\sigma(v)$ in $\mathbb C^\times\otimes\mathbb Q$ for an argument on the covering plane. We use $L(-v)=L(v)$ and do not identify translates by arbitrary periods. Use additive lifts for the independent variables and the indicated linear forms for dependent ones. For $U=\{\alpha,\beta\}$ the logarithm in (2) on simple points is
$$
 L(\beta-\alpha)+L(z-y)+L(z+y-\alpha-\beta)
 -\sum_{b\in U}\big(L(z-b)+L(y-b)\big)                             \tag{3}
$$
with $z=a$. Indeed the sigma ratio has the prescribed divisor as a function of $z$, with the multipliers cancelling by the [sigma transformation law](https://dlmf.nist.gov/23.2.E15). Comparing the residue at $\alpha$ gives the displayed normalization up to sign.

Use [the symmetric rectangle at $t$](MARKED-PAIRS.md#41-the-symmetric-rectangle-calculation) with rows $\{0,a,c\}$ and $\{t,t-b,t-d\}$, where $a+b+c+d=3t$. Its signs are $+,-,-,+$ for the residual choices $(a,b),(a,d),(c,b),(c,d)$ in that order. Include their exchanges. Take the sum for $(a,b,c,d),(b,c,a,d),(c,a,b,d)$. Denote this sum by $Q_t(x,y,z)$ where
$$
                  a=t-x,\quad b=t-y,\quad c=t-z,\quad d=x+y+z.
$$
It is twice the triangle on $a,b,c$ in the symmetric residual coordinates. Define
$$
         D_t(s)=e_s+e_{s-t},\qquad J_t(s)=L(s)-L(s-t).
$$
Substitution of the eight ordered markings per rectangle in (2) and (3) gives
$$
\begin{aligned}
 W(Q_t(x,y,z))=2\sum_{\mathrm{cyc}}
 (D_t(x+y)-e_z)\otimes
 \big(J_t(y+z)-J_t(x+z)-J_t(y)+J_t(x)\big).                     \tag{4}
\end{aligned}
$$
For example the coefficient of $e_{x+y}$ is twice the bracket, as is that of $e_{x+y-t}$. The coefficient of $e_z$ is its negative. Cycling lists all nine possible first factors. The exact expansion is included in the replay.

Take four variables $x_1,\ldots,x_4$ and form the alternating deletion sum of $Q_t$, beginning with a plus on omitting $x_1$. Its residual image vanishes since every edge occurs twice with opposite signs. Put
$$
 S=\sum x_i,\quad (A_1,A_2,A_3)=(x_1+x_2,x_1+x_3,x_1+x_4),\quad
 \widehat M(A)=M(A)+M(S-A).
$$
The value of the resulting element of $H_0$ is
$$
   2\sum_{\pi\in S_3}\operatorname{sgn}(\pi)
              \widehat D_t(A_{\pi(1)})\otimes\widehat J_t(A_{\pi(2)}).   \tag{5}
$$
Indeed in (4) the terms depending on only two variables cancel. The others give $-2$ times the signed sum over the 24 orders of $D_t(x_1+x_2)\otimes J_t(x_2+x_3)$. The action on the three partitions into pairs has the same sign as the original permutation. The four permutations in its kernel give the four choices of complements independently. The second pair $23$ is complementary to $14$, giving the other minus sign in (5).

## 4. Separating a point coordinate and a multiplicative class

Work modulo $\mathcal L(H_0)$. Choose $u$ with $2u\ne0$, set $S=2u$ and prescribe $A_i=u+z_i$. Every such prescription can be lifted by taking $2x_1=A_1+A_2+A_3-S$ and $x_{i+1}=A_i-x_1$. We may do this with actual additive lifts in the complex plane. With $t=u-v$, put
$$
     R_u(z)=e_{u+z}+e_{u-z},\qquad f_v(z)=\frac{X(z)-X(u)}{X(z)-X(v)}
$$
where $X$ is a Weierstrass coordinate over $k$ with double pole at the origin. Then
$$
 \widehat D_t(u+z)=R_u(z)+R_v(z),\qquad
 \widehat J_t(u+z)=\log f_v(z)+2L(u)-2L(v).
$$
For the second identity use the [sigma addition formula](https://dlmf.nist.gov/23.10.E3) upstairs. At $z=0$ it follows by taking the ratio before substitution. The choice of affine change from $\wp$ to $X$ cancels. The constant term cancels under alternation, so the resulting tensors are over $k$. The inclusion of the rationalized multiplicative groups is injective, also after tensoring with $D$.

Now use $t=u+v$ on the same variables. The $R_v$ term changes sign and $f_v$ is unchanged. Add the two relations and divide by four. In (5) take differences in each of $z_1,z_2$ separately, keeping $z_3$ fixed. All terms using $z_3$ drop out. This proves
$$
 (R_u(z)-R_u(z'))\otimes\log\frac{f_v(w)}{f_v(w')}
 =
 (R_u(w)-R_u(w'))\otimes\log\frac{f_v(z)}{f_v(z')}.               \tag{6}
$$

**Exclusions.** For any prescribed $z,z'$ distinct up to sign and different from $\pm u$, take $w,w'$ general, distinct up to sign and outside those earlier orbits. Take the third argument general too. Then (6) holds for all but finitely many $v$. Indeed for the four triangles the fourth transformed argument, in place of an omitted $x_j$, is $t-2u+x_j$. The required conditions on each transformed quadruple are that its arguments be distinct, different from $0,t$, with pair sums different from $0,t$. This follows directly by substituting $a=t-x$ and similarly for the other entries in the two rows. For pairs among the original four variables, the pair sums are $u\pm z_i$, nonzero by choice and different from general $t$. Distinctness follows from $z_i\ne\pm z_j$ for $i\ne j$. Each individual $x_j$ can avoid $0,2u$ by the choice of the third argument. The new paired sums are complementary to the old ones in $t$, and the other restrictions on the fourth argument are finite exclusions on $v$. These checks apply to both signs of $v$ and all four substitutions simultaneously.

**Independence of the two ratios.** The two arguments of the logarithms in (6) are nonconstant fractional linear functions of $X(v)$ with disjoint zeros and poles. The assertion includes the value $\infty$ of $X$ at the origin. Thus as $v$ varies they supply $(s,M(s))$ for all but finitely many $s\in k^\times$ with $M$ fractional linear and its zero and pole finite and nonzero. For a general fixed $b\in k^\times$ the function $M(s)M(b/s)$ is nonconstant, by its zeros and poles. Combine (6) for $s$ and $b/s$. The first ratio becomes $b$ and the second ranges over a cofinite subset of $k^\times$. Subtraction gives the entire second coordinate with zero first, since every scalar is a ratio of two elements of that subset. Subtract again to isolate the first coordinate in (6). We have proved
$$
       (R_u(z)-R_u(z'))\otimes V=0\pmod{\mathcal L(H_0)}
                       \qquad(z,z'\notin\{u,-u\}).              \tag{7}
$$
Equality up to sign of the arguments is automatic.

Fix $\gamma\in V$. Write $W(a)$ for the class of $e_a\otimes\gamma$ in the quotient. By (7), for $h=2u\ne0$ the difference $W(y+h)-W(y)$ is independent of $y\notin\{0,-h\}$. Call it $A(h)$ and put $A(0)=0$. Taking successive increments at a fresh point gives additivity of $A$ for all $h$. Then $W-A$ is constant off zero and odd. The constant is zero and both functions vanish at zero. Thus in this quotient every symbol is additive in the point. In particular it factors through $T_{\mathbb Q}$.

## 5. Removing the additive component

Use the [comparison loop](FINITE-LIFT.md#1-a-loop-with-arbitrary-evaluation-points) in $t,u,v$ with test arguments $a,b$. Replace every $e_s$ by $s$ in (2). The value on the loop is the negative of the old $\Omega$ calculation there. Explicitly it is
$$
 -6\sum_{p\to q}(p-q)\otimes
 \big(L(a)+L(p+q-a)-L(p-a)-L(q-a)
     -L(b)-L(p+q-b)+L(p-b)+L(q-b)\big).                           \tag{8}
$$
The sum runs over the three successive directed steps. This is obtained by substituting (3) in the two triangles per step with the half weights of that loop. The replay verifies the full identity in the free space on the five point variables and the even sigma arguments. The negative sign matters for the normalization.

With $u,v$ torsion and $t$ nontorsion these values span $T_{\mathbb Q}\otimes V$ by [prescribing a scalar](FINITE-LIFT.md#2-prescribing-a-scalar). Thus after (7) the remaining quotient is zero. This proves the theorem. Since the old mixed tensor is $\Omega/6$ on those same loops and the projected (1) factors through it by §1, the projected (1) on every cycle is $-6$ times the old tensor.

For an actual error choose such a correction in $H_0$. The old mixed tensor is now zero. All further changes by interpolating boundaries preserve (1). Apply the [derivative](DERIVATIVE-LIFTS.md), [projective](PROJECTIVE-PERIODS.md) and [affine](AFFINE-WINDOWS.md) reductions, keeping the corrected class. The **whole sum** can be required to have zero logarithmic period. The theorem does not show that the kernel of this period bounds.

## 6. A nonzero value before rectangle corrections

Take $x\ne0$ of order two and use the exact conventions of [the affine cycles](AFFINE-WINDOWS.md#2-two-scalar-indices-and-the-equations). Start at two general positions $i,j$ and choose a general sum $p$. Let $r$ be the resulting projective coordinate on $(0,x,i,j)$ and set $Z=p-i-j$. Use the type I cycle on $(i,j),(i,l),(k,j),(k,l)$ with scalar rectangle on $r,r'$ and $c,c'$. Choose $c/c'$ of infinite order. In the first edge at $r$, the coefficient of $e_Z$ in (1) is, up to overall orientation,
$$
                       \log(c/c').
$$
Indeed the two labels after $0,1$ are $a,b$, with $c=b/a$. Their coefficients at this symbol have opposite signs. The other four pair sums in (1) and the complementary pair can avoid this axis up to sign by the initial general choices. Choose $r'$ with the same avoidance on that edge. All scalar exclusions are finite.

Here are details ensuring the other edges do not cancel the coefficient. In a new edge with one fixed position $y$ and one variable $z$, occurrence of the axis would require the sum to be $\pm Z$ plus the sum of two entries from $0,x,y,z$. With that sum the projective ratio is a rational function of $z$ wherever defined. At $z=y$ it takes the value $1$, provided that $0,x,y$ lie in different fibres and $y$ is unramified. Indeed the two labels there agree. The provisos exclude only finitely many $Z$ for each original $y$, and finitely many $y$ for a fixed general $Z$, as is seen by testing the displayed pair sums at $z=y$. Hence these functions cannot be identically $r$ or $r'$. Choose $k$ general first with $y=j$, then $l$ general with both $y=i,k$. This avoids the axis on all the other edges and completes the example. Odd projection preserves (1).

This is a nonboundary in the distinguished list complex, even with its diagonal relation. Membership of this example in the subgroup of actual errors is not asserted. Its logarithmic value can be cancelled by the theorem. Thus it gives no obstruction after the prescribed correction without an additional argument.

## 7. Replay

From the repository root with the arithmetic pins in [CI](../.github/workflows/research.yml), run

~~~sh
python -X utf8 -IB roadmap/log_periods.py
python -X utf8 -IB roadmap/log_periods.py --engine ../Riemann-Encabulator-2
~~~

The same replay also passed with [alpha.11](ALPHA11.md#4-replay) as the engine.

The calculation compares formal coefficients before using elliptic identities. It tests (4), the 96 coordinates of (5), the ordered residual cancellations, (8) and a sign error. The optional [RE2 check](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/ad6b7a45c85e1c9db1aa1e51b7caf12da0b6ffee) uses rational incidence matrices. The group-theoretic and interpolation arguments use the written proof.
