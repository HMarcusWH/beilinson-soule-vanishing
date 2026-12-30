# Projective labels in the first marked test

29 December 2026 · Research proof for review · [Simple lists](DERIVATIVE-LIFTS.md) · [Local periods](PRIVATE-POINTS.md) · [Replay](projective_periods.py)

Use the signed rational conventions of [the finite first test](FINITE-COMPANIONS.md#3-the-finite-first-test). All chains are finite. Distinguish the position at zero, after a translation, **before** imposing the relation summing the distinguished positions. All other points in the list are distinct and nonzero. We use only simple lists in this note. Write $T=E(\overline{\mathbb Q})$.

**Theorem.** Replace affine equivalence of the scalar labels by projective equivalence. In list degree four a chain of distinguished lists bounds by degree-two five-lists in this projected complex if and only if

- its ordinary deletion is zero at each ordered pair of remaining points, with the sign convention below,
- its [axis period](PRIVATE-POINTS.md#1-the-period-at-a-distinct-pair) is zero at each nonzero point up to sign, using also the order-two convention in §2.

This works for arbitrary signed coefficients and arbitrary overlap of positions. Necessity and sufficiency hold before the diagonal relation. The proof uses a group ring over the points and gives a finite construction.

**Consequence for the original affine test.** Every class of $H'/H_0$ has, after the earlier reductions, a representative in the kernel of this projection as a **chain**. It is a finite sum of differences of two affine four-lists on the same positions with the same projective labels. The sum is an affine cycle. The individual differences need not be cycles. No conclusion that this last kernel vanishes is made here.

## 1. Coordinates on the projected complex

Write the lists with the distinguished zero first and use deletion on the other positions only, starting at $+1$ on the first of them. This is the negative of the list differential, which does not change the boundary spaces. The point at zero has scalar label zero after normalization. A projective list may be evaluated with all its labels finite by choosing a pole off the finitely many values.

A quadruple $0,x,y,z$ with its four distinct projective labels comes from a degree-two series of sum $p$. Label the resulting oriented triangle by
$$
                     [p;x,y,z].
$$
Require $p$ distinct from each of $x,y,z,x+y,x+z,y+z$. These are exactly the conditions for the labels to be distinct since the fibre involution is $a\mapsto p-a$. Every such $p$ gives a triangle. Two parameters give the same one precisely under
$$
             [p;x,y,z]=[x+y+z-p;x,y,z].                         \tag{1}
$$

Indeed fix finite values in the projective class. For each sum realizing it, the three values on the first three points specify the unique coordinate on the degree-two series. Use [four-entry interpolation](FINITE-LIFT.md#3-every-four-list-is-interpolable) and [the companion rule](FINITE-COMPANIONS.md#2-pencils-and-companions-from-labels). A single realization is its own companion. A boundary is alternating deletion of one of four positions at fixed $p$, subject to the same single and two-position exclusions on the four. The ordinary deletion from a triangle forgets $p$ since three distinct scalar labels are projectively equivalent.

Call a generator with any number of positions **good** when all the points
$$
                   p-\sum_{i\in I}x_i
$$
are nonzero, including the empty and full choices of $I$. Thus a good generator can always be used. Every triangle can be made good modulo boundaries. If $p\ne0$, cone with one fresh position at this same $p$ and keep the three replacements, choosing it so all three are good. If $p=0$ and its companion is nonzero, change to the companion first. If both are zero, first cone at $p=0$ with one fresh position. In each replacement change to its now nonzero companion and apply the first case. These operations only exclude finitely many positions. Repeated positions are zero by alternation.

## 2. Axis periods, including points of order two

Use a space $B$ of symbols $[x;a]$ for $x\ne0$ and $a\in T$, with relations
$$
          [x;x-a]=-[x;a],\qquad [-x;-a]=-[x;a].                   \tag{2}
$$
This is also the convention for two-torsion $x$, when $[x;a+x]=[x;a]$. There are no symbols with $x=0$. One may keep the unused axes $a=0,x$ since they never arise in the test. On a triangle use the sum over cyclic orders of
$$
                       [x;p-y]-[x;p-z].                          \tag{3}
$$
This agrees with the axis formula at the pair $\{0,x\}$ by reflection. When $2x=0$, interchanging the two points by translation shifts the axis by $x$. Formula (2) makes the evaluation independent of that choice. Alternatively the functional can be averaged over this stabilizer. The square-boundary argument of [the period test](PRIVATE-POINTS.md#1-the-period-at-a-distinct-pair) applies unchanged. In a lifted star the terms with first residual pair that translate to $\{0,x\}$ telescope, since each opposite entry occurs with both signs. The other contributions, from the three pairs containing the distinguished zero, are precisely (3). Thus these periods vanish for the actual first-test errors. In particular no genericity of the support or of its point differences is needed.

Both (3) and ordinary deletion respect (1), the permutation sign and odd inversion. For (1), reflection interchanges the two terms in (3) and negates them. Both tests kill deletion of any allowed four positions at a common $p$. For (3), each coefficient uses just two positions and their two occurrences have opposite signs. This proves necessity.

## 3. Two contractions

Let $R=\mathbb Q[T]$, with basis $t_p$ and augmentation $\epsilon(t_p)=1$. Let $L$ be the free $R$-module on $X_x$ for $x\ne0$. All exterior powers in the next three sections are over $R$. Encode the list by $t_p X_x\wedge X_y\wedge X_z$. Define
$$
 \begin{array}{lll}
 I(t_p)=t_{-p}, & I X_x=X_{-x}, & I\ \text{semilinear},\\
 J(t_p)=t_p, & J X_x=t_{-x}X_{-x}, & J\ \text{linear}.
 \end{array}
$$
The two involutions commute. Extend them multiplicatively. On an odd triangle, (1) imposes $J=-1$ because $IJ$ acts by (1). Thus on good triangles the projection representing all the identifications is exactly
$$
                        \Pi=\tfrac14(1-I)(1-J).
$$
Indeed goodness is invariant under both involutions, and taking signed averages for a finite group realizes the signed quotient. In particular different triples of point positions are never identified here except as prescribed by permutation and inversion.

Let $d,d'$ be the degree $-1$ exterior derivations given by
$$
            d X_x=1,\qquad d'X_x=t_{-x}.
$$
Set $d_U=(d+d')/2$ and $d_V=(d-d')/2$. These contractions square to zero and anticommute. Decompose $L=U\oplus V$ into the $+1,-1$ eigenspaces of $J$. Then $d_U$ removes only a $U$ factor and $d_V$ only a $V$ factor. Goodness of a monomial is preserved under changing a single axis $X_x$ to $t_{-x}X_{-x}$, since this exchanges the two sets of subset sums. All four contractions preserve good chains too, by keeping one or the other face of the set of subset sums. Thus the decomposition by numbers of $U,V$ factors can be used without violating the exclusions.

After making the input good let $z$ be its image under $\Pi$. The two tests say
$$
                 \epsilon(d_U z)=0,\qquad d_V d_U z=0.            \tag{4}
$$
In the first equality apply $\epsilon$ to coefficients, keeping the exterior basis. Indeed $\epsilon d=\epsilon d'$ and ordinary deletion on these signed coefficients is ordinary odd projection after augmentation. For the second, on one unprojected triangle the $X_x$ coefficient of $dd'$ is $t_{p-y}-t_{p-z}$, with cyclic permutations for the others. On $L$ the quotient $t_a X_x\mapsto [x;a]$ imposes $I=-1$ and $J=+1$ by (2). Its restriction to these eigenspaces is injective by averaging. Since $dd'=2d_V d_U$ commutes with $I$ and reverses the $J$ sign, this proves (4).

## 4. A finite edge calculation

Put $v_x=X_x-t_{-x}X_{-x}$. Then $d_V v_x=1-t_{-x}$. On one $V$ factor we use
$$
  v\in V,\quad d_V v=0,\quad\epsilon v=0
        \quad\Longrightarrow\quad v=d_V a,\qquad a\in\bigwedge^2 V.       \tag{5}
$$
As rational vectors the $t_p v_x$ are oriented edges from $p$ to $p-x$, with the sole relations that reversing an edge negates it. This follows by expanding in the free basis of $L$, including when $2x=0$. The contraction is source minus target. Interchanging two consecutive steps changes the edge sum by a signed boundary $d_V(t_p v_x\wedge v_y)$. After clearing denominators orient the edges to give positive multiplicities. Decompose a balanced finite multigraph into directed closed walks. Prepend and append opposite paths to put their bases at a single point, and concatenate. This leaves the edge sum unchanged. The coefficient of $X_x$ in $\epsilon v$ counts the steps $x$ minus those $-x$. Therefore opposite steps can be paired, doubling the walk if necessary for the self-inverse steps. Reorder the steps by adjacent exchanges and cancel each consecutive opposite pair. Division by the initial multiplier proves (5). This uses the full space in (5), without exclusions.

In our problem $w=d_U z$ lies in $U\wedge V\simeq U\otimes_R V$ since $z$ has one or three $V$ factors. By (4) and (5) there is
$$
       r\in U\wedge\bigwedge^2 V,\qquad d_V r=w.                    \tag{6}
$$
To justify the coefficient step, include $U\otimes V$ into $L\otimes V$ and write $w=\sum X_x\otimes w_x$. Both conditions in (5) hold separately for each $w_x$. In fact after augmentation $U_\epsilon\otimes V_\epsilon$ embeds via wedge, since the two modules are complementary direct summands even after base change. Solve $d_V a_x=w_x$ by (5), and use $r=-\sum ((1+J)X_x/2)\wedge a_x$. The minus sign compensates for the first exterior position.

Make (6) good without changing its right side. Replace $r$ by
$$
                        t_{-b}r+ v_b\wedge w .
$$
This has the required contraction since $d_V w=0$. Choose $b\ne0$ so every translated subset sum on $r$ and $w$ is nonzero. The unshifted ones required in the second term were good already. This is a finite exclusion. From now on $r$ denotes this good choice.

## 5. The filling

For a fresh $a$ put $u_a=X_a+t_{-a}X_{-a}$ and
$$
                   u=\tfrac12\big((1-t_{-a})u_a+u_{2a}\big).
$$
Choose $a,2a$ nonzero. We have $u\in U$ and $d_Uu=1$ since $(1-t_{-a})(1+t_{-a})+1+t_{-2a}=2$. Choose $a$ so that wedging with $u$ on $z$ and $r$ preserves goodness. The extra subset sums are old ones shifted by $-a$ or $-2a$, so finitely many points are excluded.

The required four-position primitive is
$$
                             u\wedge(z-r).
$$
Indeed $d_U z=w$, $d_Vr=w$, and $d_V u=0$. On $u\wedge z$ the $J$-odd part of $d$ is $d_U$, while on $u\wedge r$ it is $d_V$. Consequently
$$
 \frac{1-J}{2}\,d\big(u\wedge(z-r)\big)
      =z-u\wedge w+u\wedge w=z.
$$
The final odd projection under $I$ retains $z$. Each nonzero monomial of the primitive has four distinct positions and all the required inequalities. It therefore specifies an actual degree-two five-list. Add the initial cones from §1, with their signs. This proves sufficiency with finite chains, without passing to a completed group ring.

## 6. Returning to affine labels

Use [the cancellation of the mixed tensor](FINITE-LIFT.md), [the derivative reduction](DERIVATIVE-LIFTS.md) and [the simple unrestricted filling](PRIVATE-POINTS.md#3-a-finite-deletion-test). Modulo rectangles, the class can be represented by a sum of boundaries of unrestricted simple five-lists with the distinguished point translated to zero. These boundaries are combinations of degree-two four-lists. In particular they are cycles **before** imposing the diagonal relation, so their projective image has zero ordinary deletion. Their period vanishes by §2 and the first-test hypothesis. This is where the restriction to actual errors is used.

Fill the projective image by §§1–5. For each five-list in the answer, choose an affine coordinate on the degree-two series with all five labels finite. Subtract the boundary of this actual interpolating affine five-list with the indicated coefficient. The resulting affine chain has zero projective image. It is still a cycle and the represented class has not changed. The kernel of the formal projection is spanned by differences of representatives of a single projective list. This follows first on literal generators and then by passage to the signed quotient. In particular a sign-reversing symmetry of a projective list introduces no exception over $\mathbb Q$.

Equivalently each remaining difference has labels related by a projective transformation fixing zero after normalization. In the reciprocal labels on the three other positions this is an affine transformation. After common scaling of a list it amounts to adding a single scalar to its three reciprocal labels. These differences are still required to cancel on the affine deletion rows. The filling established above cannot forget that last requirement. Solving this affine problem modulo rectangles would complete the first test. The [second test](PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation) remains separate.

## 7. Replay

From the repository root with the arithmetic pins in [the workflow](../.github/workflows/research.yml), run

~~~sh
python -X utf8 -IB roadmap/projective_periods.py
python -X utf8 -IB roadmap/projective_periods.py --full --engine ../Riemann-Encabulator-2
~~~

[Projective.lean](../lean/BeilinsonSoule/Projective.lean) checks finite walk identities and the abstract contraction calculation with its hypotheses. The geometric interpretation, existence of the auxiliary choices and the exterior-algebra reduction are on paper. From `lean/` run `lake build BeilinsonSoule` and `python -X utf8 -IB verify_incidence.py ../../check`.

The group for the checks is $\mathbb Z\oplus(\mathbb Z/2)^2$. The windows in the script include opposite positions, self-inverse positions and zero sums. The full command uses [RE2 at ad6b7a45](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/ad6b7a45c85e1c9db1aa1e51b7caf12da0b6ffee) to check coverage by the **collected** primitive columns. The checker of each primitive first computes every ordinary face, using (1) and the permutation and inversion signs independently of the exterior calculation. It rejects a doubled primitive. The finite checks concern the point and sum equations. The interpretation of the coordinates as degree-two series is part of the proof.
