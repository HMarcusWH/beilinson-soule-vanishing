# Two bounded families for the affine part of the first marked test

29 December 2026 · Research proof for review · [Projective reduction](PROJECTIVE-PERIODS.md) · [Earlier criteria](PRIVATE-POINTS.md) · [Replay](affine_windows.py)

**Theorem.** In the first marked test every class modulo the rectangle subgroup has a representative in simple-list homology that is a sum of the two kinds of affine cycles in §3 below. Each cycle uses at most **six point positions and sixteen four-lists**. The first two points can be the same throughout the sum, with any prescribed nonzero point of order two as the second. Every summand is already a cycle of zero projective projection before imposing the diagonal relation. The scalar arrays in both families are given by explicit formulas without a kernel to compute.

The hypothesis that the class comes from a switch error is needed for the preceding [projective theorem](PROJECTIVE-PERIODS.md#6-returning-to-affine-labels). The summands here are proved to be cycles. Membership in the switch-error subgroup is asserted for the original sum only. Thus filling all the cycles in this note modulo the earlier rectangle corrections is a sufficient test. There is no bound here on the number of such summands in a representative.

## 1. One common point of order two

Use the notation of [the simple lists](DERIVATIVE-LIFTS.md). By the projective reduction we may use an affine cycle of four-lists, with distinguished position $0$, of zero projective image as a chain. Work before the diagonal relation. Positions are actual points of $T=E(\overline{\mathbb Q})$. Lift to a literal cycle of zero projective image by the odd projector on the normalized lists. This works since the remaining group after fixing the distinguished point is finite and both differentials and projections commute with its action.

Split the chain into differences of representatives of a single projective list. For each difference choose a degree-two series of a common sum for both terms. There are degree-two functions in this series taking the specified finite values. Indeed projective equivalence of the two label lists is precisely change of target coordinate. A cone at a fresh position, with the values supplied by the two functions, replaces this difference by three others on the new triangles. The errors in this substitution are boundaries of actual affine five-lists interpolating in degree two.

Fix $x\ne0$ with $2x=0$. We show that all triangles can be made to contain $x$. Keep any that already do. For a difference on $0,i,j,k$ missing $x$, take a fresh point $t$ and cone as above with common sum $p$. In the replacement with positions $0,i,j,t$ use the companion sum
$$
                     q=i+j+t-p .
$$
The values on all four positions are unchanged for each of the two lists. The functions with sum $q$ have no pole at $x$ for general $t$. To see this keep the three labels at $0,i,j$ fixed. The pole pair is the residual pair at $i+j-q$ in the fixed cubic pencil given by those three labels, by [the residue calculation](FINITE-COMPANIONS.md#2-pencils-and-companions-from-labels). Only finitely many of the residual pairs can contain $x$. Use this for both choices of labels. It applies at every use of a variable companion below.

For the cone at $x$ with this new series we need $q\ne x,x+i,x+j,x+t$. The only exclusion not achieved for general $t$ is $i+j-p=x$. In this case $q=x+t$. Cone again, at another fresh $s$ with sum $q$. On the new triples $a,b,s$ with $a,b$ chosen from $i,j,t$, use the companion $a+b+s-q$. The corresponding exceptional condition would be $a+b-q=x$. For $a,b=i,j$ this is excluded by the choice of $t$. For $i,t$ or $j,t$ it requires $i=2x$ or $j=2x$, both impossible. Choose $s$ to meet all remaining finite exclusions including the pole tests. We can now cone at $x$. This argument applies to every retained pair of the original three positions, and uses only finitely many choices.

The resulting affine cycle still has zero projective image. Average it with its negative under inversion, using that $-x=x$. Thus we have an actual odd chain entirely of lists
$$
          [0,x,y,z\mid 0],\qquad \text{labels }(0,1,a,b).          \tag{1}
$$
Here the entry after the bar denotes the point at zero. The normalization makes the scalar labels actual values since they were taken up to affine transformation. The points $y,z$ are any two distinct elements outside $\{0,x\}$ and $a,b$ are any two distinct elements of $K=k\setminus\{0,1\}$, $k=\overline{\mathbb Q}$. Conversely **every** such four-list is allowed by [four-entry interpolation](FINITE-LIFT.md#3-every-four-list-is-interpolable).

## 2. Two scalar indices and the equations

Use coordinates
$$
             c=\frac ba,\qquad r=\frac{1-1/a}{1-1/b}.
$$
The second is a projective cross ratio. The map $(a,b)\mapsto(r,c)$ is a bijection from ordered distinct elements of $K$ to ordered distinct elements of $K$, with
$$
          a=\frac{r-c}{c(r-1)},\qquad b=\frac{r-c}{r-1}.           \tag{2}
$$
Interchange of the last two positions sends $(r,c)$ to $(1/r,1/c)$. Denote this involution on coefficient arrays by $\tau$.

Let $R$ be the space of finitely supported rational arrays on distinct $(r,c)$ with zero sum at every fixed $r$ and at every fixed $c$. Let $D:R\to\mathbb Q[K]$ collect the coefficients at the first label $a$ of (2). For $A\in R$, write $[y,z;A]$ for the sum of (1) with these coefficients. Then
$$
               [z,y;A]=-[y,z;\tau A].                            \tag{3}
$$

The zero sums at fixed $r$ say exactly that the projective image is zero. At fixed $c$ they say that deletion of $x$ vanishes. The two remaining required deletions read $D A$ at $y$ and $-D\tau A$ at $z$. In fact the deletion at $z$ retains the first scalar label and deleting $y$ retains the second with the opposite sign. Thus it remains exactly to require zero total output at every vertex $y$, in the vector space $\mathbb Q[K]$.

A finite array in $R$ is a sum of ordinary scalar rectangles. For any used pair $r,c$, choose the same fresh, distinct $r_*,c_*$ outside all indices and use
$$
        e_{r,c}-e_{r,c_*}-e_{r_*,c}+e_{r_*,c_*}.
$$
Their sum with the original coefficients recovers the array by both marginal equations. No diagonal entry was introduced.

## 3. Two families

The following two types of cycles suffice.

- **Type I.** For four distinct positions $i,j,k,l$ outside $\{0,x\}$ and one scalar rectangle $A$ in §2, take
$$
      [i,j;A]-[i,l;A]-[k,j;A]+[k,l;A].                           \tag{4}
$$
- **Type II.** For three distinct positions $i,j,k$ outside $\{0,x\}$, take
$$
                    [i,j;C]-[k,j;C],                            \tag{5}
$$
where $C$ is one of the arrays in §4. These have $C\in R$ and $DC=0$.

Both patterns are closed by §2. For the proof of generation, record coefficients $A_{ij}$ on ordered pairs of positions so $A_{ji}=-\tau A_{ij}$, using zero on the diagonal. Each edge occurs in both orders, so the chain is $\frac12\sum_{i,j}[i,j;A_{ij}]$. In particular the row total at a vertex of a single edge $[i,j;A]$ is $A$ at $i$ and $-\tau A$ at $j$.

Put $B_i=\sum_j A_{ij}$. By closure $D B_i=0$. Since the literal chain is odd and $x$ is fixed, $A_{-i,-j}=-A_{ij}$ and hence $\sum_i B_i=0$ in $R$. Take two fresh positions $h,k$. For each old $i$ subtract (5) with $j=h$ and $C=B_i$, temporarily allowing any $C\in R\cap\ker D$. The row total at $h$ is unchanged, and the total at $k$ is still zero after all the changes. Now all row sums are zero as arrays. By (3) the column sums are zero as well.

Use two more fresh positions. In the formal sum $\frac12\sum_{i,j}[i,j;A_{ij}]$ replace every term by (4) with these same fresh positions $k,l$. The extra terms cancel by the two array sums. Split $A_{ij}$ into scalar rectangles as in §2. This proves the claimed generation once we have the following description of $R\cap\ker D$.

## 4. Scalar arrays with three zero sums

Write $G=k^\times$ multiplicatively. Use the bijective change of indices
$$
     g=\frac r{r-1},\qquad h=1-\frac1c,\qquad
     r=\frac g{g-1},\qquad c=\frac1{1-h},\qquad a=1-gh.
$$
Thus $g,h,gh$ must be different from $1$. The conditions on $C$ say its sums vanish at every fixed $g$, every fixed $h$ and every fixed $gh$. The following arrays generate that kernel with exclusions. In the group ring $\mathbb Q[G\times G]$ put $X(u)=[(u,1)]$ and $Y(v)=[(1,v)]$. Use translates, by arbitrary $(g_0,h_0)$, of the two formulas
$$
\begin{aligned}
 &(X(u)-1)(Y(v)-1)-(X(v)-1)(Y(u)-1),\\
 &(X(u)-1)(Y(v)-1)(X(w)-Y(w)).
\end{aligned}                                                    \tag{6}
$$
Keep only translates where every term after expansion and collection is allowed. The formulas have at most six and eight terms respectively. They satisfy all three equations by direct substitution. This is the promised finite list of patterns, with parameters in $G$.

**First ignore the exclusions.** In fact the generation here works over the integers. In the quotient of the free abelian group on all pairs by (6), denote the image of the basis vector by $F(g,h)$. Put
$$
      L(g,h)=F(g,h)-F(g,1)-F(1,h)+F(1,1).
$$
The first formula gives symmetry. The second gives
$$
       L(u,w)+L(uw,v)=L(w,v)+L(u,wv).
$$
For a list $t$ in $G$ define a cost starting at $p$ by
$$
     C(p,())=0,\qquad C(p,(u,t))=L(p,u)+C(pu,t).
$$
It is invariant under permutation. Indeed on two successive entries $u,v$ the cost incurred before the tail is $L(u,v)+L(p,uv)$, independent of their order. This identity also shows that the cost on a list of consecutive pairs $(u_i,v_i)$ is $\sum_i L(u_i,v_i)$ plus the cost on the list of their products.

For an integral array with three zero sums, split it into its positive and negative lists of pairs with repetition. The two lists have the same multisets of first entries, second entries and products. Thus the costs on the flattened lists agree and so do the costs on the product lists. Subtracting gives equality of the sums of $L$, hence of $F$. This proves generation by finite combinations. Clear denominators for rational coefficients.

**Respecting the exclusions.** Write $C$ as a finite combination obtained above. Translate in both coordinates by fresh $s,t$ so every generator in the expression is allowed. Choose them in order so $X(s)C$ and $X(s)Y(t)C$ are also allowed. These are only finitely many inequalities. To express $C-X(s)C$, use coordinates $(h,gh)$ on the original array. It has zero sums at fixed $h$ and fixed $gh$. Split it into rectangles using a fresh row and column in these coordinates, as in §2. Choose those two indices so every corner and also its $X(s)$ translate is allowed. This is possible since each original corner and its translate is allowed, and mixed corners have only finitely many excluded values. A rectangle in these coordinates has the form
$$
              X(g)Y(h)\,(X(u^{-1})Y(u)-1)(X(v)-1).
$$
Multiplying by $1-X(s)$ gives a signed translate of the second array in (6), by factoring $X(u^{-1})$ in the middle factor. This is an allowed array by construction. The same argument exchanging coordinates treats $X(s)C-X(s)Y(t)C$. Together with the translated expression for $X(s)Y(t)C$ this proves the claim with all exclusions, and completes the theorem.

**Scope.** Types I and II require at most $4\cdot 4$ and $2\cdot 8$ terms. The two rectangle constructions here use rows of scalar or position indices. They should be distinguished from the [symmetric rectangle subgroup](MARKED-PAIRS.md#6-the-resulting-test) by which the first test is ultimately taken. The needed statement is that the indicated sums from actual switch errors bound after adding those permitted corrections. The second marked test remains independent of this reduction.

## 5. Replay

From the repository root with the Python pins in [CI](../.github/workflows/research.yml) and [RE2 at ad6b7a45](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/ad6b7a45c85e1c9db1aa1e51b7caf12da0b6ffee), run

~~~sh
python -X utf8 -IB roadmap/affine_windows.py
python -X utf8 -IB roadmap/affine_windows.py --full --engine ../Riemann-Encabulator-2
~~~

[Affine.lean](../lean/BeilinsonSoule/Affine.lean) proves the permutation argument in §4 and the array calculation in §3. The latter uses both kinds of generators directly with the same two fresh positions. In the quotient, replace each summand by its three remaining terms in (4), then use (5) on the row sums and their reversals. The scalar exclusion argument and the geometric identifications are on paper. From `lean/` run `lake build BeilinsonSoule` and `python -X utf8 -IB verify_incidence.py ../../check`.

The program expands the two scalar changes and the ordered deletion signs over $\mathbb Q$. For the rank checks it also uses finite label fields as combinatorial tests. Incidence matrices, ranks and coefficients are always rational. The columns tested are literal cycles with zero total row array. The rank test uses the equations of §2 together with that last array equation, which contains all the odd inputs. A corrupted sign must fail. These finite windows do not certify the elliptic interpolation or the proof for arbitrary positions.
