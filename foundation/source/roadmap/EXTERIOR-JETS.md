# Exterior jets at the first possible number of directions

29 December 2026 · Research proof for review · [Five directions](WEB-RIGIDITY.md) · [Graph representatives](FIVE-REGULAR.md)

Here is a second proof of the five-direction result. It also distinguishes a formal solution from an algebraic one and gives a strict bound for higher exterior powers. The algebra is over a field $k$ of characteristic zero, algebraically closed in the field application.

Take $r$ formal parameters $h_i\in (X,Y)k[[X,Y]]$ with pairwise nonproportional linear parts $\ell_i$. For $p\ge2$ an exterior relation is an identity
$$
 \sum_{i=1}^r\ \sum_{1\le a_1<\cdots<a_p}
   C_i(a_1,\ldots,a_p)\ h_i^{a_1}\wedge\cdots\wedge h_i^{a_p}=0.    \tag{1}
$$
This takes place in the completion by total degree of the exterior power over $k$ of the maximal ideal. In particular products between different exterior slots are **not** taken in the power series ring. One can equivalently antisymmetrize in $p$ independent pairs of variables. All substitutions below preserve this completion. A change of coordinates in the plane and separate invertible one-variable changes of the $h_i$ preserve the problem.

Write $d=p(p+1)/2$. The following assertions concern nonzero relations.

1. One needs $r\ge d+2$. At equality the relation is unique up to scale.
2. At equality for $p\ge3$ the directions are formally equivalent to their tangent lines. In the corresponding coordinates the relation uses only $(1,\ldots,p)$.
3. At equality for $p=2$ there are two possibilities. One is the same linear model. The other is the five-term configuration in [the web calculation](WEB-RIGIDITY.md).
4. For algebraic multiplicative classes the linear model is impossible. In particular, given pairwise independent fields of transcendence degree one in a common extension of $k$, the sum of their $\bigwedge^p V(F_i)$ inside $\bigwedge^p V(P)$ is direct whenever $p\ge3$ and $r\le d+2$. For $p=3$ this includes eight directions. In degree two any relation on five directions is the stated multiple of the five-term relation.

## 1. Leading tensors

For the smallest sum $e$ of indices with nonzero coefficients, projection onto the ordered distinct degrees of a contributing tuple gives
$$
      \sum_i C_i(a)\ \ell_i^{a_1}\otimes\cdots\otimes\ell_i^{a_p}=0.
$$
After changing basis and scaling the parameters we can take $\ell_i=X+\alpha_iY$. Coefficients give all moments of orders $0,\ldots,e$ at distinct nodes, since every integer in this interval is a sum of integers between $0$ and $a_j$. The rank is $\min(r,e+1)$ by Vandermonde. Thus $r\ge d+2$. At equality the only possible first tuple is $(1,\ldots,p)$ and its coefficient vector $c$ is unique up to scale, with no zero entry. Two relations with the same $c$ coincide by the same argument. The linear model always realizes this vector.

## 2. Comparing two solutions

Suppose now that $r=d+2$ and the two lists agree through degree $m-1$, where $m\ge2$. Normalize their first coefficients to $c$. Write $P_i$ for the homogeneous degree $m$ change in parameter $i$. The coefficient tables agree at total degrees less than $d+m-1$. Indeed the first difference from changing any power raises the total degree by at least $m-1$, and the first lower discrepancy in coefficients would violate the leading tensor argument.

Choose $1\le j\le p$ with $j+m-1>p$. In degree $d+m-1$ use the tuple of $1,\ldots,p$ with $j$ replaced by $j+m-1$. This replacement has no repeated entries, and only the change in slot $j$ contributes from the first tuple. The differences in the coefficients of the new tuple multiply pure powers. After collecting them, dividing by $j$ and absorbing one multiple of $\ell_i^m$ into each $P_i$, we have
$$
  \sum_i c_i \ell_i^{d-j}\otimes
              \ell_i^{j-1} P'_i=0,\qquad
                  P_i-P'_i\in k\ell_i^m.                             \tag{2}
$$
Here we have multiplied the unaffected slots together. The sign of the permutation of slots only changes the multiple absorbed. Division by $c_i$ is allowed.

Put $b=j-1$. Suppose
$$
                       b=0\quad\text{or}\quad m+2b\le d.               \tag{3}
$$
Then $P'_i=A+\alpha_iB$ for a common pair of homogeneous forms $A,B$ of degree $m$. To see this, take the coefficients in the first factor of (2). They give
$$
     \sum_i c_i\alpha_i^k \ell_i^b P'_i=0
                  \qquad(0\le k\le n=d-b-1).
$$
For $b>0$ denote the sums with power $b-1$ by $M_k$. Thus $X M_k+Y M_{k+1}=0$ for $0\le k\le n$. It follows that $Y^{n+1}$ divides $M_0$. But $\deg M_0\le m+b-1\le n$. So $M_0=0$ and then all the $M_k$ through $k=n+1$ vanish. Iteration leaves the first $d$ moments of $P'_i$ equal to zero. Interpolate $A,B$ at any two nodes. Their affine combination satisfies these same moment equations because $\sum_i c_i\alpha_i^k=0$ through $k=d$. The remaining $d$ entries of the difference vanish by Vandermonde.

Consequently the change can be matched through degree $m$ by replacing $(X,Y)$ with $(X+A,Y+B)$ and changing each one-variable parameter by a multiple of its $m$th power. Only terms of degree at least $m$ have changed. The argument works for arbitrary original scalings of the $\ell_i$ by first rescaling the parameters.

For $m>p$ take $j=1$. For $2\le m\le p$ take $j=p-m+2$, so $m+2b=2p-m+2\le2p$. For $p\ge3$ this is at most $d$. Thus comparison with the linear model works to every order for $p\ge3$. The compositions converge coefficientwise to formal automorphisms, with identity linear terms. For $p=2$ only $m=2$ requires further work.

## 3. Quadratic changes in the plane

For $p=2$ normalize the first three linear forms to $X,Y,X-Y$. The remaining two may uniquely be scaled to
$$
          \ell_4=A X-B Y,\qquad
          \ell_5=(1-A)X-(1-B)Y.
$$
Indeed expand $X-Y$ in the basis of the last two lines. All of $A,B,1-A,1-B,A-B$ are nonzero.

The quadratic part of the list gives five binary quadratics $P_i$. The projection onto equal degrees $(2,2)$ at total order four is
$$
                        \sum c_i\,\ell_i^2\wedge P_i=0.                \tag{4}
$$
This has rank three, since three distinct squares span the space of quadratics and the $c_i$ are nonzero. Its kernel has dimension $15-3=12$. Common quadratic coordinate changes and separate quadratic changes of parameters span an eleven-dimensional subspace of it. They lie in it by applying the changes to the linear solution. To check independence, a pair of forms mapping each $\ell_i$ to a scalar multiple of its square must have components proportional to $X^2,Y^2$ respectively. Testing $X-Y$ then makes both zero.

A twelfth vector is realized by a family of actual solutions. Put $x_0=A/(A-1)$ and $y_0=B/(B-1)$. For $t\ne0$ take $x=x_0\exp(tX)$ and $y=y_0\exp(tY)$. Use the five arguments in [the five-term relation](WEB-RIGIDITY.md), taking the formal logarithm after division by the constant term and then dividing by $t$. The first three parameters are exactly $X,Y,X-Y$, and the fourth is
$$
 A X-B Y+\frac{t}{2}\bigl(A(1-A)X^2-B(1-B)Y^2\bigr)+O(3).
$$
The fifth is the third minus the fourth. The relation is obtained by taking exterior products of the logarithms of each argument and its complement with the five signs. All entries and complements are units at the point, and the identity follows by multiplicative expansion. The alternating product for each argument has a nonzero coefficient at $(1,2)$, since the ratio of the two log derivatives is $u/(u-1)$ for argument $u$, with nonzero derivative. At $t=0$ use the linear solution.

The displayed quadratic vector for $t=1$ lies outside the eleven-dimensional subspace. Its first three components vanish, so the common coordinate change would have to vanish. The fourth component is nonzero with no mixed term and cannot be proportional to $\ell_4^2$. Thus exactly one $t$ matches the quadratic data modulo the coordinate and parameter changes. Section 2 now matches all larger orders. All nonzero $t$ give equivalent models by a scalar change of variables and parameter rescaling.

**Detection for a single change.** If the first change from a solution occurs in just one parameter at order $m\ge2$ and is not proportional to that tangent form to the power $m$, the relation already fails at total order $m+2$ for five directions. Indeed in the projection $(1,m+1)$ the extra term is $2c_i\,\ell_i\otimes\ell_i P_i$. Terms available to correct it are in the span of $\ell_j\otimes\ell_j^{m+1}$. These lie in the totally symmetric tensors after polarization, whereas the extra term is totally symmetric only if $P_i\in k\ell_i^m$. Take $\ell_i=X$ to see this directly. This proves an exact order of detection for the normalized nonzero first coefficient. The shorter truncations still agree.

## 4. Returning to fields

Let $V(L)=(L^\times/k^\times)\otimes_{\mathbb Z}\mathbb Q$. Consider a nonzero relation of $p$th exterior powers on $r=d+2$ directions $F_i$. As in [the field calculation](WEB-RIGIDITY.md), work with finitely generated one-dimensional fields containing the entries, their compositum and a common good point. Choose the point also where the span of the differentials of the curve parameters has dimension equal to the transcendence degree of the compositum. The parameters together generate a subfield over which the compositum is finite separable. The formal logarithms are injective on the finite spans even over $k$, by taking residues. This holds for each curve separately after restricting to a transverse plane, since a curve parameter still has nonzero linear part. The leading-term argument on such a plane applies and detects every summand.

The whole compositum has transcendence degree two. Indeed the full leading equation, on multiplying the slots, gives a dependence of $d+2$ distinct $d$th powers with nonzero coefficients. If the lines were not in a two-dimensional vector space, choose one vector and two others so that the three are independent. There is a linear functional annihilating the last two and nonzero on the first. For each of the $d-1$ remaining vectors take a linear functional annihilating it and nonzero on the first. The product separates the selected $d$th power, a contradiction. Thus the plane calculation uses the full completed local ring on a smooth surface.

The support of a nonzero decomposable $p$-vector is its $p$-dimensional span, recovered by contraction in $p-1$ slots. This is still true when the factors are formal series, by taking a finite jet at which they are independent. In the linear model the formal coordinate $u$ on each direction and its square belong to the $k$-span of logarithms of elements of that curve field. Their differentials descend to rational one-forms on the curve. Since $d(u^2)/du=2u$, their ratio implies that $u$ is the expansion of a rational function. The exact differential $du$ has zero residues, but is a linear combination of logarithmic differentials. Vanishing residues give a relation of the divisor vectors. The kernel of a rational matrix over $k$ is generated over $k$ by rational relations, each of which makes the logarithmic differential zero after clearing denominators. Thus $du=0$, a contradiction.

In the nonlinear model each argument $f$ has both its normalized log and the normalized log of $1-f$ in the corresponding span. The ratio of their derivatives gives $f/(f-1)$ in the corresponding curve field, hence $f$ itself. This argument takes place after an invertible formal coordinate change. Undoing that change preserves the ratio of the two proportional differentials. The formal equalities of the five arguments are therefore equalities of rational functions, by injectivity into the completed fraction field. The first two functions are algebraically independent by their differentials. Proportionality of the resulting five rational tensors over $k$ is proportionality over $\mathbb Q$ by comparison of a nonzero rational coordinate.

**Four common directions.** In fact four of the five fields determine the fifth argument with the indicated ordering. To see the precise statement, take two nonzero relations with the same first four directions, with arguments $x,y,x/y,(1-x)/(1-y)$ and $x',y',x'/y',(1-x')/(1-y')$. The ratios $d\log x'/d\log x$ and $d\log y'/d\log y$ are in the first two fields. They are equal by the third direction and independence of $dx,dy$. Their common value $a$ is a nonzero constant. The same argument with the complements gives a nonzero constant $b$. Thus
$$
       \frac{a x'}{x}=\frac{b(1-x')}{1-x},\qquad
                 x'=\frac{b x}{a+(b-a)x}.
$$
Logarithmic differentiation forces $a+(b-a)x=1$ and hence $a=b=1$. Both $x'=x$ and $y'=y$ follow. Only the fifth **argument** is forced. Different overfields of transcendence degree one can contain it. Any four can be put first by relabeling the relation and applying the proved ordered classification.

## 5. Formal scope

[WebChange](../lean/BeilinsonSoule/WebChange.lean) proves the recurrence, cancellation of an arbitrary power, affine interpolation of the residual entries, the slot bound and the weighted two-line quadratic calculation. The passage from formal series to the moment equations and the field applications are on paper. [The filtered replay](WEB-OBSTRUCTION.md) treats the order-four example. For context on maximal web rank see [the note on Chern's problem](https://www.numdam.org/articles/10.1016/j.crma.2004.04.022/) and [the conic web calculation](https://arxiv.org/abs/2401.06711). Equation (1) is an exterior identity. Ordinary maximal web rank by itself does not impose this identity.

For replay run the root build and independent verification in [the Lean directory](../lean/README.md). Compare [Vandermonde in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/CoveringTowers/Exact/Deep/Vandermonde.lean), [the common parameter comparison in zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4/NativeTensor/S5.lean) and [the rational reconstruction catalogue](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Reconstruction-of-Function-Fields-from-Mod-ell-Milnor-K-Theory-October-5-2026).
