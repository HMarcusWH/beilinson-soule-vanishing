# A quadratic support bound for the projected cycle

**Sharper rank range.** [Removing the top input rank](Rank.md) permits $n=d-1$ in the ordinary test and $q\le n<d$ in the residual test. The recipe is unchanged.

[Newton.simple_iff](../NewtonCircuit.lean#L60) reduces the stable primitive formulation to a **single ordinary cycle** in rank $d$. [Newton.all_iff](../NewtonCircuit.lean#L86) instead tests only [residual integral circuits](../SingleCircuits.lean) in ranks $q\le n\le d$ on determinant-one matrices. Use either formulation over algebraic closures of finitely generated fields, for all $q\ge2$ and $d\ge 2q$.

The target must be an ordinary boundary **in the displayed rank**. This remains open. The bound below controls the size of the cycle one has to fill. No bound on a chain filling it follows here.

## The recipe

Write $n\ge2$ for the input rank, $d>0$ for the degree, $m=nd$ and $N=\max(d+1,\binom md)$. Work over an infinite field. All coefficients are rational. Apply the following linear operations to a cycle $x$ in the homogeneous bar model.

1. For $1\le j\le d$ send $g$ to $j$ identical blocks $g$ followed by an identity block of size $m-jn$. Write $R_j$ for this map. Form the cycle
   $$y=\sum_{j=1}^d \frac{(-1)^{j-1}}{j}\binom dj (R_j)_* x.$$
2. For $1\le i\le d$ send each matrix in $y$ to its $i$-th exterior power, then pad with the identity to rank $N$. Call this map $L_i$. The output is
   $$T_q x=\sum_{i=1}^d c_i (L_i)_* y.$$

The matrix and the support of $x$ do not enter the coefficients. To compute $c_i$, take $X^i(1+X)^{d-m}$ through degree $d$. On polynomials of degree at most $d$ let $M$ have entries

$$M_{a b}=2(-1)^{a+b}\binom d{2a-b},\qquad 0\le a,b\le d,$$

where binomial coefficients outside the usual range vanish. Apply

$$\prod_{\substack{1\le k\le d\\ k\ne q}}\frac{M-2^k I}{2^q-2^k}$$

to this truncated polynomial. The coefficient of $X$ in the result is $c_i$. [NewtonWeights](../NewtonWeights.lean) and [newton.py](newton.py) implement this rule in different ways. The input to the matrix has zero constant term.

## Why this computes the required summand

Write $P$ for the primitive projection in stable ordinary homology and $\psi$ for the square Adams operator on its primitive part. The central equality in [compact_image](../NewtonCircuit.lean) is

$$[T_qx]_{\mathrm{stable}}=\iota_{\mathrm{prim}}\operatorname{pr}_{2^q}(\psi)P[x]_{\mathrm{stable}}.$$

* [NewtonCopies](../NewtonCopies.lean) and [NewtonDegree](../NewtonDegree.lean) give a simultaneous decomposition. On a component of additive degree $s$, every repetition $R_j$ acts by $j^s$. The generators are primitives and products of positive degrees. Indeed doubling minus twice the identity factors through the reduced diagonal followed by block sum. On products with degrees adding to $s\ge2$, that difference acts by $2^s-2$, an invertible scalar. What is left is primitive.
* [Finite differences](../NewtonDifference.lean) give $\sum_j (-1)^{j-1}\binom dj j^{s-1}=\delta_{1s}$ for $1\le s\le d$. Thus $y$ represents $P[x]$. The [rank theorem](Stability.md) lifts $P[x]$ to a primitive $u$ in rank $d$ and identifies its padding with $[y]$ in rank $m>d$.
* Pair stable primitive homology with an arbitrary rational functional $\ell$. Let $B(X)$ be the sum of $\ell$ evaluated on the exterior powers of $u$, with $X^i$ recording the exterior degree. Its degree is at most $d$, its constant term is zero and its linear term is $\ell(P[x])$. By the [block determinant](../NewtonPad.lean), the corresponding series of $y$ is $(1+X)^{m-d}B(X)$. Its first $d$ positive coefficients recover $B(X)$ by the [truncated inverse](../NewtonUnpad.lean).
* If $C$ uses $\ell\circ\psi$ in place of $\ell$, the characteristic identity for squaring and the primitive tensor rule give
  $$C(-X^2)=(1+X)^d B(-X)+(1-X)^d B(X).$$
  Comparing coefficients gives $C=MB$. [NewtonDual](../NewtonDual.lean) transports the spectral projector along this relation. Taking the linear coefficient and varying $\ell$ proves the equality. The Adams spectrum lies in the displayed range by [FramePrimitive](../FramePrimitive.lean).
* Both steps in the recipe are sums of $d$ pushforwards, so $|\operatorname{supp} T_qx|\le d^2|\operatorname{supp}x|$. [NewtonOutput](../NewtonOutput.lean) pads each exterior power to $N$. Its rank bound uses $d\le m/2$. Stability reflects boundaries since $N>d$.

## Degree four and weight two

The four repetition coefficients are $(4,-3,4/3,-1/4)$. Each input term contributes at most 16 terms to the projected cycle.

| Input rank $n$ | Output rank $N$ | Exterior coefficients $(c_1,c_2,c_3,c_4)$ |
| --- | ---: | --- |
| 2 | 70 | $(119/3,-39/2,23/3,-11/6)$ |
| 3 | 495 | $(231,-137/2,15,-11/6)$ |
| 4 | 1820 | $(2075/3,-881/6,67/3,-11/6)$ |

Run `python -IB ongoing/six-point/transport/newton.py` to check the arithmetic. [Verification details](../../../checks/2027-01-01-transport/README.md) include regeneration and negative controls. The linear systems check the coefficients only. The group homology argument is in Lean.
