# How many short six-point fillings must be tested?

**Research note, 1 January 2027.** These are paper arguments for review. We work in the projective configuration complex of [One extra prime, pp. 11–14](../../contributions/one-prime/paper.tex). All chain coefficients are rational, including in positive characteristic. Write

$$
P_j(F)=\left(\bigwedge^j\mathbb Q[\mathbb P^1(F)]\right)_{\mathrm{PGL}_2(F)},
\qquad D(F)=\ker(d:P_5\to P_4)/dP_6
$$

with alternating deletion. An input of length at most $n$ is a sum of at most $n$ signed pentads with zero deletion. Count occurrences before any cancellations. For an input over $\mathbb F_q$, count the fewest six-tuples with rational coefficients needed to give its boundary expression over $\overline{\mathbb F}_q$. The maximum of these minima is $B_n(q)$.

The results below are as follows.

* For fixed $n$, $\sup_q B_n(q)$ equals the largest minimum at the geometric generic points of finitely many explicit schemes over $\mathbb Z$. The value $+\infty$ is allowed.
* For a budget $m\ge 1$, at most $\exp(m\log m+O_n(m))$ systems suffice to test existence of a filling. The earlier unrestricted count used $6m\log m+O_n(m)$ in the exponent. Each system still has only linearly many bounded-degree equations. The count holds across **all** characteristics together.
* The extension degree needed for a fixed budget is at most $r 4^m$ for the explicit $r$ in §4. The [Lean check](Patterns.lean) in §5 covers the finite pattern inequality.
* If $D(F)\ne0$ for some algebraically closed field, then for some fixed $n$ and every fixed $a<1$, along an unbounded sequence of prime powers,

$$
 B_n(q)>\frac{\log q}{\log\log q-a\log\log\log q}.
$$

In particular the eventual upper bound $B_n(q)\le \log q/\log\log q$ for each fixed $n$ would suffice for vanishing on algebraically closed fields. All logarithms are natural. We have **no such general upper bound**. The implication for rational $K_4^{(2)}$ needs the comparison and transfer in [the review](../one-prime/README.md#4-quantitative-route-for-arbitrary-fields). No higher-weight result follows here.

## 1. A finite list of generic inputs for each length

For each signed input list of length $l\le n$, normalize the pentads independently to $(\infty,0,1,u_i,v_i)$, inverting $u_i v_i(u_i-1)(v_i-1)(u_i-v_i)$. Partition its $5l$ signed four-face occurrences into pairs and singletons. For each pair prescribe a permutation making the signed terms cancel and impose equality of the corresponding cross ratios. For each singleton impose invariance by a specified odd permutation. These are polynomial equations after clearing denominators that are units on the chosen open. There are finitely many such diagrams. Every cycle over a field admits one because each orbit with an odd stabilizer is zero and each other orbit is an oriented rational line, and every point of each diagram gives a cycle, even if extra identifications occur.

Take all irreducible components of these finite-type schemes over $\mathbb Z$, including components confined to one characteristic. For a component $C$ let $b(C)$ be the minimum filling length over an algebraic closure of its function field, with value $+\infty$ if there is no filling. Then

$$
                         \sup_q B_n(q)=\max_C b(C).
$$

**Specialization.** At any point of an integral component choose a valuation ring in the algebraic closure of its function field dominating the local ring, by [Stacks, Lemma 10.50.2](https://stacks.math.columbia.edu/tag/00I8). The residue field contains the residue field of the chosen point and can be larger.

Use the [normalized specialization rule](../../foundation/source/campaign6/Support.md#7-a-specialization-criterion-allowing-collisions-of-auxiliary-points) in this valuation. Send an ordered list to its reduced class if in some projective frame all entries reduce distinctly, and to zero otherwise. To compare two good frames, normalize the same three entries in each. Primitive column representatives of those three have pairwise unit brackets, so both normalizations are integral projectivities of invertible reduction. This argument needs no discreteness. It proves independence of frame, including compatibility with orientation and projective equivalence.

The rule commutes with deletion from size at least five. A good list and a list with no good faces are immediate. Otherwise take a good face and a frame showing it. The extra point collides with exactly one point in the face. Deleting either member of this pair gives cancelling terms. Every other face shares at least three distinct reduced entries with the first face, so any good frame for it would preserve the collision. This is impossible.

Each input remains good by the localized coordinates. Each output contributes at most one term after specialization. A finite filling over a residue extension gives one over the algebraic closure of the point's residue field with no larger support. Indeed, record the finite orbit identifications and odd stabilizers witnessing the equality with its rational coefficients. The realization conditions are polynomial equations and nonvanishings, which have a solution over that algebraic closure by the weak Nullstellensatz. This proves the upper bound.

**Detection.** For a fixed integer $m\ge0$, having a filling of length at most $m$ over a geometric fibre is constructible. Partition the input pentads and the six-point deletion faces into projective orbit blocks. In each block record permutations to a representative and optionally an odd self-identification of the representative. Require rational linear consistency on the blocks without an odd identification. The coefficients are solved over $\mathbb Q$ independently of the field of the points. Every actual solution yields one of these finite diagrams. Conversely extra identifications preserve any witnessed equality. Thus the filling locus is a finite union of images of finite-type realization schemes by [Chevalley's theorem](https://stacks.math.columbia.edu/tag/054K).

If $m<b(C)$ the complement contains the generic point and therefore a nonempty open in $C$. Such an open has a point with finite residue field, by the [Jacobson property for finite-type algebras over $\mathbb Z$](https://stacks.math.columbia.edu/tag/00FZ). This gives $B_n(q)>m$ for some $q$. Together with specialization this proves the equality, including infinite values. One can thus look for cycles that are generically hard on a component. An isolated bad specialization of a generically short filling cannot occur.

## 2. Count only diagrams that can occur

Fix $l\le n$ normalized input pentads and suppose a shortest filling uses $j\le m$ six-tuples. Join two six-tuples if they have projectively equivalent pentad faces up to permutation, and join a six-tuple to any input pentad it meets in this sense. Every component containing a six-tuple reaches an input. Otherwise the entire component has zero total boundary on its own orbit rows and can be dropped.

Choose a spanning forest rooted at the $l$ inputs, for instance by assigning each six-tuple a parent one step closer to the input set. Order the children arbitrarily, keep the input roots in their given order and number all other vertices by traversal. The columns and their rational coefficients may be reordered together. This gives at most $4^{l+j}$ forest shapes by the parenthesis encoding with one extra root. Each edge has boundedly many markings, specifying both faces (only the child face for an input parent) and a permutation of the five inherited points.

Apply a projectivity to each child so its marked pentad literally equals the five indicated parent points in the indicated order. This can be done recursively because the parent has already been placed, and each six-tuple can be moved independently in coinvariants. A vertex adds only **one** point, written $[w:1]$ or marked $[1:0]$. Its other entries copy earlier coordinates. This is why the degree of the tests below stays bounded even for a long path. There are at most $\exp(O_n(m))$ marked forest choices altogether. The coordinates use at most $k=m+2n$ affine variables including the input.

For each pair among the $l+6j$ pentad occurrences, including self-pairs, test all $120$ permutations for projective equivalence. With $[x,y]$ the determinant of two homogeneous representatives, use

$$
    R(a,b,c;d)=\frac{[d,b][c,a]}{[d,a][c,b]} .
$$

Equality of $R$ for the fourth and fifth points in the two ordered lists is necessary and sufficient. Within-list distinctness makes all denominators units. Thus use two cross-multiplied tests per permutation and include the within-list distinctness tests. With these coordinates each bracket is a difference of affine coordinates or a constant. We obtain $s=O_n((m+1)^2)$ polynomials in $\mathbb Z[X_1,\ldots,X_k]$ of degree at most four and coefficient one-norm at most $32$. Their pattern of zero values determines all orbit blocks, signs and odd stabilizers, including coincidences between two faces of the same column.

### Counting across characteristics

For each realized set $S$ of nonvanishing tests take $P_S=\prod_{i\in S} f_i$, using the empty product $1$. Write $R_0$ for the number of such sets across **all** fields. The $2^{R_0}$ subset sums of the $P_S$ are distinct as integer polynomials. Otherwise choose a set $S$ of smallest cardinality at which two sums differ. At its witnessing point in its own field, every other differing product vanishes, since its index set is not contained in $S$. The remaining term is $\pm P_S\ne0$, even in characteristic two.

There are at most $M=\binom{4s+k}{k}$ coefficient positions. All subset sums have integer coefficients of absolute value at most $R_0\,32^s$. Hence

$$
   2^{R_0}\le (2R_0\,32^s+1)^M,
   \qquad R_0\le 2^s,
   \qquad R_0=O((s+1)M).
$$

Using $\binom{4s+k}k\le (e(4s+k)/k)^k$ gives $\log M\le m\log m+O_n(m)$ for $m\ge1$. Multiplication by the number of marked forests preserves this bound on the logarithm. The subset-sum method across characteristics is [Peter Nelson’s, Theorem 2.1](https://arxiv.org/pdf/1605.04288#page=2), extending the product method of [Rónyai, Babai and Ganapathy](https://doi.org/10.1090/S0894-0347-01-00367-8). The integral step also parallels the separation of integer multiplicities in [Zeta23, ResidueQuantization, lines 49–69](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Weighted/S2/ResidueQuantization.lean#L49-L69). Here the surviving coefficient is exactly $\pm1$, which remains a unit in every field. No analytic result on zeta zeros is assumed.

### Keeping the systems small

For each pattern pick the first representative in each block and one witnessing permutation from each member to its representative. Mark one odd self-identification where available. Discard rationally inconsistent patterns as in §1. To realize a retained diagram impose **only** the chosen identifications, the odd witnesses and distinctness within each tuple, with inverse variables for nonvanishings. Extra coincidences preserve the rational boundary equation. There is no need to impose the quadratic number of tests used in the count. This leaves $O_n(m+1)$ equations and variables, of bounded degrees and heights per equation. This is a count of sufficient systems, not a running-time estimate for finding the realized patterns.

## 3. Exclude short fillings on a large reduction

Suppose $D(F)\ne 0$ over an algebraically closed field. Clear denominators in a nonbounding cycle and repeat terms to obtain a signed list of length $n$. By §1 a generic cycle on some component still does not bound over the algebraic closure of its function field $K$. Write $k$ for the prime field and $k_0$ for its relative algebraic closure in $K$.

**A fixed model.** The field $K$ is finitely generated over the perfect field $k$. Take a separating transcendence basis $t=(t_1,\ldots,t_r)$ and a primitive element $y$ for $K/k(t)$. The standard field results here are [separable generation over a perfect field](https://stacks.math.columbia.edu/tag/030I) and the [primitive element theorem](https://stacks.math.columbia.edu/tag/030N). Since adjoining the independent $t$ preserves degrees of constant extensions, $[k_0:k]\le [K:k(t)]$. Multiply $y$ by a nonzero polynomial in $t$ to arrange that its monic minimal polynomial $G(t,Y)$ lies in $k[t,Y]$. In characteristic zero clear fixed integer denominators throughout by localization.

Write the input coordinates as polynomials in $y$ with coefficients in $k(t)$. Invert a fixed nonzero $h(t)$ so that these coefficients, the input distinctness inverses and the diagram identities of §1 all hold in the localized monic algebra defined by $G$. This uses the basis of powers of $y$ and polynomial division by the monic $G$. Thus every point of $G=0$ with $h\ne0$ gives a cycle, outside the fixed excluded primes. Over the generic parameter field every root of $G$ gives a conjugate of the original cycle.

**An exceptional polynomial.** Use the systems from §2 for budgets through $m$. Supply the root coordinates by the expressions above, imposing $G(t,Y)=0$ and $h(t)\ne0$, treating $Y$ as an unknown. Clear denominators and use inverse variables for inequations. All degrees, individual coefficient heights and numbers of monomials per equation are bounded independently of $m$, since the model is fixed. Each system has no point over $\overline{k(t)}$ by generic nonvanishing of the class.

Apply D’Andrea, Krick and Sombra, [Theorem 4.11](https://arxiv.org/pdf/1103.4561#page=63) in positive characteristic and [Theorem 4.28](https://arxiv.org/pdf/1103.4561#page=68) in characteristic zero, on the full affine space of unknowns, with $t$ as one parameter group. Omit zero equations and take any nonzero parameter-only equation directly if one occurs. Add unused unknowns to ensure at most dimension plus one equations. There are still $O(m+1)$ unknowns and equations. The product of the unknown-degrees is $\exp(O(m+1))$, the affine space has degree one and height zero, and the remaining factors in the bounds are polynomial in $m+1$. The resulting nonzero polynomial in $t$ belongs to the ideal of the equations over $\mathbb F_p[t]$ or $\mathbb Z[t]$ with the unknowns adjoined. Its degree and, in characteristic zero, its logarithmic height are at most $\exp(O(m+1))$. This works also with no parameters, when the polynomial is a constant.

Multiply these polynomials and $h$ to obtain $A_m(t)$. In characteristic zero the coefficient one-norm is submultiplicative and the number of parameters is fixed. There is a model-dependent constant $C$ such that for every $m\ge1$

$$
 \deg A_m\le E(m),\qquad
 \log\Vert A_m\Vert_1\le E(m)\quad\text{in characteristic zero},
 \qquad E(m)=\exp(m\log m+Cm).
$$

A point on $G=0$ off $A_m=0$ admits no filling within the budget, even over an algebraic closure.

**Keep the base field size.** Using a residue extension of degree as large as $\deg_Y G$ would lose a factor in the final bound. Instead let $H(t,Y)$ be the monic minimal polynomial of $y$ over $k_0(t)$. It divides $G$ over $k_0[t]$ since that polynomial ring is integrally closed and $G$ is monic. It is absolutely irreducible. Indeed $K$ and $\bar k$ are linearly disjoint over $k_0$ because $k_0$ is perfect and relatively algebraically closed in $K$ (apply the Galois intersection criterion to each finite Galois constant extension). Thus $k_0[t,Y]/(H)$ stays a domain over $\bar k$.

In positive characteristic take $q$ through powers of $|k_0|$. In characteristic zero take primes splitting completely in a fixed Galois closure of $k_0/\mathbb Q$. Apart from finitely many primes, $H$ and its monic quotient in $G$ reduce over $\mathbb F_q$ and $H$ stays absolutely irreducible. For the latter assertion, homogenize at the fixed total degree. A factorization of the homogeneous form of each possible pair of positive degrees is a finite polynomial system in the factors' coefficients. Each such system is empty over the algebraic closure in characteristic zero. Clearing denominators in a weak Nullstellensatz identity excludes only finitely many primes. Preserve total degree by excluding the prime divisors of one top coefficient as well.

For $r\ge1$, the [Lang–Weil bound for absolutely irreducible hypersurfaces](https://arxiv.org/pdf/2105.14868#page=1) gives at least $q^r-O_H(q^{r-1/2})$ rational points on $H=0$. If $A_m$ stays nonzero as a polynomial, at most $(\deg_Y H)E(m)q^{r-1}$ of them are lost, by the polynomial grid bound and monicity in $Y$. Thus $E(m)=o(q)$ suffices. For $r=0$, $K=k_0$, $H$ is linear and a nonzero $A_m$ suffices.

**Budget.** For large $Q$ set $L=\log Q$, $U=\log L$ and take

$$
 m=\left\lfloor\frac{L}{U-b\log U}\right\rfloor,
 \qquad a<b<1 .
$$

Since $\log m=U-\log U+o(1)$,

$$
 \log E(m)=L-\big(1-b+o(1)\big)\frac{L\log U}{U}.
$$

In particular $E(m)=o(Q/\log Q)$. In positive characteristic take $Q=q$. In characteristic zero the [Chebotarev density theorem for split primes](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=8) and the prime number theorem give $\gg_{k_0}Q/\log Q$ split primes in $[Q,2Q]$. The prime divisors of one nonzero integer coefficient of $A_m$ exclude at most $E(m)/\log 2$ primes. A remaining prime $q$ gives the required point. In either case $B_n(q)>m$. Since $\log q=L+O(1)$, the slack $b-a>0$ absorbs the change of scale and rounding. This proves the claimed lower bound along an unbounded sequence.

The argument gives a stronger **necessary growth rate for a counterexample**. Counting fewer diagrams does not construct short fillings of every generic cycle. That construction remains the main missing step.

## 4. A finite extension bound for exact searches

Fix a finite ground field $\mathbb F_q$ and a specific input over it. If a filling over $\overline{\mathbb F}_q$ of length at most $m\ge1$ exists, a filling of that length or shorter exists over some $\mathbb F_{q^e}$ with

$$
   e\le r\,4^m,
   \qquad r=\min\{a\ge1:q^a>(5m+2)4^m\}.
$$

The rational coefficients are unaffected by the field of the points. This is a finite stopping rule. Enumerating all extensions through that degree will usually be expensive.

Choose the forest and a consistent set of required identifications of a shortest witness as in §2. With the inputs fixed, at most $m$ affine variables remain. Take only the required orbit equations, of degree at most four, over $\mathbb F_q$. Distinctness within each six-tuple follows inductively if the new point avoids its five inherited points. Thus all the nonvanishings amount to one product $g\ne0$ of degree at most $5m$. A witness exists, so $g$ is not the zero polynomial.

Work first over the algebraic closure. The sum of the degrees of the irreducible components of the affine equation locus is at most $4^m$. To see this, start with affine space and cut each irreducible piece by any one of the equations that does not vanish identically on it, stopping a branch when all equations vanish. Each cut drops dimension by at least one and multiplies the sum of degrees by at most four by the hypersurface case of Bézout's theorem applied to projective closures. Empty branches contribute zero. This also handles arbitrarily many equations.

Of the components on which $g$ is not identically zero, take all of maximal dimension $d$ and let $X$ be the union of their projective closures. This union is Frobenius invariant and nonempty. Put $\delta=\deg X\le4^m$. The bad set $Z$ consists of points of $X$ at infinity or on the homogenized zero set of $g$. Its dimension is strictly less than $d$ and its total degree at most $(5m+1)\delta$ by the same intersection bound.

Slice $X$ and $Z$ simultaneously by $d$ successive hyperplanes defined over $\mathbb F_{q^r}$. At each step require that the hyperplane contain no current geometric irreducible component of either set. Each forbidden condition on coefficients cuts out a proper linear subspace over $\mathbb F_{q^r}$, even for a component defined over a larger field. Indeed some coordinate hyperplane misses at least one of its points. There are at most $(5m+2)\delta$ such conditions, since proper hyperplane sections do not increase the sum of degrees. The field size guarantees a choice by the union bound. Each positive-dimensional projective component has a nonempty hyperplane section of dimension one less, and each point component is removed. Thus after $d$ steps $Z$ is empty and $X$ has between one and $\delta$ geometric points. The same holds without slicing for $d=0$.

The $q^r$-power Frobenius permutes these points. An orbit of length $b\le\delta$ gives a witness over $\mathbb F_{q^{rb}}$. Its prescribed identifications still imply the entire boundary equation. No bound on a common extension containing all possible witnesses is required.

## 5. Lean verification of the pattern inequality

[Patterns.lean](Patterns.lean) checks four statements in the namespace `SixPoint.Patterns`. From the repository root, using the [lean-k-theory](../../projects/lean-k-theory/) dependencies and its pinned Lean 4.35.0 toolchain, run

```sh
cd projects/lean-k-theory
lake env lean ../../ongoing/six-point/Patterns.lean
```

* `subset_sum_injective` proves distinctness of the subset sums of witnessed products, allowing the ring map from integer polynomials to land in a different field for each pattern.
* `product_coeff_bound` bounds each integer coefficient of a product of $t$ tests by $32^t$ from the per-test coefficient one-norm.
* `exponent_card` bounds a finite set of exponent vectors of total degree at most $N$ in $k$ variables by $\binom{N+k}{k}$ using partial sums.
* `pattern_count` combines these results. Given $s$ integer polynomial tests in $k$ variables with degree at most four and coefficient one-norm at most $32$, and $R_0$ distinct sets of nonvanishing indices witnessed by field evaluations, it proves

$$
   2^{R_0}\le (2R_0\,32^s+1)^{\binom{4s+k}k}.
$$

The file prints the dependencies of all four statements. The run on 1 January 2027 reported only `propext`, `Classical.choice` and `Quot.sound`. The construction of the projective tests and the geometric, asymptotic and specialization arguments are on paper.
