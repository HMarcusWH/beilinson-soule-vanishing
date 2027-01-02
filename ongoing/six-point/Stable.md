# A finite-field growth test for every Adams weight

1 January 2027 · Proof for review

**Status.** The reduction below leaves a quantitative estimate open. It includes higher weights and uses ordinary group chains throughout. It requires neither an identification of rank and motivic spectral sequences nor the projective comparison for weight two. The [uniform growth guide](Growth.md) describes the Lean proofs of the uniform equivalences and the [estimate through total support 29](AnchorSupport.lean). The [variable-rank proof](Full.md) provides a separate all-degree equivalence without a stability assumption. The quantitative counting and specialization arguments in §§5–6 remain on paper.

The input includes two boundary witnesses. This allows a filling test at rank $n$ in degree $n$, with the largest witness at rank $\binom n2$. Compare the [exterior interpolation test](../../foundation/source/roadmap/LINEAR-LAYERS.md#5-a-support-bound-equivalent-to-the-full-target), which takes arbitrary input cycles and uses output rank $\binom{n^2}n$. The witnesses can be very large even for short cycles.

## 1. Two finite quantities

Fix an even integer $n=2w\ge4$ and put $h=\binom n2$, $c_n=n-2^{w-1}$. Write $G_r=\mathrm{GL}_r(F)$ as a discrete group. Use unnormalized homogeneous chains $C_d(G)$ over $\mathbb Q$. A basis element is an ordered $(d+1)$-tuple modulo simultaneous **right** translation. After deletion multiply every remaining vertex on the right by the inverse of the new first vertex. Use signs $(-1)^i$ starting at zero. Keep repeated entries.

Let $\Delta,i_1,i_2:G_n\to G_n\times G_n$ be the diagonal and the two factor inclusions. Write $J:G_n\to G_h$ for block padding with the identity, and $L:G_n\to G_h$ for exterior square in a fixed ordered basis. A witnessed input is

$$
 z\in C_n(G_n),\qquad a\in C_{n+1}(G_n\times G_n),\qquad b\in C_{n+1}(G_h)
$$

with the three literal chain equalities

$$
 \partial z=0,\qquad
 \partial a=(\Delta_\#-i_{1\#}-i_{2\#})z,\qquad
 \partial b=(L_\#-c_nJ_\#)z. \tag{1}
$$

For each prime power $Q$ take inputs over $F=\mathbb F_Q$. In the output, allow matrices over $\overline{\mathbb F}_Q$ with no extension-degree restriction. Define each quantity as the **maximum over inputs of the minimum output cost**.

| Quantity | Input budget | Output and cost |
| --- | --- | --- |
| $S_{n,m}(Q)$ | Rational chains with total support of $z,a,b$ at most $m$ | Rational $u\in C_{n+1}(G_n)$ with $\partial u=z$. Count its distinct nonzero terms. |
| $M_{n,m}(Q)$ | Integral chains with $\lVert z\rVert_1+\lVert a\rVert_1+\lVert b\rVert_1\le m$ | Integral $u\in C_{n+1}(G_n)$ with $\partial u=Dz$ for some positive integer $D$. Count $\lVert u\rVert_1$, including repetitions. |

Both costs are zero for $z=0$. All maxima exist. Summing the cones at every vertex of the finite group gives an integral operator on coinvariants with $\partial H+H\partial=|G_n|$ in positive degrees. Thus both maxima are at most $m|G_n(\mathbb F_Q)|$. Even for rational inputs the minimum is an integer in this finite range. In the mass problem the multiple $D$ is free, but if $z\ne0$ then $D\lVert z\rVert_1\le(n+2)\lVert u\rVert_1$. All coefficient computations take place in characteristic zero.

**Example in degree four.** Here $h=6$ and $c_4=2$. The exterior witness fills $L_\# z-2J_\# z$ in $G_6$, and the desired output fills $z$ in $G_4$. The input has no pentads or projective orbit quotient. A measurement of the [six-point support function](../one-prime/README.md#4-quantitative-route-for-arbitrary-fields) does not give either of these costs.

## 2. The reduction

Use the standard comparison with rational Quillen K-theory described in §3. The following statements are equivalent.

1. For every field $F$, $q>0$ and $d\ge2q$, one has $K_d(F)_{\mathbb Q}^{(q)}=0$.
2. For each fixed even $n\ge4$ and $m$, both costs are bounded independently of $Q$.
3. For each such $n,m$, eventually through prime powers,
   $$S_{n,m}(Q)\le \frac{\log Q}{n\log\log Q}.$$
4. For each such $n,m$, eventually through prime powers,
   $$M_{n,m}(Q)\le \frac{2\log Q}{n\log\log Q}.$$

In either growth condition it even suffices to have the bound on a set of primes of natural density one among primes, together with the bound for **infinitely many** $Q=p^{k!}$ for each fixed prime $p$. These sets may depend on $n,m$. The density condition handles characteristic zero. The factorial subsequences handle constant fields of arbitrary finite degree in positive characteristic.

The thresholds in 3 and 4 come from different counts. In degree four they give respectively $1/4$ and $1/2$ times $\log Q/\log\log Q$. Neither constant is asserted optimal. The unproved part is to obtain a bound of this size for **all** witnessed inputs at each fixed budget.

## 3. Why the two witnesses suffice

In positive degrees rational stable primitives identify with rational Quillen K-theory by the plus construction and rational Hurewicz map. Under this identification the second Adams operation on a primitive represented at rank $r$ is induced by tensor square minus twice exterior square. See the [stable weights manuscript](../../projects/lean-k-theory/paper/main.tex), §1, and [Weibel, IV, §§1, 5](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.IV.pdf). Use the usual rational Adams decomposition for fields, so the $2^q$-eigenspace of $\psi^2$ is weight $q$.

Suppose $d\ge2q$ and $x\in K_d(F)_{\mathbb Q}^{(q)}$ is nonzero. Weight one in this range is covered by [WeightProof.weight_one_field](../../projects/lean-k-theory/WeightProof/Fields.lean). Put $s=d-2q$. Successively multiply on the left by unit classes $[t_1],\dots,[t_s]$ for fresh rational variables. Each raises degree and weight by one. The residue at $t_i=0$ recovers the preceding class by the localization module formula, since the preceding class is constant in $t_i$. See [Weibel, V, §6.7](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf#page=43) and the [uniformizer calculation](../../foundation/source/roadmap/TRANSLATE-BOUND.md#2-local-and-curve-facts). This produces a nonzero class of degree $n=2(d-q)$ and weight $w=d-q$. It stays nonzero over an algebraic closure by finite-extension transfer and continuity. Thus it suffices to test the diagonal over algebraically closed fields.

Over an algebraically closed field the homology of $G_n$ through degree $n$ is stable by [Nesterenko and Suslin, §3, Theorem 3.25 and the stability statement](https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=1233&wshow=paper). In particular $G_n\times G_n$ is stable in degree $n$ by rational Künneth. Choose a representative $z$ of the diagonal class at rank $n$. The primitive equation holds in homology already at that rank, giving $a$.

For a primitive class $x=[z]$, push its diagonal identity through $(g,h')\mapsto g\otimes h'$. Each factor restriction is conjugate to the sum of $n$ copies of the defining representation. A block sum acts additively on a primitive by the same diagonal identity. Thus the stable tensor-square image is $2n x$, and

$$
 (\psi^2-2^w)x=-2\big([L_\#z]-c_n[J_\#z]\big).
$$

Since $h\ge n$, stability at rank $h$ gives the witness $b$ for a weight-$w$ class. Conversely, (1) gives a primitive of that weight after stabilization. Its vanishing is equivalent to an ordinary filling at rank $n$. All witnesses are finite by definition of the chain spaces. This argument uses stability over **infinite** fields only.

**Formal scope.** The bar convention and the primitive identity come from HMarcusWH/math at [0364b3e, Slat](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Slat.lean#L5-L77) and [pfwd_pair](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Slat/Homology.lean#L114-L125). The scalar computation also follows by applying [Linearizes.leib](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Stable/Stable.lean#L181-L195) to two copies of the standard representation using [Modular.over_field](../../projects/lean-k-theory/WeightProof/Fields.lean). The local project proves [Integral.sq_compat and psi_ι](../../projects/lean-k-theory/WeightProof/Tensor.lean), [all_fields_iff](../../projects/lean-k-theory/WeightProof/AllFields.lean) and [Specialization.closure_all](../../projects/lean-k-theory/WeightProof/Specialization.lean). Its [existing chain test](../../projects/lean-k-theory/WeightProof/Certificates.lean) allows padding and retains the tensor term. The comparison, products, residues, rank stability and quantitative implications used here are paper inputs or arguments.

## 4. Uniform bounds from vanishing

[Compact.lean](Compact.lean) and [Equivalence.lean](Equivalence.lean) formalize the fixed-rank argument in this section and its converse. They use simultaneous transfer on the rational spaces of input coefficients. [Elimination.lean](Elimination.lean) provides the quantitative conversion between the two uniform bounds.

Assume statement 1. For any **fixed** integral coefficient lists for $z,a,b$, the conditions (1) and the existence of an output with cost at most $j$ are first-order field conditions. Enumerate equality patterns of the finitely many tuples after taking orbit representatives. Matrix inverses can be witnessed by auxiliary matrices. For rational outputs retain precisely the patterns with a consistent linear system over $\mathbb Q$. For integral mass enumerate signed occurrences and, when $z\ne0$, the bounded positive multiples $D$. This never encodes arbitrary rational arithmetic in a finite field.

If the lengths needed over the algebraic closures were unbounded, take a nonprincipal ultraproduct of those closures along examples needing successively larger outputs. By Łoś's theorem this gives an algebraically closed field satisfying (1) with no finite output. Section 3 gives a rational filling there, and clearing its denominators gives an integral filling of a positive multiple. This contradiction proves uniformity for each fixed coefficient list and hence for bounded integral mass.

For the rational support budget, fix the equality pattern of all terms in the three input equations. Their coefficient vectors form the kernel of a fixed integer matrix over $\mathbb Q$. Choose a rational basis and scale each vector to integral entries. Apply the preceding argument to these finitely many lists and add the bounds when taking linear combinations of the outputs. There are finitely many input patterns. This gives statement 2, which implies 3 and 4.

## 5. Counting possible short fillings

Suppose statement 1 fails. By §3 take a witnessed nonboundary over an algebraically closed field and multiply $z,a,b$ by a common positive integer to make all coefficients integral. Fix $m$ large enough for both input budgets. Write $z$ with $t\le m$ distinct terms of nonzero coefficient. We will preserve these distinctions in the specializations below.

For a proposed filling, every face equality in the following diagrams means equality of ordered tuples modulo simultaneous right translation. It has a system of bounded-degree equations using a common right multiplier and its inverse. Each diagram of length $j$ uses $O_{n,m}(j+1)$ variables and equations. This is possible even for a block with many faces by equating each to one chosen representative. Extra coincidences are harmless when an equality of chains has already been certified.

### Rational support

Use a filling of minimum support $j>0$. Its $j$ boundary columns are linearly independent over $\mathbb Q$. Otherwise a multiple of a dependence eliminates a nonzero coefficient. Thus the $(n+2)j+t$ face and target occurrences have at least $j$ distinct row blocks, even when some faces of a simplex cancel internally.

Make one vertex for each column and one root for each target row. Join columns sharing a face row and join them to the corresponding root for each target row they meet. Every component meets a root, since a rootless component could be dropped. Choose a spanning forest with exactly one designated root per tree, for example by shortest paths to the root set. Order the children and record the incident face slots on each edge. The roots have fixed labels and each column is named by its position in the forest. Ordered forests and slot choices cost $\exp(O_{n,m}(j+1))$ possibilities by the balanced-parenthesis encoding.

These $j$ identifications reduce the number of occurrences to $N=(n+1)j+t$. Indeed each attaches one new vertex by one previously unused child slot, even if a parent slot is used repeatedly. The number of ways to partition these occurrences into at least $j$ blocks is at most

$$
 \sum_{r=j}^N \frac{r^N}{r!}
 \le \exp\big(n j\log j+O_{n,m}(j+1)\big).
$$

Here $r!\ge(r/e)^r$ and $N-r\le nj+t$. Keep a partition only when the signed sums for all rows give a consistent rational linear system with target $z$. No coefficient height occurs in the field equations.

### Integral mass

Use a solution of minimum integral mass $j>0$, expanded into $j$ signed copies. Mark every face in a target row with its row index. Its signed counts must give a common positive integral multiple of the target coefficients. Pair the remaining occurrences within each row with opposite signs. On the signed copies take the multigraph of these pairs, loops allowed. Every component contains a mark, since removing an unmarked component would preserve $Dz$ at smaller mass.

In a component with $s$ copies, root a spanning tree at a marked copy and order its children. The tree, signs, slot choices and marks cost $\exp(O_{n,m}(s))$. After removing $2(s-1)$ tree slots and at least one mark, at most $ns+1$ slots remain to be paired. There are at most $(ns+1)^{(ns+1)/2}$ pairings. Their logarithm is at most $(n/2)s\log s+O_n(s)$. Sum over the components using $\sum s\log s\le j\log j$. The ordered component sizes cost at most $2^j$ compositions. This proves the claimed factor of two for **mass**. Rational coefficients of different magnitudes do not in general admit these pairings at the same support cost.

For either metric let $A=n$ for support and $A=n/2$ for mass. Counting all lengths up to $j$ gives at most

$$
 \exp\big(Aj\log j+O_{n,m}(j+1)\big) \tag{2}
$$

systems. Every minimum filling of size at most $j$ is represented by one of them. Every solution of a retained system supplies a filling, even after further coincidences of rows.

## 6. Specialization without a residue-degree loss

We give details since a residue extension of degree $e$ in the [original growth argument](../../contributions/one-prime/paper.tex) would divide the threshold by $e$.

Let $K$ be generated over the prime field by the fixed input entries. The cycle survives over $\overline K$, since any filling there would extend to the original field. Take $k$ to be the algebraic closure of the prime field **inside** $K$. This is a finite extension of the prime field, hence perfect. Choose a separating transcendence basis $T$ of cardinality $r$ for $K/k$ and a primitive element $y$ for $K/k(T)$. Its irreducible equation, cleared of denominators and made primitive, is an absolutely irreducible polynomial $f(T,Y)\in k[T,Y]$, since $K/k$ is regular. For the trivial extension use $f=Y$.

After inverting one nonzero polynomial $g(T)$, the leading coefficient of $f$ in $Y$ is a unit. The input entries, their required inverses and inverses of chosen nonzero entry differences distinguishing the target terms are regular on this chart. To see this, express each of the finitely many elements in the power basis of $y$ and clear its $T$-denominators. The equalities certifying (1) hold there since the localized algebra embeds in $K$. In characteristic zero take an integral primitive element for the number field $k$, include its monic equation, and clear the finitely many integer denominators as well. Products over the conjugates of $g$ and a fixed integer factor suffice for the localization over $\mathbb Z[T]$. The identities persist on this model by monic reduction in the two generators and inversion of the fixed denominators. In positive characteristic work directly over $k$.

For each diagram include the model equations with $T$ as parameters, treating the algebraic generators and any needed inverses as variables. The system has no point over the algebraic closure of the parameter fraction field. Every choice of the generators there is an embedding of $K$ and would transport a filling back to $\overline K$. With $n,m$ and the original model fixed, the equations have bounded degrees and, in characteristic zero, bounded logarithmic heights. Use the parametric Nullstellensätze of [D’Andrea, Krick and Sombra, Theorems 4.11 and 4.28](https://arxiv.org/pdf/1103.4561#page=63) on affine space. Discard zero equations and use any nonzero parameter-only equation directly. Adding unused variables ensures that the number of equations is at most the dimension plus one. The product-of-degrees bounds give a nonzero parameter polynomial for each diagram, vanishing on any specialization admitting this diagram, with degree and, over the integers, logarithmic height at most $\exp(O(j+1))$. One can adjoin an unused parameter when $r=0$ and take a nonzero coefficient of its powers in the resulting identity.

Multiply all these polynomials and the fixed localization factor. By (2) the product $P_j(T)$ satisfies

$$
 \deg P_j,\quad \log\lVert P_j\rVert_1
 \ \le\ \exp\big(Aj\log j+O(j+1)\big), \tag{3}
$$

where the second bound applies over $\mathbb Z$ and uses the coefficient one-norm. The parameter count is fixed, so the passage from height to logarithmic one-norm for each factor is absorbed by the bound. Any specialization off $P_j=0$ has no filling of cost at most $j$, even over an algebraic closure.

For large $X$ take

$$
 j=\left\lfloor\frac{\log X}{A(\log\log X-\tfrac12\log\log\log X)}\right\rfloor .
$$

Since $\log j=\log\log X-\log\log\log X+O(1)$, the right side of (3) is $o(X/\log X)$. Also $j>\log Q/(A\log\log Q)$ throughout $X\le Q\le 2X$ for large $X$. This small margin justifies the non-strict inequalities in §2.

* In characteristic $p$, put $X=Q=p^{\ell!}$ with $\ell$ sufficiently large. Then $\mathbb F_Q$ contains $k$, and $P_j$ remains a nonzero polynomial.
* In characteristic zero use primes $Q\in[X,2X]$ splitting completely in a fixed Galois closure of $k/\mathbb Q$. By [Chebotarev in its natural-density form](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=8) and the prime number theorem, these number $\gg_k X/\log X$. A single nonzero coefficient of $P_j$ excludes only $o(X/\log X)$ primes by (3). Outside a fixed finite set the reduction of $f$ at a chosen place above $Q$ stays absolutely irreducible and of the same degree. Indeed homogenize at the fixed degree. The reducible forms lie in the finite union of the closed images of the projective multiplication maps of complementary positive degrees. Exclude the finitely many places of the fixed model meeting this locus or losing degree. We can therefore choose $Q$ even inside any prescribed density-one set of primes.

If $r\ge1$, the resulting hypersurface has $Q^r+O_f(Q^{r-1/2})$ rational points by the uniform [Lang–Weil estimate, e.g. Cafure and Matera, Theorem 5.2](https://arxiv.org/abs/math/0405302). At most $O_f((1+\deg P_j)Q^{r-1})$ are over $P_j=0$. For the latter bound, use the polynomial grid bound and the fixed degree in $Y$ where the leading coefficient is nonzero. Where all coefficients of $f$ in $Y$ vanish, the base locus has codimension at least two by absolute irreducibility and positive $Y$-degree. It has $O_f(Q^{r-2})$ points when $r\ge2$ by the affine degree bound, and is empty when $r=1$. Even counting every $Y$ there gives $O_f(Q^{r-1})$. Equivalently, apply Bézout and the affine degree bound directly to the proper intersection with $P_j=0$. If $r=0$, the model has $f=Y$ and the nonzero constant $P_j$ excludes no point.

We obtain a witnessed input over $\mathbb F_Q$ with cost above the bound in §2. For a fixed positive-characteristic failure this happens at every sufficiently large factorial exponent. For a characteristic-zero failure it happens on a positive proportion of primes in every sufficiently large dyadic interval. This contradicts either growth condition, completing the reduction.

## 7. What remains

For a fixed $n,m$ the finite-group cone gives a polynomial bound in $Q$ with exponent $n^2$. [Survivors.log_twenty_one](Survivors.lean) proves the rational logarithmic bound for total support at most 21. Writing $q=n/2$, [Survivors.log_outside](Survivors.lean) proves the growing range in the [support table](Growth.md). At every $q\ge2$ a one-term exterior witness is covered at arbitrary input size. For the remaining budgets it suffices to fill the [surviving integral circuits](Circuits.md). The uniform estimate on this family remains open. A degree-four argument by itself would still leave the diagonal tests in every larger even degree.

## 8. Lean verification of the exterior reduction

[Tensor.lean](Tensor.lean) uses the frozen [stable weights project](../../projects/lean-k-theory/README.md) with Lean 4.35.0. From the repository root, with the project's pinned dependencies installed, run

```sh
cd projects/lean-k-theory
lake build WeightProof
lake env lean ../../ongoing/six-point/Tensor.lean
```

All eight theorems under `WeightProof.ExteriorWitness` elaborate. The eight `#print axioms` commands report only `propext`, `Classical.choice` and `Quot.sound`. The parameter named `w` in Lean is the weight **minus one**, so the rational scalar there is `(r : ℚ) - 2^w`.

| Lean theorems | Scope |
| --- | --- |
| `tensor_primitive`, `eigen_iff` | On a primitive class over any field, tensor square acts by $2r$. The weight equation is equivalent to the exterior-square equation. |
| `stable_defect`, `padded_iff` | At any common rank at least $r$ and $\binom r2$, the exterior difference vanishes stably exactly when the weight equation holds. The witness may require further padding. |
| `vanishes_iff`, `all_fields_iff` | For one positive weight, and then for the entire stable primitive proposition after removing weight one, replace the original tensor defect by the exterior difference. These equivalences need no stability hypothesis. |
| `fixed_iff`, `fixed_vanishes_iff` | Remove padding when the primitive stabilization maps have the stated injectivity and bijectivity. The second theorem concludes an equivalence with a boundary implication at the actual two ranks. |

The file uses the original `Primitive` type, whose defining conditions are precisely the cycle and diagonal witness in (1). The fixed-rank theorems assume the indicated stabilization facts. They do not prove them or supply a filling algorithm.

## 9. A finite check in degree four

From the repository root run

```sh
python -B ongoing/six-point/bar.py
```

[bar.py](bar.py) checks (1) and $\partial u=Dz$ with exact rational coefficients. Pass `verify(n, base, z, a, b, u, multiple=D, extension=E, root=image)` the chains as lists of pairs of an integer or `Fraction` and an ordered tuple of vertices. Each vertex is a square matrix in row order, or a pair of matrices for $a$. Use [Field](field.py) values for the base and optional extension. The root encodes the image of the base generator. Omitting the extension keeps the output over the base. The checker validates matrix ranks, entries and inverses, collects translated tuples and returns the costs of the supplied chains. For $D>1$, divide $u$ by $D$ for the rational output at the same support. Mass is reported only when all four collected chains have integral coefficients.

The function `example()` builds a fixed test over $\mathbb F_3$ from two ordered 5-simplices of permutation matrices whose final faces cancel. It gives the other ten faces by permutations, and computes exterior permutations with their signs independently of the checker's $2\times2$ minors. The product and exterior witnesses are the corresponding differences applied to the two simplices. The output is translated on the right by $\alpha I$ over $\mathbb F_9$ with $\alpha^2=-1$ to exercise normalization. It already descends to the prime field. No extension is necessary for this input.

The collected input support is 20 and its mass is 22. For $D=3$ the supplied output has support 2 and mass 6. Dividing by three gives a signed integral filling at $D=1$. Both minima for **this input** equal two since one 5-simplex has only six faces and the target has ten distinct rows. This lower bound survives every extension because head-one representatives over the base remain distinct. The replay also checks rational coefficients with denominators divisible by three, verifies that repeated vertices are kept and independently perturbs each of $z,a,b,u$ by three on one term. All four perturbations must fail. The construction begins with a known filling and exercises verification only.
