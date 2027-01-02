# Two copies and a bound on independent outputs

[Finite-field tests](Finite.md) · [Lean statement](../SpreadRank.lean) · [Proof in Sections 13 and 14](paper/Bounded-rank-cycles.pdf) · [Source comparisons](Sources.md)

Fix $q\ge2$ and $d\ge 2q$. Use the operator $T$ of the [finite-field guide](Finite.md). For $d=4$ the input group is $\mathrm{SL}_2$ and the output group is $\mathrm{GL}_5$. The operator sends a degree-four cycle to sixteen times its padded inclusion minus its padded tensor square. For $d\ge5$ the input rank is $d-1$ and the [Newton operator](Newton.md) prescribes the output. Both are defined term by term.

## A weaker finite-field obligation

[Spread.rank_iff](../SpreadRank.lean#L95) reduces the stable primitive formulation to the ground case over $\overline{\mathbb Q}$ and the following condition.

For each $q,d,m$ there are integers $N\ge1$ and $k\ge0$. For every finite field $E$ and every list $z_1,\ldots,z_N$ of ordinary input cycles over $E$, each with at most $m$ terms, there must be rational coefficients, some nonzero, and a chain $v$ over $\overline E$ satisfying

$$
\partial v=\sum_{i=1}^N c_i T_E z_i,\qquad |\operatorname{supp}(v)|\le k .
$$

Any nonzero coefficient vector is allowed. The support bound on $v$ counts every tuple used in the filling. The finite-field question is **open** even in degree four. A dependence proved after dropping new faces, or a choice of $N$ growing with $|E|$, does not meet it. The earlier uniform bound on individual fillings would give $N=1$.

The usual motivic comparison and the computation over number fields settle the ground assertion on paper. See [Gallauer, Remarks 6.7 and 6.8](https://arxiv.org/pdf/1708.00834#page=13). Both the comparison and this characteristic-zero input remain external to the kernel proof. Positive-characteristic ground fields are covered in Lean by [Bounded.algebraic](../../../projects/lean-k-theory/WeightProof/Descent.lean).

## What a failure would imply

Let $F$ be the algebraic closure of a prime field. Write $U$ for its ultrapower by a nonprincipal ultrafilter on the natural numbers, $V$ for the ultrapower of $U$, and $s:F\to U$ for the constant embedding. The two maps
$L,R:U\to V$ take $a=[a_i]$ to the constant sequence with value $a$ and to $[s(a_i)]$ respectively.

1. [TwinTensor](../TwinTensor.lean) embeds $U\otimes_F U$ in $V$. Evaluate a finite linear relation between elements of an $F$-basis at the outer index. The coefficients vanish on a common large set. [TwinSwap](../TwinSwap.lean) extends the flip to the fraction field $J$ of that tensor product. There is no assumption of a flip on all of $V$.
2. [TwinSeparate](../TwinSeparate.lean) compares the cost $B$ of filling $L_*Tx-R_*Tx$ with the least cost $A$ of filling $Tx-s_*Ty$, where the cycle $y$ over $F$ has no more terms than $x$. It proves $A\le B\le 2A$, with infinite cost when no filling exists. [Twin.circuits_iff](../TwinCircuits.lean#L87) uses just the differences between the two copies of one integral circuit, with fillings in $J$.
3. [SpreadAvoid](../SpreadAvoid.lean) proves that a nonzero difference yields an infinite sequence of cycles $x_i$ over $F$ of the original size or smaller. At stage $i$, no rational correction on the union of **all previous output supports** can bring the new output within $i$ filling terms of zero. All these cycles come from reindexing one lift. [SpreadSteps](../SpreadSteps.lean) shows that the same exclusion applies to any nonzero combination of a finite set of outputs indexed at least $i$. Use the last nonzero coefficient as pivot.
4. [SpreadFamily](../SpreadFamily.lean) uses prefixes of subsets of the natural numbers to produce $2^{\aleph_0}$ linearly independent classes in the output group modulo boundaries over $U$, without increasing the input size. [Spread.sparse_iff](../SpreadRank.lean#L83) says it suffices to exclude this many independent classes in each support size, with the ground assertion as above.
5. [SpreadRelation](../SpreadRelation.lean) transfers a bounded relation through an ultraproduct even when all its rational coefficients vary. On a common collision pattern it takes both the relation and filling coefficients from one coordinate. [SpreadClosed](../SpreadClosed.lean) specializes the result back to $F$ with the same $N,m,k$. Applying it to indices $k,\ldots,k+N-1$ contradicts step 3.

The failure of a fixed search over a restricted collection of candidate fillings gives no lower bound for the unrestricted problem without a separate completeness argument. The full rank criterion uses the ordinary differential in the target group.
