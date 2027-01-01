# Finite fields and a single ordinary cycle

[Equivalent formulations](../FieldFinite.lean) · [Determinant one](../FieldSource.lean) · [Circuit cost](../FieldCircuit.lean) · [Reflection](../FieldClosure.lean) · [Verification](../../../checks/2027-01-01-transport/README.md)

## The open estimate

Fix $q\ge2$ and $d\ge 2q$. For any finite field $F$, give every bar chain rational coefficients. For each input support limit $m$, seek a number $B(q,d,m)$ that works over **every** finite field.

| Degree | Input | Prescribed output | Output rank | Terms per input term |
|---|---|---|---:|---:|
| $d=4$ | Ordinary cycle on $\mathrm{SL}_2(F)$ | [Two-term difference](Plane.md) | $5$ | at most $2$ |
| $d\ge5$ | Ordinary cycle on $\mathrm{SL}_{d-1}(F)$ | [Newton projection](Newton.md) after inclusion | $\max(d+1,\binom{d(d-1)}d)$ | at most $d^2$ |

The output must be the full boundary of a degree-$(d+1)$ chain of support at most $B(q,d,m)$ in the displayed rank. There is no auxiliary chain in the input. All matrices act on the right in the homogeneous bar model. A row is an orbit modulo simultaneous translation. Include rows away from the support of the prescribed output in the boundary check.

[FieldFinite](../FieldFinite.lean) proves that each of the following estimates for all allowed indices is equivalent to stable primitive Beilinson–Soulé.

* **all_iff** allows the filling matrices to lie in the algebraic closure of the finite field and asks for the bound only on integral circuits. Here a circuit spans the cycle kernel on its support. Use the integral normalization [price](../OneIntegral.lean). The finite extension needed for an individual filling may depend on the input.
* **exact_iff** asks for the bound on all rational cycles and requires the filling matrices to lie in the finite field itself.
* **uniform_iff** asks for the same estimate over all fields with the filling in the input field.

For degree four alone, [four_iff](../FieldFinite.lean) gives the equivalence with the first estimate without any higher-degree assumption. In degree at least five the implication from each individual estimate to vanishing uses earlier weights. The full equivalences include the induction.

## Why this works

The operators [square](../FieldSquare.lean) and [newton](../FieldNewton.lean) are linear on chains and natural for arbitrary commutative rings. This includes products of fields, where the proofs use only matrix entries and polynomial representations. The determinant-one subgroup over such a product maps onto the corresponding subgroup over the ultraproduct. Lift an invertible matrix, then replace the exceptional coordinates where its determinant differs from one by identity matrices. [FieldSource](../FieldSource.lean) proves all the equality and lifting statements needed for this step.

If all outputs bound, a sequence of putative exceptions with one input budget can be lifted to a common finite list of simplices in the product. The coefficients may vary. Every identification among the finitely many faces holds in the ultraproduct exactly when it holds on a large set of indices. Thus the cycle equation transfers for all rational coefficient vectors simultaneously. On the finite output support, choose a basis for the subspace that consists of boundaries in the ultraproduct. Fill each basis element, lift the union of the supports, then transfer the equations on this enlarged list. This gives one common bound on a large set of indices, contradicting the exceptions. See [uniform](../FieldProblem.lean).

In the reverse direction, support-$m$ cycles decompose into at most $m$ integral circuits with rational multipliers. A bound $k$ for those circuits costs at most $mk$ for the original cycle. Embed the countable algebraic closure of a finitely generated field in an ultraproduct of finite fields. Lift the input, use the circuit estimate and pass to the ultraproduct of the algebraic closures. Bounded support permits fixing the collision pattern of all faces, including new ones, then taking the rational coefficients from one good coordinate. Specialize back to the original algebraically closed field, which preserves the filling. [solve_generated](../FieldClosure.lean) includes this last step.

At a first failing weight the determinant correction on a finite cover is invisible to detection. Use [special_rank](../FieldNewton.lean) to test rank $d-1$ and [square_iff](../FieldSquare.lean) in degree four. This completes the proof of equivalence.

The estimate itself is unproved. A separate filling over each finite group is automatic by averaging, with a support cost that can grow with the size of the group.

## A different route and its convergence issue

The [rational descent manuscript](../../../foundation/papers/Rational-descent/main.tex) gives a second question in characteristic zero. In its notation, $H_m(W_{\log})$ for $m\ge2$ computes the weight-two group after scalar extension. The augmented Čech rows for arbitrary differential forms are exact. Passing directly to de Rham cohomology and applying a weight argument would require a comparison for the total complex with **finite** support.

Here is a counterexample to that formal move. Take basis vectors $a_i$ of bidegree $(i+1,i)$ and $b_i$ of bidegree $(i,i)$ for $i\ge0$. Use total degree equal to second minus first. Put $h(a_i)=b_i$ and $v(a_i)=-b_{i+1}$, with both maps zero on the $b_i$. Every horizontal row is exact and the maps anticommute. Yet $b_0$ is not a boundary in the direct sum total complex. The sum of coefficients on the $b_i$ annihilates each $b_i-b_{i+1}$ and takes value one on $b_0$. An infinite product totalization would allow the primitive $\sum_{i\ge0}a_i$.

This example concerns the formal argument. For the actual cover, a useful replacement would be an upper bound on the transcendence degree required by all successive corrections, or an explicit argument producing a last correction. The finite-field proof above uses only a finite number of rows for each fixed input support.
