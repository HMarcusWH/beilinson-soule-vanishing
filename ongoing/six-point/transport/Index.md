# Reading a kernel class one degree higher

[Socket.index_form](../SlotIndex.lean#L29) is a rational homology statement for every field $F$, every $F$-vector space $V$ and every degree $d>0$. Its hypotheses include an explicit trace condition on two homomorphisms. No conjectural vanishing enters its proof.

Write $W=\prod_{n\ge0}V$. Let $G$ be the group of automorphisms of $W$ supported on finitely many initial blocks. Let $U$ be the subgroup of those elements $g$ for which $g-1$ has finite rank. Write $\pi:G\to P=G/U$.

For every linear functional $l$ on $H_d(U)$ there exists a **single** linear functional $B$ on $H_{d+1}(P)$ that works for every trace. Specifically take $\phi:J\times H\to P$, $i:H\to U$, $a\ne1$ in $J$ and a primitive $x\in H_d(H)$. Then

$$
B\bigl(\phi_*([1,a]\times x)\bigr)=l(i_*x).
$$

[Pass.trace_of_commute](../PassProduct.lean#L49) supplies a trace when $r,s:H\to G$ and $T\in G$ satisfy $\phi(a,1)=\pi(T)$, $\phi(1,h)=\pi r(h)$, $Tr(h)=s(h)T$, $r(h)=s(h)i(h)$ and $[s(H),i(H)]=1$.

## Proof map

1. [Cochains](../PassBox.lean), [relative exactness](../PassRelative.lean) and [successive corrections](../PassClimb.lean) implement the extension argument directly. The mixed bidegrees have doubling eigenvalues at least four and the functional being lifted has eigenvalue two.
2. [The transgression](../PassQuotient.lean) produces a cochain upstairs with differential pulled back from a cocycle downstairs. [The prism calculation](../PassProduct.lean) evaluates this cocycle on the product. A difference of two witnesses with the same projection is essential since the cochain upstairs can have nonzero differential.
3. [Finite rank](../SlotFinite.lean) is a two-sided ideal condition. [Simultaneous support](../SlotGrow.lean) gives an idempotent on which every operator in a finite list is supported. [Local conjugacy](../SlotMobile.lean) compares different placements without moving any cycle through infinitely many group elements.
4. [Doubling](../SlotSpectrum.lean) has the requisite spectrum on the kernel and quotient. Its eigenvalue-two projector fixes all primitives. Applying the transgression after this projector gives the formula.

[The application to general linear groups](Degrees.md) constructs the lifts, verifies the trace, and recovers the original class by restricting a finite filling. This proves an injection between adjacent degrees. The remaining vanishing assertion is open.
