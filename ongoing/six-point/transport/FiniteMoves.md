# Two lists and a single finite group

[Comparison](Comparison.md) · [Weaker test allowing infinite groups](Routes.md) · [Single degree](Degrees.md) · [Exact remaining statement](../HornCriterion.lean)

**Open implication.** The number of input lists can be fixed at two. Their common matrix size remains arbitrary. After stabilization and a common auxiliary summand, can the face identifications on the two lists be chosen from one coset of a finite group whenever this is possible on their Adams difference?

The [earlier one-simplex construction](../../../foundation/source/roadmap/ONE-SIMPLEX.md) encodes a bar cycle by a relative class with finite face groups. [Finite faces](../../../foundation/source/roadmap/FINITE-FACES.md) uses exact representation groups. Here we retain signed bases and work with the [rational group completion](Comparison.md) throughout. The result is a necessary and sufficient condition on finite matrices with no hypothesis about smaller weights.

## Input and output

Write $P_n$ for the group of signed permutation matrices. In degree $d>0$ the two lists $A,B$ each consist of $d+1$ invertible $n$ by $n$ matrices over $F$. For each $i=0,\ldots,d$ set

$$
C_i(A,B)=\bigcap_{j\ne i} A_j^{-1} P_n B_j .
$$

Call them **matched** when every $C_i$ is nonempty. This is [Paired](../HornPair.lean). A choice $g_i\in C_i$ identifies every vertex left after deleting $i$. The choices need not agree. For any fixed $j$, the differences $g_i g_l^{-1}$ for $i,l\ne j$ lie in the same finite subgroup $A_j^{-1}P_n A_j$. The issue is the simultaneous choice across all $j$.

For two stable lists $a,b$ write $E(a,b)$ for the following assertion.

* Choose a positive integer $k$ and a common list $U$.
* Form $X=U\oplus a^{\oplus k}$ and $Y=U\oplus b^{\oplus k}$, allowing change of representatives and identity padding. Take the same rank for $X,Y$.
* Choose a finite subgroup $H$ and a matrix $v$ such that $C_i(X,Y)\cap H v$ is nonempty for **every** $i$.

All these choices are existential. An added copy of $U$ occurs on each side. Its own faces and all the cross-block possibilities must be retained. [Possible](../HornOrbit.lean) encodes the condition via a representation of a finite group, which has finite image.

For each matched input define

$$
D_q(A,B)=A^{\otimes 2}\ \oplus\
(\Lambda^2B)^{\oplus 2}\ \oplus\ B^{\oplus 2^q}.
$$

The [equivalence](../HornCriterion.lean) for an individual field, degree and weight is

$$
\mathcal K_d(F)^{(q)}=0
\quad\Longleftrightarrow\quad
\forall A,B\ {\rm matched},\
E(D_q(A,B),D_q(B,A))\Rightarrow E(A,B).
$$

For the full statement it suffices to take $q\ge2$, $d=2q$ and $F$ the algebraic closure of a finitely generated field. The Lean parameter is $d-1$. The hypothesis on $D_q$ asserts that the difference of the original lists is in the required eigenspace. It does not assert that this class is zero.

## Proof of the equivalence

1. [Normalize](../HornMoore.lean) a representative so every individual deletion vanishes. For a bounding chain one can clear every face except the last, whose sign is absorbed into the chain. The [correction formula](../HornCorrection.lean) includes the old boundary term. This is essential for the second assertion.
2. [Clear denominators](../HornFraction.lean) to obtain the difference of two objects under direct sum. Equality in the rational group completion can be [realized](../HornClear.lean) by a positive multiplicity and one common summand. To repair a particular face, lift this summand through that deletion by repeating a vertex. Add the lift to both lists. Earlier equalities [survive](../HornFaces.lean). Finally take a single rank large enough for every required equality.
3. [Make the end faces coincide with the desired pair](../HornTerminal.lean) up to a common summand and multiplicity. Suppose the last faces of an extension are $S,T$ and their difference is $k([a]-[b])$. Clear the equality $[S]+k[b]=[T]+k[a]$ by one further multiplicity $l$ and one common list $c$. Add a lift of $c\oplus kl\,a\oplus kl\,b$ to both enlarged extensions. The last faces now have the form $U\oplus kl\,a$ and $U\oplus kl\,b$ with the **same** $U$.
4. [Read off a finite group](../HornReverse.lean). If the two new vertices are $L,R$, then every face identification $g_i$ satisfies $L g_i R^{-1}\in P_n$. Thus the differences come from one conjugate of $P_n$.
5. [Return from any finite group](../HornOrbit.lean). For $g_i=h_i v$ append $h$ to the first list and $h v$ to the second for every $h\in H$. Take all these blocks together. On deleting $i$ the first block indexed by $h$ matches the second indexed by $h h_i$. The regular action permutes the summands exactly. Only the last face survives, with multiplicity $|H|$. In rational homology this proves the desired vanishing.
6. Apply both directions to the [Adams difference](../HornDefect.lean). The second Adams operation commutes with every deletion, so the normalized cycle condition needed for step 3 holds automatically.

This reduces arbitrary support to a fixed number of lists in a different complex. It supplies no bound on $k$, $\dim U$ or $|H|$. The possibility of choosing $H$ separately for each missing vertex is automatic and is insufficient.
