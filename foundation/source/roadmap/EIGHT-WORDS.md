# The degree-four bound through eight words

29 December 2026 · Research proof using a finite calculation · [Prior proof](SHORT-EXTENSION.md) · [Enumeration](support_tables.c) · [Exact solves](support_extra.py) · [Independent check](support_verify.py) · [Lean induction](../lean/BeilinsonSoule/BarPivot.lean)

**Proposition.** Let $G$ be any discrete group. A normalized rational bar four-cycle on $m\le8$ words bounds a normalized rational five-chain on at most $23m$ words. In particular the [exterior selector](SHORT-EXTENSION.md#1-selector-and-support-reduction) gives $b(4,2,m)\le368m$ in this range. All sixteen summands use the same initial filling. The rank after padding is 1820.

## 1. A longer elimination is enough

Fix the bar degree. Call a root eligible if it has no repeated homogeneous vertex. A table bound $T(r,k)$ means that for any cycle $z$ on at most $r$ words and any eligible root $a$ of its support, there exists a chain $c$ of cost at most $k$ such that $y=\partial c$ has support contained in that of $z$ and $y_a=z_a$. Cost counts nonzero normalized words. A repetition bound $R(C)$ fills every cycle without an eligible root at cost at most $C$ times its support size.

**Lemma.** Suppose $R(C),T(r,C)$ and $T(r+1,k)$ hold, with $k\le C(r+1)$. Then every cycle on $m\le r+1$ words has filling cost at most $Cm$.

*Proof.* Up to $r$ words use induction. Without an eligible root apply $R(C)$. Otherwise subtract the boundary provided by $T(r,C)$, which decreases support by at least one, and apply induction. The empty chain has cost zero.

Take $m=r+1$ and suppose there is an eligible root $a$. Apply $T(r+1,k)$. If $z=y$ we are done. Otherwise $u=z-y$ is a nonzero cycle, $u_a=0$, and we can take $j$ with $u_j\ne0$. Then

$$
                 z'=z-\frac{z_j}{u_j}u
$$

is a cycle on at most $r$ words with $z'_a=z_a$. Apply $T(r,C)$ to $z'$ at $a$ and subtract the resulting boundary **from $z$**. Its support is contained in the support of $z'$ and hence of $z$. This costs at most $C$ and leaves at most $r$ words. Use the induction already proved for these words. The expensive chain was used only to exhibit $u$ in this case. $\square$

The degree-four [repetition homotopy](SHORT-SUPPORT.md#1-removing-repeated-vertices) gives $R(23)$ and [the seven-word search](SHORT-EXTENSION.md) gives $T(7,21)$. We use $T(8,78)$ below. The largest primitive has length greater than 23, but $78\le184$ suffices. The formal theorem `Bar.Pivot.eight` proves this inference with $T(7,23)$ in normalized homogeneous chains. Its hypotheses include the two table bounds and the repetition bound. The enumeration and the homotopy calculation are outside the Lean proof.

## 2. Exhaustion and the nine additional cases

Use the [branching argument](SHORT-EXTENSION.md#2-finite-enumeration-and-the-extra-columns) with an arbitrary eligible root ordered first. The exact set of reported leaves stores every full equivalence relation, and the bounded cache has $2^{22}$ slots. A cache miss after eviction only repeats work. There are 11662466782 recursive calls, 458929186 visits to closed states, 155742 shared-row visits and 102371 distinct leaves. A modular rank comparison is exact because every minor has absolute value at most $5^8<1000003$, the prime used. These are counts of abstract tables and visits, without testing realizability in a group.

For a realization, different names can stand for the same group element. Every recorded equality must hold. An unassigned product is represented by its ordered pair of factors until a justified identity permits a merger. Vanishing of all exterior coefficients in the formal boundary therefore implies vanishing after specialization and normalization. The named four-words themselves represent distinct nondegenerate support entries in the branch corresponding to the actual input. Multiplying the certified chain by the root coefficient is legitimate over the rationals.

First use the short candidates, including the previous order-three case. Nine additional tables need attention. Indices below are zero-based in the ordered file. The following operations only change the choice of columns and the list of proven equalities, never the branching argument.

| Indices | Additional operation | Cost per table |
|---|---|---:|
| 28982, 34643 | Use five-part compositions of short positive powers of one generator | 9 |
| 38837 | Use all five-words on the five letters | 18 |
| 73901 | Merge the three cuts of the fourth power | 13 |
| 89107, 89352, 89441, 91153, 92620 | Subdivide a signed interval in the last letter | 17 |

For the first line take a chain of successive known powers $g,g^2,\ldots$ containing the letters of the words. Subdivide positive lengths up to the largest exponent sum of an input word, capped at twelve, using only these known powers as parts. For the third line one need not name $g^4$. Use the same external symbol for $g\cdot g^3$, $g^2\cdot g^2$ and $g^3\cdot g$. In this case the three ordered input pairs are $(1,28),(12,12),(28,1)$, with zero denoting the identity.

For the last line close known products by associativity and inverses. Look for letters in a sequence of positive and negative powers of $g$. If the last letter of an input $(a,b,c,g^k)$ occurs at exponent $k$, use candidates
$$
      (a,b,c,g^j,g),\qquad \min(0,k)\le j<\max(0,k),\quad j\ne0 .
$$
The orientation for negative $k$ is essential. The exact solver supplies all rational coefficients. Verification needs no choices of generator or exponents. It starts with the original difference arrays and checks the six boundary terms separately. If needed, it adds consequences of $xy=z\Rightarrow zy^{-1}=x,\ x^{-1}z=y$ and $(xy)u=x(yu)$. The search and verification use different closure procedures.

## 3. Certificates and replay

| Named words | Leaves | Largest cost |
|---:|---:|---:|
| 4 | 8 | 16 |
| 5 | 48 | 17 |
| 6 | 652 | 21 |
| 7 | 4342 | 11 |
| 8 | 97321 | 78 |

The SHA-256 digest of the ordered table labels, one byte each without delimiters, is
`3190224099480833d2d3fb2c83101aac63f54e465438064502d57158f8a0ecec`.
The solver uses the [alpha.11 release](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/33286cb36dc2f90e27dacb76e0f907ab80747d94). Use fresh paths and the Python pins in [the workflow](../.github/workflows/research.yml). Run from the repository root.

~~~sh
cc -O3 -std=c11 roadmap/support_tables.c -o ../tables
../tables 8 ../eight.tab
python -X utf8 -IB roadmap/support_extra.py ../eight.tab --engine ../RE2-alpha11 --save ../eight.json
python -X utf8 -IB roadmap/support_verify.py ../eight.tab ../eight.json
~~~

For a shorter independent check run only the last command on the supplied table and certificate. It checks every boundary, both selector equations, the ordered digest and a doubled-coefficient negative control. It does not check the completeness of the branch tree. The first command and the branch proof are needed for that part. The unbounded support problem remains open.
