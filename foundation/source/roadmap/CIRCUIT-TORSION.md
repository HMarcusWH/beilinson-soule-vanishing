# Integral circuits in the forty-vertex switch complex

29 December 2026 · [Original circuit calculation](CUBIC-CIRCUITS.md#3-every-edge-circuit-is-filled) · [Lean computation](../lean/BeilinsonSoule/CircuitTable.lean) · [Signed replay](circuit_torsion.py)

## 1. Statement

Use the forty formal vertices of the signed switch chart of [PR 64](https://github.com/HMarcusWH/beilinson-soule-encabulator/tree/82de364c52b31b5dee701f2e5e9312b6f3e7c33e). The ordering of vertices is that of [the original enumeration](cubic_circuits.py). Number from zero. The signs propagated by that enumeration put the incidence map in ordinary graph form. Orient a graph edge from its smaller endpoint to its larger one. Attach just the 1,080 triangles obtained by varying one slot in the 27-neighbour chart of a vertex.

**Theorem.** For this complex $T$,
$$
 H_1(T;\mathbb Z)\simeq(\mathbb Z/2)^7,\qquad
 H^1(T;A)\simeq A[2]^7
$$
for any abelian coefficient group $A$, where $A[2]$ denotes the subgroup killed by two. In particular every integral edge circuit doubles to an integral triangle boundary. The factor two is necessary. A rational circuit is a rational triangle boundary. The rational assertion persists after any finite group of compatible signed identifications.

It is important here that this integral calculation concerns the formal complex. The specialization argument uses rational coefficients. It makes no prediction of geometric two-torsion. Moreover, a sum of edges with nonzero incidence can cancel the cubic differential of a four-face term. The theorem does not dispose of that case.

## 2. Elimination without division

Take the 39 tree edges
$$
 (0,i),\ 1\le i\le27,\qquad
 (1,i),\ 28\le i\le35,\qquad
 (2,i),\ 36\le i\le39.
$$
Write $\nabla p(a,b)=p(b)-p(a)$. Subtract the gradient of the sum of an edge function $f$ along the tree path from 0 to a vertex. The resulting cochain $g$ vanishes on the tree. A gradient has zero reduction. Let $a_j$ be the values of $g$ on the seven edges below, in order.
$$
 (1,5),\ (1,11),\ (1,13),\ (2,14),\ (2,28),\ (4,14),\ (10,14).
$$
A triangle on vertices $a<b<c$ has edge indices $x,y,z$ for $(a,b),(b,c),(a,c)$. Its equation is $g_x+g_y-g_z=0$.

Order the edges by the tree, the seven chosen edges and the 494 remaining edges. Order the faces so that the first 494 each determine exactly one new edge given the preceding ones. Such a face has largest edge index $i+46$ at step $i$ and both other indices are smaller. Thus elimination uses coefficients $1,-1$ only. Start a table $V$ of integer rows of length seven with zero rows on the tree and the identity on the chosen edges. Propagate by the first 494 equations. The resulting identity is
$$
                g_e = \sum_{j=0}^6 V_{ej} a_j .
$$

Here is the finite part of the proof. In the order of the stored tables the seven faces just after propagation have the following indices.

| Index | $x$ | $y$ | $z$ | $V_x+V_y-V_z$ |
|---:|---:|---:|---:|---|
| 494 | 52 | 162 | 157 | $2e_0$ |
| 495 | 52 | 191 | 186 | $2e_1$ |
| 496 | 63 | 223 | 215 | $2e_2$ |
| 497 | 67 | 258 | 250 | $2e_3$ |
| 498 | 289 | 117 | 308 | $2e_4$ |
| 499 | 66 | 361 | 348 | $2e_5$ |
| 500 | 87 | 462 | 447 | $2e_6$ |

All 1,080 residual rows have even entries. This yields exactly the relations $2a_j=0$. Conversely every such choice of the $a_j$ makes the displayed cochain closed, with precisely the given values on the seven edges. This proves the cohomology assertion, including uniqueness modulo gradients.

The [table proof](../lean/BeilinsonSoule/CircuitTable.lean) checks incidence, the tree, the order, the integral recursions, the seven exceptional rows and every parity. It stores two six-bit vertex indices per edge, three ten-bit edge indices per face and seven four-bit integers with offset three per row. The [cochain proof](../lean/BeilinsonSoule/Circuit.lean) works over all abelian groups. The [Python replay](circuit_torsion.py) verifies the bridge to the original chart. It imports the original graph and triangle functions, compares the oriented faces, reconstructs the propagation order and compares the three encoded integers with the exact Lean source.

## 3. Integral cycles

Write $b_e$ for the standard edge chains. Let $\ell_j$ be the $j$th chosen edge with the tree path of the same boundary subtracted. Define
$$
      P_j(u)=\sum_e u_e V_{ej}.
$$
Each $P_j$ is even on boundaries, while $P_j(\ell_i)=\delta_{ij}$ over the integers, since the tree rows vanish.

Take $A=C_1(T;\mathbb Z)/\partial C_2(T;\mathbb Z)$. The cochain $e\mapsto[b_e]$ is closed by definition. Its seven reduced values are $[\ell_j]$. Evaluating its expression from §2 on an integral cycle $u$ gives
$$
                 [u]=\sum_j P_j(u)[\ell_j].
$$
The gradient contribution vanishes by incidence. Each $[\ell_j]$ is killed by two. So $u$ bounds integrally if and only if every $P_j(u)$ is even. All seven periods can be independently prescribed by integer combinations of the $\ell_j$. This proves the homology assertion. The same argument for any commutative coefficient ring gives a filling of twice the input. Over $\mathbb Q$ divide by two.

See [the chain theorem](../lean/BeilinsonSoule/CircuitChains.lean) and [the seven periods](../lean/BeilinsonSoule/CircuitPeriods.lean). These statements include the existence of an actual finitely supported filling. They do not assume the rank computation of the original proof.

## 4. Identifications

Suppose a finite group $H$ acts by signed linear transformations on vertices and edges, preserving the edge space and commuting with incidence. Suppose the incidence of $u$ is zero modulo the span of $ht-t$ in the vertex space. The average $\bar u$ of the translates of $u$ then has zero incidence, since averaging kills each relation. Further $\bar u-u$ belongs to the relation space on edges. Apply §3 to $\bar u$ and project the answer. This argument permits stabilizers. The [Lean proof](../lean/BeilinsonSoule/CircuitOrbit.lean) uses just the displayed action properties. Realization of this action at an elliptic array and the passage from triangles to geometric six-boundaries are the written steps of [the earlier proof](CUBIC-CIRCUITS.md#3-every-edge-circuit-is-filled).

## 5. Reproduction

From the repository root run

~~~sh
(cd lean && lake build && python -X utf8 -IB verify_incidence.py ../../check-new)
python -X utf8 -IB roadmap/circuit_torsion.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/circuit_torsion.py --engine ../RE2-alpha11 --solver PATH --lean PATH --out ../circuit-new
~~~

For the final command use [the alpha.11 solver and Lean 4.37.1](ALPHA11.md#4-replay). The output directory must be new. The first command uses the project's own Lean 4.35.0.

The exact replay gives incidence rank 39 and triangle rank 501 over $\mathbb Q$. Reversing the elimination provides a finite filling of twice each of the 501 fundamental circuits. The largest sum of absolute coefficients of the computed fillings is 208. The total is 20,344. An incorrect integral sign that is invisible modulo two is rejected.

For a separate native check take the linear combination of the seven loops with coefficients $(1,-1,3,-2,1,-1,2)$. The reduced image lattice is generated by the seven displayed rows, since the other rows are even. The signed integer tensor test gives a separator modulo two for the combination and a solution for its double. Expanding the latter gives 79 nonzero triangle coefficients and the correct signed value at all 540 edges. Reversing one tensor order in either request invalidates the proof. These two examples check the implementation. The result for arbitrary input uses the full table argument.
