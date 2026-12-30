# The exact graph of the five-pencil correction

29 December 2026 · [The signed example](MIXED-LIFTS.md) · [Earlier panel elimination](ALPHA11.md) · [Full graph replay](pencil_network.py) · [Signed Lean table](../lean/BeilinsonSoule/PencilTable.lean)

## 1. Statement

Consider the example $y^2=x^3-x+1$ with $y=2,3,4,6$ and auxiliary abscissa $131$. Retain the 75 changes of marking, ten three-index lifts and one five-index lift of [the explicit mixed calculation](mixed-paper/control.tex). The five singleton lifts are withheld. Denote the matrix by $A$, its right hand side by $b$ and its last lift coefficient by $x_I$. There are **450 actual rows**, including all 370 exterior rows.

**Theorem.** A signed linear combination of rows recovering $x_I$ requires at least six entries. There are exactly 30,720 supports of size six, each giving unique coefficients, all signs. One can choose twenty with disjoint supports. Any nineteen erased rows still leave a shortest certificate. Exactly 32 sets of twenty rows destroy all certificates. The least squared Euclidean norm of a rational decoder is $3/20$.

Equivalently, if $x_I=0$ and all 85 other coefficients are free, the shortest contradiction uses six rows. The minimum number of entries of $Ax-b$ that must be nonzero is twenty. The separate minima of its $\ell^1$, **squared** $\ell^2$, and $\ell^\infty$ norms are $20,20/3,1/6$. After $r\le19$ deletions the minimum support and minimum $\ell^1$ norm are at least $20-r$, attained for some deletions. The minimum $\ell^\infty$ norm stays $1/6$ for every such deletion.

The theorem also applies to every labelled example with the same ordinary and private incidences, after the corresponding signed permutations. The graph proof is integral up through the support assertions. The norm assertions use $\mathbb Q$ or $\mathbb R$. These results concern one family of corrections. Allowing extra markings can change every minimum.

## 2. The signed change of variables

Write $Ti$ for toggling $i$ in $T$, with positions $0,\ldots,4$. A term $C_{Ti}$ is present for every odd $T$ and every $i$ such that $Ti\ne\varnothing$. Write $c_{Ti}$ for its coefficient. Recall that $C_{Ti}$ is the difference of the ordinary and alternate four-lists. Write $x_T$ for the coefficient of $L_T$ when $|T|\ge3$. First homogenize to $Ax-bu$ with a new scalar $u$.

* Retain a vertex $X_T=x_T$ for each nonsingleton odd mask. Identify all singleton vertices $X_T$ with a single vertex of value $u$.
* Put $Y_{T,i}=(-1)^i c_{Ti}+x_T$ for $|T|\ge3$, and $Y_{T,i}=(-1)^i c_{Ti}$ otherwise. This substitution and its inverse are integral.
* Between $Y_{T,i}$ and $X_T$ put four parallel edges. Each reads a private alternate face, up to its original incidence sign. On a singleton it reads $(-1)^i c_{Ti}-u$.
* At each nonempty even mask $S$ put a complete graph on the five $Y_{Si,i}$. Each edge reads the difference of two ordinary face coefficients by the alternating deletion rule. One ordinary coordinate is shared by exactly those two lists.

Thus the 300 private and 150 ordinary rows are the oriented incidence matrix of a graph with 87 vertices. Orientation may differ from one parallel copy to the next. The column $-b$ has all eighty prescribed nonzero entries. The target becomes $X_I-u$. In the original inhomogeneous problem a decoder $z$ with $z^t A=e_I^t$ necessarily satisfies $z^t b=1$, since the exact solution has $x_I=1$. Conversely a separating functional for the problem without $L_I$ can be scaled to this normalization by applying it to the full solution.

The code reconstructs every integral row from the signed columns before any rank or norm test. It checks all 87 entries for each row, then compares the six tables used in Lean byte for byte or digit for digit. For this purpose $X_I$ is vertex 31, the common singleton is 0, and $Y_{T,i}$ has label $32+5T+i$ using binary masks.

## 3. Distances and cuts

Here is a general graph argument. Take an odd size $n=2d+1\ge3$ with the same construction, $n-1$ private copies and a complete graph of size $n$ at each nonempty even mask. The source is $X_I$ and the sink the common singleton. Place $X_T$ at level $3(n-|T|)/2$. Place $Y_{T,i}$ one level further if $i\in T$ and one level earlier otherwise. The cliques connect two consecutive levels. Each edge changes level by at most one. From a mask of odd size $a\ge3$ descend by deleting two distinct indices $i,j$ in order. Take the edges
$$
 X_T,\quad Y_{T,i},\quad Y_{T-\{i,j\},j},\quad X_{T-\{i,j\}}.
$$
This gives every shortest path. Its length is $3d$, and the count is $n!(n-1)^{2d}$. A set of rows determines the terminal difference exactly when it connects the two terminals. For necessity use the indicator of the component of the source. Sufficiency follows by telescoping. A minimum support is a shortest path and its coefficients are forced by conservation at each vertex.

Average the oriented unit flows along all shortest paths. For each stage starting at size $a$, the three layer widths, counting parallel edges, are
$$
 b_1=(n-1)a{n\choose a},\qquad
 b_2=a(a-1){n\choose a},\qquad
 b_3=(n-1)(a-1){n\choose a-1}.
$$
By permutations and independent permutations of parallel copies the flow assigns $1/b_j$ per advancing edge and zero to same-level edges. It has total divergence one at the source, minus one at the sink and zero elsewhere. The smallest width is $n(n-1)$. It occurs at the first two layers only. Indeed after dividing by $n(n-1)$ the three expressions are $\binom{n-1}{a-1},\binom{n-2}{a-2},\binom{n-1}{a-2}$.

Fewer than $n(n-1)$ erasures cannot hit all the shortest paths, by the union bound. At equality the erased edges must all be in the first two layers. For each first choice of $i$, four private edges in the five-label case, or $n-1$ in general, lead to $Y_{I,i}$. From it there are $n-1$ exits to the next layer. Unless one of these two sets is erased completely a shortest path through the vertex remains. Hence a minimum erasure chooses either the entrances or the exits at every $i$, independently. Each choice disconnects the terminals, giving $2^n$ cuts. The indicator potential on one side of such a cut proves attainability of the support minimum.

For $n=5$ the twenty paths can be given without an integral flow theorem. Choose all ordered first pairs $(i,j)$. List the remaining three indices in increasing order for $i<j$ and decreasing order for $i>j$. Use the first two of these as the next deletion, leaving the last one. The two orders at a common triple have different first deletions. Thus the middle clique edges are distinct. At any common final private edge there are at most three arrivals, one per three-set extending its two-set. Elsewhere the parallel demand is at most four, since the four first pairs with fixed $i$ use four copies. Assign unused copies in order. [The path theorem](../lean/BeilinsonSoule/PencilPaths.lean) checks this packing on the 450 signed rows and proves both thresholds, including the upper bound by the top cut, for every nontrivial type of vertex values.

## 4. Sharp norms

The shortest-path flow $z$ is a gradient. Drop $1/b_j$ between the corresponding successive levels, leaving the potential constant on each level. The total drop and squared norm both equal $R=\sum 1/b_j$. Every other decoder differs by a circulation orthogonal to this gradient. In particular it has squared norm $R$ plus the squared norm of the difference. For potentials with unit drop, division of the constructed potential by $R$ gives energy $1/R$, again the minimum by orthogonality. Switching the terminal sign has no effect on a norm.

For five labels the successive widths are $20,20,80,120,60,80$. Use potential values $(36,24,12,9,7,3,0)$ and divide the signed differences by 240. This yields $R=3/20$. [PencilFlow](../lean/BeilinsonSoule/PencilFlow.lean) proves conservation on every vertex by two evaluations at base 65,536. In detail the nonnegative incoming and outgoing integer sums are encoded as coefficients of two polynomials with terminal corrections of 240. Each coefficient is at most $450\cdot126+240<65536$. Uniqueness of base expansion and a proof of the integer identity in the kernel suffice. [PencilEnergy](../lean/BeilinsonSoule/PencilEnergy.lean) proves both sharp rational bounds and uniqueness of the extremizing edge vectors.

For a prescribed unit drop every path has total absolute variation at least one. The twenty disjoint paths give the $\ell^1$ bound and each surviving path of length six gives the $\ell^\infty$ bound. A minimum cut and the level function divided by six respectively give equality. Each deletion spoils at most one of the twenty disjoint paths. Deleting any $r$ edges of a minimum cut realizes the sharp reduced $\ell^1$ and support bounds.

## 5. Retaining the labels under panel elimination

After the 75 private pivots the 50 normalized equations have a smaller graph. The ten three-sets are joined to both terminals. Their induced graph is the Johnson graph $J(5,3)$, in which adjacent triples have two common indices. Indeed a clique for a two-set joins its three extensions and a clique for a four-set joins its four three-subsets. Each internal edge appears twice, once for the intersection and once for the union. Each edge to the top appears twice and each edge to the base six times. Discarding identical normalized equations loses multiplicities relevant to deletion. It preserves solvability.

We tested exact signed recovery on selected measurements in this smaller graph with [the integrated solver](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/f90f802c2f7c275b2c979cc412bfe827d7e65563). No control uses a claimed answer as a premise.

1. Choose four of the twenty disjoint paths with different three-sets. Split each at its three-set. Independently expand the eight signed sums against all 86 columns and the prescribed vector. They read the differences to the terminals, without any marking coefficient left. Each is a sum of three raw rows.
2. On these eight rows run seven budgets, covering no deletion and one deletion, with all possible positive numbers of surviving complete pairs prescribed. A panel with $a$ complete pairs has least squared gain $2/a$ for $a>0$. Each active path must carry equal current along both of its edges, and the currents sum to one. Equal currents give equality. Any incomplete pair has zero current by conservation. The optimum after a worst single loss requires $a>1$ and has squared gain $2/(a-1)$. All tied cheapest choices are retained. The bound is in the units of the eight **sums**. Pullback to the disjoint raw rows multiplies squared gain by three.
3. For two neighbouring three-sets add their difference to the four terminal edges. At budget five and after one erasure the squared gain is $5/3$. Losing the internal edge leaves two paths and gain squared one. Losing one terminal edge puts a unit edge in series with paths of lengths one and two in parallel. Any four-edge subpanel loses either an entire terminal under an erasure, or has worst squared gain at least two by removal of one edge of the square.
4. Replay the six signed rows on a shortest path using the actual incidence orientations and recover the original signs. Dropping any one of these six gives a separator.

The [replay](checked_panels.py) checks all $7\cdot256+32+64=1888$ subset entries. Every panel has either an exact decoder in the row operator's image (hence of minimum norm) or a vector vanishing on the measurements and separating the requested target. A changed minimum cost is rejected at each of the nine questions. The full 450-row result uses Sections 2–4, without extrapolating from these particular panels.

## 6. Reproduction and scope

With the project's Python requirements, from the repository root run

~~~sh
python -X utf8 -IB roadmap/pencil_network.py
(cd lean && lake build && python -X utf8 -IB verify_incidence.py ../../check-new)
~~~

The geometric input and the identification of rows from the marked lists are external to Lean. The Lean table is fixed independently of the Python argument. Its results require neither a rank oracle nor formal assumptions about $K$-theory. The counts of all shortest paths and all cuts are proved above and replayed in Python. The two support thresholds and the two squared norm optima are Lean theorems for the specified table.

For the additional controls use [the integrated replay commands](INTEGRATED.md). No source files or outside claims from the three inspiration repositories are required at run time.

**Related techniques.** The range and kernel of incidence differences are separated in [the incidence cohomology files](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Combinatorics/IncidenceCohomology). The distinction between edge-disjoint pieces and a formal sum matters in [cycle decomposition](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/181.md). The treatment of a simultaneous obstruction by testing relations on the target follows the approach of [the tensor witness](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/S5Transfer/Tensor.lean). The finite graph and all constants above come from the five-pencil columns.
