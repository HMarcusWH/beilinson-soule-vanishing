# From actual matching to matching composition factors

29 December 2026 · Research proof for review · [Two-direction reduction](TWO-DIRECTIONS.md) · [Bar comparison](FREE-GROUPS.md)

Keep the assumptions and notation of [TWO-DIRECTIONS](TWO-DIRECTIONS.md). We improve (9) there. Write $\Gamma=\pi_1(W_N,00)$, and let $G=G_{[N]}$ be the graph of the second-direction arrows. Write $G_{\hat i}$ for the graph omitting just edge $i$. Use $R(U)$ for the connective rational $K$-theory of finite flat systems on $U$ over the algebraically closed coefficient field $F$, and put $V(U)=\pi_0 R(U)$. Thus $V(G)$ is $V_{N-1}$ of [FREE-GROUPS](FREE-GROUPS.md), using ordinary exact sequences. It is the quotient of the split list group by passage to composition factors.

**Theorem.** For a system $E$ on $W_N$ the value $B_F(E)$ depends linearly on
$$
          [D]-[D']\in\bigcap_i\ker\big(V(G)\to V(G_{\hat i})\big).    \tag{1}
$$
In particular it vanishes if the two lists have isomorphic semisimplifications. The same holds in the other direction. There is a linear map on the **whole** kernel (1), even for a formal difference that is only known to match after semisimplifying each deletion. Its restriction to the systems of (1) in [TWO-DIRECTIONS](TWO-DIRECTIONS.md#1-the-square-complex) suffices for the theorem there.

## 1. A homotopy fibre

Take
$$
 \mathcal L=\operatorname{fib}\left(
   R(G)\oplus R(G)\xrightarrow{\mathrm{res}_0-\mathrm{res}_1}
             \bigoplus_i R(G_{\hat i})\right).                      \tag{2}
$$
A point consists of two inputs and paths between their restrictions at each $i$. A flat system supplies such data by the arrows $a_i,a'_i$. We show that the evaluation on a corner extends to a map on $\pi_0\mathcal L$.

Let $K=K(F)_{\mathbb Q}$ and $I$ be as in (3) of [TWO-DIRECTIONS §2](TWO-DIRECTIONS.md#2-a-quotient-for-products). For each second-direction subset $T$ we have a natural equivalence
$$
                I\otimes_K R(G_T)\simeq\tau_{\ge1}R(G_T).          \tag{3}
$$
Indeed use (3) of [FREE-GROUPS](FREE-GROUPS.md#2-a-comparison-from-the-free-groups) and take fibres. The map in (3) is given by the module operation, so it commutes with inclusions on the nose as a map of diagrams up to coherent homotopy.

The space $W_N$ consists of the two copies of $G$ joined by the cylinders on $G_{\hat i}$ for the separate $i$. Use (2) to evaluate on it with values in $K$. On the two copies use the ordinary evaluation of $R(G)$. Over each cylinder use the supplied path evaluated on its graph. This is the map on a homotopy pushout from maps on its vertices with a homotopy on each edge. It agrees with the classifying-map evaluation on actual systems.

For a rectangle $G_S\times G_T$ restrict the two inputs and all paths indexed by $S$ to $G_T$. This makes a diagram on $G_S$ with values in $R(G_T)$. Integration on the first cycles gives a map
$$
                 \mathcal L\otimes_{\mathbb Q} L_S[1]\longrightarrow R(G_T).
$$
Use the **connective cover** $\tau_{\ge0}\mathcal L$ in this display and from now on. This leaves $\pi_0$ unchanged and makes the source 1-connective. Thus by (3) it has a canonical lift to $I\otimes_K R(G_T)$. Evaluate on $L_T[1]$ in the second direction. This factors the double evaluation through $I\otimes_K I$, including its homotopy to the original evaluation on the rectangle by the module law. These maps are compatible on the diagram of rectangles. Therefore the homotopy-colimit construction of [TWO-DIRECTIONS §§4–5](TWO-DIRECTIONS.md#4-the-chains-and-signs) gives a homomorphism
$$
                      \pi_0\mathcal L\longrightarrow K_n^{(q)}(F).
$$
On actual systems the factorizations used here and there agree. Precompose on each rectangle with the exterior product equivalence (5) there. Evaluating in the first variable is just evaluating its factor and leaving the second module unchanged. The lift through (3) is forced by connectivity and gives exactly the ordered tensor of positive evaluations. The check is natural on the rectangle diagram, so it compares the nullhomotopies, not just the two classes in the target.

## 2. Removing the paths

The ambiguity on $\pi_0$ for fixed pairs of classes comes from
$$
                    \bigoplus_i \pi_1 R(G_{\hat i}).
$$
By dévissage this is generated rationally by automorphisms given by a scalar on a simple system in one indicated graph. Take any such system and extend to $G$ by giving the missing arrow an arbitrary isomorphism. Use the same extension on both sides. Take identity intertwiners at all the other positions, and identity or the chosen scalar in position $i$. The difference in $\pi_0\mathcal L$ is precisely the connecting image of that loop, up to the sign of the path convention. This follows by the path description of the fibre and translation by the constant paths of the equal pair. Both values are zero by [TWO-DIRECTIONS §7](TWO-DIRECTIONS.md#7-a-difference-of-lists). Hence the ambiguity is killed. Exactness for (2) now gives a functional on all pairs matching in $V(G_{\hat i})$ for each $i$. It vanishes on the diagonal, by taking identical systems for actual classes and then using additivity. Passage to the difference gives the promised map on (1). Exchange the directions for the second assertion.

This argument does not assert that a virtual match of composition factors can be made into simultaneous actual isomorphisms. The paths in (2) supply precisely the greater freedom needed for the factorization.

## 3. Tensor products and fields of definition

For systems $E,H$ on $W_N$ one has
$$
        B_F(E\otimes H)
          =\dim(H) B_F(E)+\dim(E) B_F(H).                           \tag{4}
$$
In the split list group expand the difference of the two tensor products by changing one list at a time. This gives
$$
 ([D_E]-[D'_E])\otimes[D_H]+[D'_E]\otimes([D_H]-[D'_H]).
$$
Apply (13) of [TWO-DIRECTIONS](TWO-DIRECTIONS.md#8-alternating-boundaries-symmetry-and-tensoring). Both factors being varied are actual differences with all punctures matching.

We also need the following descent observation. If a system is defined over a subfield $k\subset F$, its value comes from $K_n^{(q)}(k)$. Choose the finitely many image algebras for the second-direction subgraphs in [TWO-DIRECTIONS §6](TWO-DIRECTIONS.md#6-changing-an-entire-direction), now over $k$. Choose a common finite normal extension $L/k$ in $F$ over which their semisimple quotients after scalar extension are split. Such a choice can be made by writing the radicals, multiplication tables of matrix units modulo them and the underlying changes of basis over the algebraic closure, then adjoining the finitely many entries. A nilpotent ideal with semisimple quotient is the radical. Formula (8) there works over $L$ with $A=L$ by the same radical filtration, requiring just the splitting of the second factor. Hence it gives a value over $L$ extending to the desired one. Its image in $F$ is fixed by extensions of every automorphism of $L/k$, since the original system is defined over $k$ and $B_F$ is natural. Such automorphisms extend by first fixing a transcendence basis. By injectivity to $F$ the value over $L$ is invariant. Now use transfer, including purely inseparable descent as in [CIRCLE-CUT §5](CIRCLE-CUT.md#5-rational-change).

In particular a system whose entries are rational functions of algebraically independent parameters over the algebraic closure of the prime field has value zero. Indeed use (L), localization and vanishing on constants. This assertion by itself would not imply the same for an arbitrary specialization of those parameters.

## 4. Virtual triangularity on just one direction

**Proposition.** Suppose each of the two lists in one direction, viewed as a representation of the free group of its graph, is triangularizable on a subgroup of finite index. Then $B_F(E)=0$. This does not require the other direction to have a solvable image.

First prove vanishing when the whole representation of $\Gamma$ is monomial. We identify finite systems on a connected complex with representations of its fundamental group by choosing paths. For a finite-index normal subgroup $H$ and a character $\chi:H\to F^\times$ put
$$
                  c(\chi)= B_F(\operatorname{Ind}_H^\Gamma\chi).
$$
The group $H$ is finitely generated. In a larger algebraically closed field choose a character $\eta$ trivial on torsion in $H^{\rm ab}$ and taking a free basis of the torsion-free quotient to elements algebraically independent over $F$. Restriction into this field is injective. For $g\in\Gamma/H$ the character $\chi\eta^g$ has algebraically independent free parameters over the algebraic closure of the prime field. In fact conjugation changes the free basis by a unimodular integral matrix, and the extra factors are nonzero constants over $F$. The finitely many torsion values are algebraic. Each induced system thus has value zero by §3, using a fixed coset basis. The same holds for $\operatorname{Ind}\eta$.

Restricting the second induction to $H$ and using the tensor identity for induction yields
$$
     \operatorname{Ind}\chi\otimes\operatorname{Ind}\eta
                 \simeq\bigoplus_{g\in\Gamma/H}\operatorname{Ind}(\chi\eta^g).
$$
By (4) this implies $[\Gamma:H]c(\chi)=0$, so $c(\chi)=0$. This also covers zero free rank. For a monomial representation choose $H$ killing its permutation action. Tensor by the permutation representation on $\Gamma/H$. The result is induced from its restriction to $H$, a sum of characters. The permutation representation has zero value since it is defined over constants. Apply (4) again to conclude.

Now return to the two lists $D,D'$ of the proposition. Write $\Pi=\pi_1(G)$ and choose a common finite-index normal subgroup $H\subset\Pi$ by taking intersections of the cores. Let $L$ be the list for the regular representation of $\Pi/H$. Tensor both lists by $L$, multiplying the value by $[\Pi:H]$ by [the tensor rule](TWO-DIRECTIONS.md#8-alternating-boundaries-symmetry-and-tensoring). In the exact Grothendieck group these two new lists are induced from the restrictions of $D,D'$ to $H$. We can replace those restrictions by the sums $U,U'$ of their one-dimensional composition factors, since induction is exact. We claim the induced sums can be matched on every puncture by **monomial** isomorphisms in their coset and character bases.

Indeed the subgroup $P_i=\pi_1(G_{\hat i})\subset\Pi$ acts on the cosets of $H$. On the orbit through $gH$ its stabilizer is $P_i\cap H$. The two diagonal representations at that coset have the same multiset of characters on this stabilizer. Before passage to composition factors this is just the actual isomorphism of the two lists on $P_i$, restricted to the stabilizer and conjugated by $g$ on the fibres. More explicitly the action there is by $p\mapsto g^{-1}pg$ in $H$, and conjugation by the matrix of $g$ identifies each original restricted representation with that action. Restriction of the triangular filtrations gives the stated character lists. Pair their basis lines equivariantly and transport the pairing around the orbit. This is well-defined by stabilizer equivariance and monomial at every coset. The same pairing of graph fibres gives a monomial isomorphism at the other vertex by transport along any retained edge. Choose these isomorphisms separately for each $i$.

We have thus obtained a monomial system on $W_N$. Its value is zero by the first part. Its two second-direction classes are the tensor classes already constructed, so §§1–2 identify its value with the required nonzero multiple of the original one. This proves the proposition. No averaging over finite groups of matrices in the coefficient field was used. The division is in the rational target even when the characteristic divides the index.
