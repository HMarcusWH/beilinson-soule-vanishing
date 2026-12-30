# Three places and the graph of point orbits

**Update.** The [supplied three-place note](../../contributions/three-place/BS-Three-Place-Descent.md) derives the graph formula, constructs the cubical map and gives an exact kernel statement for the full stabilizer of the outside vertices. Read that note first. The text below preserves an earlier approach and its original questions. See the [current handover](../../HANDOVER.md) for what remains.

**Working note, 30 December 2026.** This is an argument to review, beyond the [loop paper](../../papers/Loop-gluing.pdf). There is no Lean verification of this note. The conjecture and even the general three-place question remain unsettled here.

## Where to restart

Read the finite-place argument in the loop paper first. It handles up to two places and a three-place case with swaps. The first case left by that argument is a pointwise pair stabilizer with two independent translations and no symmetry exchanging the ends. The calculation below keeps the boundary of each such pair. It suggests that only cycles in a certain graph require additional work.

Let $F=k(X)$ for a smooth projective integral curve over an algebraically closed field. Work over $\mathbb Q$. Let $H\leq \mathrm{PGL}_2(F)$ fix a specified original lattice vertex at each place outside $S$, standard almost everywhere. Take $|S|=3$. Write $P=\mathbb P^1(F)$, $T$ for the product of the three subdivided local trees, and $C_q=\bigwedge^{q+1}\mathbb Q[P]$ with the alternating deletion differential and zero differential out of degree zero. Form

$$
D_{p,q}=(C_p^{\mathrm{cell}}(T)\otimes C_q)_H,\qquad
U=\ker(\operatorname{Tot} D\longrightarrow (C_\bullet)_H).
$$

The map uses the cellular augmentation. Quotients here are ordinary cellular quotients. The vertical argument of the loop paper sends the image of $H_4(\operatorname{Tot}D)$ into constant classes upon passage to the full group. Thus it suffices to control the connecting map

$$
H_4((C_\bullet)_H)\longrightarrow H_3(U)
\longrightarrow H_3(\operatorname{Tot}D).
$$

In particular, injectivity of the second arrow would suffice. The graph below models the **middle group**, which can overestimate the obstruction.

## Heights for a stabilizer with no common opposite

For a point $x$ use heights increasing towards $x$ in all three trees. Its stabilizer $H_x$ acts on heights through a lattice $\Lambda_x\subset W_{\mathbb Z}$, where $W_{\mathbb Z}=\{a\in\mathbb Z^S:\sum a_v=0\}$. This follows by applying the product formula to the eigenvalue ratio on the fixed line and quotient. At every outside vertex a lift can be locally rescaled to an integral automorphism, so both eigenvalues are units. Use original edge length one, even after subdivision.

Here is a proposed proof that the height map
$T/H_x\longrightarrow \mathbb R^S/\Lambda_x$
induces an isomorphism on ordinary rational homology.

* Choose a product of lines towards $x$ and use it to lift height cells. This need not give a section on quotients. For a finite subcomplex of the height quotient, choose one lift for each cell. Each boundary incidence compares two lifts differing by a lattice element. Lift that element to $H_x$.
* Shift each chosen lift along the lines by $(N,N,N)$ towards $x$. Two rays with the same end and aligned heights coincide after a finite shift. There are finitely many comparisons, so one integer $N$ makes all chosen boundary incidences agree in the quotient. This gives a chain lift on that finite subcomplex. Its height projection is a translation homotopic to the identity. This proves surjectivity on finite cycles.
* For injectivity, take a finite cellular cycle in the tree quotient and a finite height chain bounding its image. Include the images of all supporting cells in the preceding construction. For each chosen tree representative, compare it with the chosen line lift of its height cell after aligning heights by an element of $H_x$. Enlarge $N$ to make these comparisons coincide as well. Translation towards the fixed ends is equivariantly homotopic to the identity by moving each coordinate along its ray. At integer times the shift carries each subdivided cube isometrically onto a cube, and its cellular map on the cycle now agrees with the lift of the height image. The lifted bounding chain bounds the shifted cycle.

This argument uses finite supports separately for cycles and fillings. It requires no simultaneous section for all translates. The intended result is $H_p(T/H_x;\mathbb Q)=\bigwedge^p(\Lambda_x\otimes\mathbb Q)$, since the height quotient retracts onto a torus.

## The incidence map

In the horizontal homology of $U$, column zero vanishes by right exactness. Rows $q\geq2$ have zero positive horizontal homology by finiteness of stabilizers of configurations of at least three points. Row zero uses the preceding height argument. Row one uses the product of lines for an ordered pair $(x,y)$ and its pointwise translation lattice $\Lambda_{xy}$, then the negative summand under exchange. All translation ranks are at most two.

Consequently only bidegree $(2,1)$ can contribute in total degree three. Its first differential goes to $(2,0)$. There are no higher differentials in or out after this step. A rank-two lattice spans $W=W_{\mathbb Z}\otimes\mathbb Q$ and its rational exterior square identifies canonically with $\bigwedge^2 W$ by inclusion. Choosing a common orientation for $W$ identifies this line with $\mathbb Q$. Using separate integral lattice bases without adjusting their indices would give incorrect coefficients.

Construct a multigraph $\Gamma$ with the following vertices and edges.

* Vertices are $H$-orbits of points $x$ with $\operatorname{rank}\Lambda_x=2$.
* Edges are $H$-orbits of unordered pairs with $\operatorname{rank}\Lambda_{xy}=2$ and no endpoint exchange in $H$. Choose one ordering for each edge. Allow loops and parallel edges.

An exchange acts by $-1$ on translations, hence by $+1$ on their exterior square. The pair sign kills that contribution. For a surviving pair, the two endpoint height maps have opposite linear parts, inducing identical maps on exterior squares. Deleting a point with the alternating sign therefore gives exactly $[y]-[x]$. There is no multiplicity from the two orderings when using the ordered-pair class in signed coinvariants. This gives the proposed formula

$$
H_3(U)\simeq\ker\left(\mathbb Q^{(E\Gamma)}\xrightarrow{\partial}
 \mathbb Q^{(V\Gamma)}\right)\otimes\bigwedge^2 W.
$$

Under the height argument and the vertical comparison above, a forest would suffice for vanishing modulo constants. For infinite graphs one uses finite chains and removes a leaf of the finite support. A loop or two parallel edges are immediate tests against a mistaken forest argument.

## Next check for a graph cycle

Compose $H_3(U)\to H_3(\operatorname{Tot}D)$ with the map to $H_3(T/H)$ given by the configuration augmentation. The latter space has no cellular four-boundaries. A nonzero projected three-chain could therefore rule out a candidate connecting class. The following construction is **still to be justified**.

1. For the finite set of edges in a cycle choose a common finite-index sublattice of the pair translation lattices. Use the same oriented fundamental torus chain and normalize by its area in $W$.
2. In each product apartment modulo this sublattice take a compact slab between two far translates of the torus. Choose each end separately to align heights at its incident point orbit. Compare the projected end tori after coalescence.
3. Prove a signed chain formula for the composite using the pair torus and the two half-slabs with point coefficients. Check independence of all choices, the lattice indices and possible boundary prisms. Test whether the resulting matrix of three-cell coefficients is injective on the finite cycle space.

Do not infer that a zero projected chain already supplies a filling. The map to $H_3(T/H)$ can lose information. Even a proof for every three-place subgroup would leave arbitrary numbers of places and the all-weight problem.

## Source leads for the next pass

These are candidates from the last search of the three pinned Lean trees. They suggest techniques. No dependency of the proposed calculation on these modules has been proved.

* **zeta-23-lean** — Track rational lattice coordinates and isolate the effect of exchange before counting dimensions. [SourceLatticeCoordinates](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/SourceLatticeCoordinates.lean) · [ParityCompressionRankOne](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/ParityCompressionRankOne.lean) · [PeakContraction](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Shimura/GoodReduction/PeakContraction.lean)
* **math** — Check which maps descend to coinvariants and which hypotheses are needed to identify the stabilizer. [AutomorphismCoinvariants](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/AutomorphismCoinvariants.lean) · [LatticeStabilizers](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ArithmeticGroups/Lattices/LatticeStabilizers.lean) · [CorrectedTraceProjector](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/RepresentationTheory/Theta/Geometric/CorrectedTraceProjector.lean)
* **gln** — Look for models of tree orbits, finite support and correction in a filtered total complex. [LatticeTreeOrbital](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Definitions/LocalHecke/LatticeTreeOrbital.lean) · [TotalComplexFiltration](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/HochschildSerre/TotalComplexFiltration.lean) · [StabiliserUnit](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/AutomorphicForms/UnitaryCusps/StabiliserUnit.lean)
