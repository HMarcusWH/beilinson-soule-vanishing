# Fixed faces, moving centres and the limits of finite tests

30 December 2026 · Second structural audit of the three repositories

## Main findings

**The fixed-face argument now admits arbitrary finite label sets with a specified pattern of affine cancellations.** A tree decomposition of those cancellations gives a sum of classes over the fields of the individual bags. The calculation uses neither the six-label orbit from the first experiments nor a bound on the number of copies. A single highly connected bag can still contain the original problem.

**A promising shortcut for elliptic curves fails in the actual group.** A finite orbit of transporters suffices to compare homology classes. The linear calculation through seven blowups finds such orbits for all 88 types of ordered pairs. A pencil through nine points instead gives a map of degree 37 for which every transporter between two specified fixed centres has infinite orbit. Their derivatives distinguish all positive powers. This example rules out that shortcut. It does not show that the induced maps on homology differ.

**The rank argument now has a Lean proof from its geometric inputs.** The proof includes a rectangular rank-one product inequality, a bound for cancellations among projected matrices, and the combinatorial passage from the jet estimates to the sharp inequality \(3d\le r+1\). The jet estimates and identification of the matrices remain on paper.

The original target is \(K_n(F)_{\mathbb Q}^{(q)}=0\) for all fields, \(q>0,\ n\ge2q\). The general claim and the case \(K_4^{(2)}(\overline{\mathbb Q}(E))_{\mathbb Q}=0\) for every elliptic curve remain unresolved here.

## What I checked

I compared the default-branch revisions and searched the local Git snapshots by declaration names and by text in seven areas. These were tree decompositions, rank, curves, algebraic dependence, relative homology, survival through enlargement and comparison with K-theory. The table counts names identified by the index and files in the textual search. They have different inclusion rules.

| Repository | Revision | Names indexed | Files searched for text | Pinned passages |
|---|---|---:|---:|---:|
| [Zeta23](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81) | f2df1d93 | 56,921 | 5,541 | 13 |
| [math](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15) | 0364b3e0 | 5,346,115 | 266,268 | 28 |
| [gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) | 9924a353 | 1,552,814 | 129,497 | 17 |

The replay verifies the SHA-256 digests of 58 passages in 52 different files. The searches located candidate statements. I inspected the hypotheses of the relevant results and checked the selected source ranges in Git. I did not rebuild all three projects or certify that no other approach exists in them. A linked index is at the end of this note.

## 1. Localizing the fixed faces

The starting point is [the connected-path lemma in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/TreewidthL1/Anchors.lean#L342-L405) and [the cancellation of edge contributions in Zeta23](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorTree.lean#L230-L258). The former makes each shared name pass through the separating edge. The latter suggests how to subtract what is counted twice. The [bag gluing theorem](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/TreewidthL1/BagLabels.lean#L490-L524) concerns probability distributions with compatible marginals. Here the local constraints are *equalities of affine orbits* and the proof needs a specialization of algebraic coordinates.

### A form of the degree-four problem

Work over an algebraically closed field \(F\) of characteristic zero and take \(k=\overline{\mathbb Q}\subset F\). Write \(C_j=\bigwedge^j\mathbb Q[\mathbb P^1(F)]\) with alternating deletion \(d\) beginning with plus. Put
\[
 G=\mathrm{PGL}_2(F),\qquad H=G_\infty,\qquad s(x)=1/x,\qquad
 A_j=J_H C_j,\qquad U_j=A_j\cap\ker(1+s),
\]
where \(J_H M\) is spanned by differences of translates. Put \(P_j=(C_j)_G\). For \(p_x\) denoting exterior multiplication on the left by \([x]\), the isomorphism used below is
\[
 \frac{U_3\cap\ker d}{dU_4}
 \ \longrightarrow\
 D(F)=\frac{\ker(d:P_5\to P_4)}{dP_6},
 \qquad z\longmapsto W(z)=-\tfrac12 p_\infty p_0 z .
\]

Here are the details to fix the sign and the field of definition. Write \(B=\ker(d:C_4\to C_3)\). Deletion gives \(D(F)=(B\cap J_G C_4)/J_G B\), by exactness of the augmented complex before coinvariants. The affine group and \(s\) generate \(G\). Decompose a numerator element as \(a-b\), with \(a\in A_4\) and \(b\in\ker(1+s)\). The common boundary \(da=db\) gives the inverse map, well-defined modulo \(dU_4\). Closed differences give zero by decomposing them into affine and inversion differences of closed chains. Conversely, when the common boundary has a simultaneous lift, subtract it from both terms. The closed affine term lies in \(J_H B\) by the equivariant projection \(dp_\infty\), and the closed odd term belongs to \((s-1)B\) by division by \(-2\). The two lifts of \(z\) can be taken as \(p_\infty z\) and \((1-s)p_\infty z/2\), whose difference is \(dW(z)\).

The external input below is \(D(k(t_1,\ldots,t_m))=0\) for every finite \(m\). This uses the [projective comparison at revision 82de364c](https://github.com/HMarcusWH/beilinson-soule-encabulator/blob/82de364c52b31b5dee701f2e5e9312b6f3e7c33e/campaign6/Comparison.md) together with [Kupers–Rudenko–Sierra, Proposition 10.5(v)](https://arxiv.org/pdf/2606.23863#page=102) and [Example 10.8](https://arxiv.org/pdf/2606.23863#page=103), passing to the filtered union of number fields. In particular the comparison step is explicit and external to the new Lean arguments.

### Active equations

Let \(z\in U_3\cap\ker d\) be a finite chain. Include its inverted labels and \(0,\infty\). Write the nonconstant labels as fractional linear functions over \(k\) of **names** \(x_i\), taking one representative of each \(\mathrm{PGL}_2(k)\)-orbit. Distinct presentations of the same label agree as functions, since a nonconstant element of \(F\) is transcendental over \(k\). Inversion is consequently formal.

Expand the affine cancellation \(z\in A_3\) as a sum of rational multiples of differences of ordered triples in the same affine orbit. The summands may be chosen on the labels already present. To see this, work separately in each signed orbit. Subtract a chosen representative with the appropriate sign, and use half the difference with an odd reordering if a stabilizer reverses orientation. Triples containing infinity are themselves affine-zero, by swapping the two finite entries. For finite triples the test is equality of ordered ratios
\[
                     r(x,y,z)=(z-x)/(y-x).
\]
Call an equality *formal* if it holds on replacing the names with independent variables. Only nonformal equalities in the chosen expansion need to be recorded.

One can record a nonformal equality as one constraint with at most six names. Alternatively introduce a name for the common ratio, or use its existing fractional linear presentation if it has one. Record two equations \(r(x,y,z)=u\) and \(r(x',y',z')=u\), with at most four names each. A constant ratio needs no new name. In this second version the two triples can be in separate bags of the tree.

### Tree theorem

Choose a finite nonempty tree with a set of names \(B_v\) at each vertex. Require that the vertices containing any one name form a nonempty connected subtree. Every recorded constraint must fit in one bag. For an edge \(e=vw\) put \(B_e=B_v\cap B_w\). For any bag or separator \(B\) put \(K_B=k(x_i:i\in B)\).

**Claim.** With the pure-field vanishing input above, the class of \(z\) in \(D(F)\) is a sum of images of classes from the algebraic closures in \(F\) of the \(K_{B_v}\). With the natural projective comparison and finite-extension transfer it is already a sum from the \(K_{B_v}\) themselves.

In particular it vanishes when all bag fields are purely transcendental over \(k\). An edge field is contained in either adjacent field. The assertion allows arbitrarily many bags and unrestricted sizes of the triple chains. Only the fields of the bags enter the conclusion.

**Step 1. Choices along oriented edges.** Delete an edge. On one side substitute all names confined to that side by values algebraic over the field of the separator. Keep the separator fixed. Preserve the equations on that side, the domains of fractional linear expressions, all required within-bag distinctness conditions, and the distinctness of the different expressions in any one name. Keep the images of every nonconstant label finite, nonzero and away from every constant label on the original list. These are finitely many equations and inequations over the field of the separator. They have a solution in \(F\), given by the original values. Clearing denominators and applying the weak Nullstellensatz over the relative algebraic closure gives the desired assignment. Make one choice for each orientation of each edge.

At \(v\), keep the names in \(B_v\) and use the choices on the components pointing away from \(v\). Denote this assignment by \(\sigma_v\). At \(e\), keep the separator and use the two choices on opposite sides, giving \(\sigma_e\). Connectedness gives a partition of the remaining names by components. Each recorded equation lies wholly in one bag and is preserved. Indeed, the names of that bag outside the substituted component which also occur inside it must be separator names. This is precisely where the connectedness hypothesis is used.

**Step 2. Collisions.** A pair recorded as nonformal remains an affine cancellation, since the entries in each of its triples are still distinct and both ratios still agree. Formal equalities hold after clearing denominators. A degenerate triple is zero by alternation. If one triple is degenerate and its partner has three distinct entries, the cross-multiplied identity forces *all three* entries of the degenerate triple to coincide. This follows by reordering the two triples together to put the repeated entries first. Such a triple has three distinct nonconstant names, by the conditions in Step 1.

For clarity, a formal affine identification involving three independent names must apply one common affine map over \(k\) in corresponding slots. The ordered ratio depends on all three names, so the partner has one entry in each name. Vary one entry of the first triple, with the others independent. At infinity the ratio tends to \(1,0,\infty\) according to its position. The corresponding fractional linear expression in the partner must tend to infinity as well. A finite limit over \(k\) would give a nonconstant expression in the two remaining independent entries. The three limits distinguish the positions, so the positions agree and each change of coordinate is affine. On equating any two independent entries the cleared identity forces their two transformed values to agree identically. Hence all three affine maps coincide. A triple collapse therefore forces its partner to collapse as well.

Triples containing infinity are still zero in affine coinvariants. The assignments commute with inversion and deletion on the full alternating chain spaces, allowing repetitions. This proves \(\sigma_v z,\sigma_e z\in U_3\cap\ker d\). The collision argument lets us make the choices on different sides independently, even when algebraic branches are forced to share values.

**Step 3. A formal alternating sum.** Replace every original name, and every substitute for that name at a specified oriented edge, by its own fresh independent variable over \(k\). Use the same variable everywhere that the same choice occurs. Denote the resulting maps by hats, with \(\widehat{1}\) the replacement using only original names. On alternating lists form
\[
             P=\widehat{1}-\sum_v\widehat{\sigma}_v
                                +\sum_e\widehat{\sigma}_e .
\]
This formal sum annihilates each individual list whose names fit in *any* bag. Root the tree at that bag. The root projection equals \(\widehat{1}\) on this list. At each other vertex its projection agrees with that of its incoming edge. For a name still present at this vertex, the path to the root includes the edge, so it is in the separator. For a missing name the substitution in both cases is the very same oriented-edge choice.

Each formal affine identification persists under each hatted assignment. For a nonformal identification the two triples are individually annihilated, possibly by rooting at two different vertices. Thus \(Pz\) is affine-zero. It is also odd under inversion and has zero deletion. Consequently \(W(Pz)\) bounds over the purely transcendental field of the fresh variables. This argument imposes no conditions on the new affine coincidences arising in Step 1.

**Step 4. Specialize the filling.** Here one must allow auxiliary vertices of a six-list filling to have poles or to collide. For a valuation with residue field \(L\), specialize an alternating projective list of length \(j\ge4\) by choosing a projective frame in which all entries have distinct reductions in \(\mathbb P^1(L)\), or send it to zero if there is no such frame. Two frames in which three common entries have distinct reductions differ by an integral projectivity with invertible reduction. This follows by normalizing the three entries to \(0,1,\infty\) using primitive coordinate vectors with pairwise unit determinants. The rule is therefore well defined on projective coinvariants.

It commutes with deletion for \(j\ge5\). If the whole list is good, this follows immediately. Otherwise suppose a face is good. In its frame the missing entry collides with exactly one other entry. The two faces obtained by dropping one of the colliding entries give opposite contributions by alternation. Another good face would share at least three entries with the first good face, and so its frame cannot separate this same collision. No other contribution is possible.

Extend scalars first to \(F\) with all fresh variables still independent. Evaluate the fresh variables one at a time by their linear places at the chosen values in \(F\). On the specific five-lists in \(W(Pz)\), infinity, zero and any finite nonzero entry remain distinct. Any collision of other entries therefore gives zero by the frame rule, exactly as with alternating substitution. Terms already containing infinity or zero in the triple vanish. Applying the specialization to the entire boundary identity gives
\[
              [W(z)]=\sum_v [W(\sigma_v z)]-\sum_e[W(\sigma_e z)].
\]
Every term on the right is defined over a finite extension of its bag or separator field.

**Step 5. Averaging to the actual fields.** For each oriented edge independently, choose a uniform Galois conjugate of its whole tuple of substitute values over the separator field. Average the proved identity over the finite product of these sets of choices. For fixed \(v\), its term depends only on outward choices. Every automorphism of \(F\) fixing \(K_{B_v}\) permutes each of their finite conjugate sets. Thus the average is invariant. The same applies to the two outward choices at an edge. More concretely, take a finite Galois extension of the corresponding field inside \(F\) containing all the relevant conjugates. The average is invariant there, since the conjugate sets are permuted within that extension. After comparison with rational K-theory it is the restriction of its transfer divided by the extension degree. This proves the claimed descent.

The conclusion uses the fields generated by the names **actually placed in a bag**. A small transcendence degree alone does not make such a field rational. For instance the field generated by \(x,y\) with \(y^2=x^3-x+1\) still contains the elliptic problem.

### Consequences and tests of the hypothesis

1. **Independent fields.** Suppose all labels come from a union of independent fields \(F_i/k\), meaning that the tensor product of every finite subfamily embeds in \(F\). Then \([W(z)]\) is a sum of images of classes from those fields. This generalizes the previous computation with 24 and 54 labels. The mixed-triple lemma from the previous audit says that every identification involving two or more independent fields is formal. Place all names from one field in one bag and join the bags by any tree. Equalities between ratios from different single fields have constant ratios by independence. Split each such equality at that constant. This gives the required tree, including when a single field contains arbitrarily many dependent functions.

2. **Dependent fields with a common ratio.** A row between two triples need not be formal when it joins different fields. For example, on free variables \(u,x,y\), use the triples \((0,x,ux)\) and \((1,y,1+u(y-1))\). Each has ratio \(u\). The two bags can use \(k(u,x)\) and \(k(u,y)\) with separator \(k(u)\). Each bag is rational even if further branches have to be specialized through finite extensions. All cycles with the stated tree property and these bag fields vanish. This illustrates the criterion on possible row constraints. One equality by itself is not a cycle.

3. **Arbitrary many constrained rational bags.** Take any finite tree. To each vertex attach a rational field \(k(t_{v,1},\dots,t_{v,m_v})\) in \(F\) and include its given generators among the names. The fields may have algebraic dependencies across the tree. Place each name in a connected set of bags containing its value. If each active equation admits the specified local description, the conclusion is zero. For this application the bags must include their chosen generators, so one is using the full rational fields. A subfield generated by a few other expressions need not be rational. One may add auxiliary names to a bag even if they are absent from the triples.

4. **Rational parameter test without a tree.** It is enough to realize the prescribed cancellations by rational functions over \(k\) in any finite number of variables with a simultaneous specialization to the required configuration. For example, if after clearing denominators the active equations can be ordered so that each solves linearly for a new name in terms of earlier ones, all solved denominators being nonzero at the original point, then the remaining names are free. The finite nonvanishings hold generically since they hold at the prescribed point. Apply Step 4 to the generic filling. This works even for a specialization to a positive-genus function field.

These consequences use only the equalities needed to present the given cycle. A complete affine incidence table can have many more rows. A cycle that survives must defeat **every** permitted choice of presentation, auxiliary names and tree producing rational bags. The case of a general dependent system with a positive-genus bag is still outstanding.

### Why changing the support needs care

[Flatness in Zeta23](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Shimura/AbelianScheme/Specialisation.lean#L73-L80) gives an injective map of stalks under a flat local map. It cannot certify that new affine relations do not appear in a fibre. [Specialization in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Divisors/LineBundles/Global/SpecializationComparison.lean#L67-L78) checks preservation of rational equivalence for a Chow group. Here the needed map was on alternating projective configurations, which explains the separate proof of Step 4. In [gln's independent-embeddings argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Curves/GenericPoints/IndependentEmbeddings.lean#L10-L21) the copies have been made independent by construction. Applying that result directly to dependent labels would lose precisely the affine rows that can create new cycles.

The formal linear argument of Step 3 is in `Research/LocalRows.lean`. Its inputs include a bijection of edges with non-root vertices at each localized triple and the agreement on that triple. Connectedness and the algebraic choices establishing those inputs are proved above. The proof does not assume that common affine cancellations are preserved by the hatted substitutions on each individual triple pair.

## 2. Comparing two projection centres

The key passage is [the centralizer comparison in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/Homology/TransitiveCanonical.lean#L92-L108). Its source is a transitive set and it asks for one element of the ambient group carrying the first image point to the second while commuting with the whole stabilizer. The conclusion compares maps on group homology. The [bar conjugation identity](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/NormalBarConjugation.lean#L59-L87) explains why inner changes of representative disappear. The [centralizer argument in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/TeichmullerForms/LGroup/PointPushing/Centraliser.lean#L218-L244) obtains a single conjugating element from agreement on generators in a specified completed group with inertia data. Its uniqueness argument uses that group. The [common-resolution theorem](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Birational/ResolutionTransport.lean#L112-L156) provides a common model, with the hypotheses of [the resolution predicate](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Birational/Resolution.lean#L19-L26). It does not impose a chosen off-curve fixed point or the allowed sequence of changes on a strict cubic.

### A rational extension of the comparison

Let \(U\le A\) be groups. Suppose every finite subset of \(A\) fixes a coset of \(A/U\). For any finitely generated \(\Gamma\le U\) fixing \(hU\), compare \(f(x)=x\) with \(g(x)=h^{-1}xh\) as homomorphisms into \(U\). Their differences on homology generate precisely
\[
                  L_b=\ker(H_b(U;\mathbb Q)\to H_b(A;\mathbb Q)).
\]
A bounding chain in \(A\) together with its boundary in \(U\) uses only finitely many entries. Move all of them at once into \(U\) by conjugation. This proves the assertion and also proves surjectivity of the displayed map.

It suffices for \(hU\) to contain an element \(c\) with finite conjugation orbit under \(\Gamma\). Then \(b=h^{-1}c\in U\) has finite orbit under the twisted action \(x\cdot b=g(x)b f(x)^{-1}\). Average the ordinary bar prisms between the vertex maps \(f(y)\) and \(g(y)b\) over that orbit. The identity \(g(yx)b=g(y)(x\cdot b)f(x)\) ensures that the average descends to right coinvariants. It gives equality on homology in all degrees. The Lean proof also allows arbitrary invariant rational weights of total one.

### The geometric test and its failure

Take \(A\) to be the subgroup of the allowed cubic plane group fixing the curve pointwise with constant normal multiplier. Take \(U\) to consist of maps regular and locally invertible at the off-curve point \(o\) and fixing it. The paper *Moving the centre of a plane cubic and rational group homology* proves the following.

* Products of at most six classical cubic involutions move any off-curve point to any other as a local isomorphism. The proof uses the growth in degree of the curves traced by successive moves.
* Every finite collection in \(A\) fixes a coset. Blow up a general point of \(E\) twice along the strict transform. Both exceptional curves are preserved at their intersection. Two quadratic changes and the preceding transitivity statement realize the intersection as a centre in the required orbit.
* On \(E:Y^2Z=X^3-XZ^2\) take the pencil through \(E\) and the nodal cubic with parametrization
  \[
                 [t(t-3)(3t+1):24+t-t^3:t-t^3].
  \]
  The nine intersections are simple with no collinear triple. For \(P=O,T\), the two base points at \(t=0,3\), let \(j_P\) exchange the residual points on the lines from \(P\) in every pencil member. Four allowed quadratic changes realize each involution. Then \(g=(j_Oj_T)^2\) has degree 37, fixes \(E\) pointwise and has normal multiplier one.
* At the node \(o=[-8:24:0]\), the two tangent multipliers are \(4,1/4\). At the intersection above a general point of \(E\) the derivative is the identity. Choose \(h\) taking the first centre locally to the second on the blowup. If \(c=hb\) with \(b\in U\) commutes with \(g^n\) for \(n>0\), then \((h^{-1}gh)^n=b g^n b^{-1}\). Taking derivatives at \(o\) gives a contradiction.

Thus the single-centralizer and finite-orbit shortcuts both fail in the geometric group. The cyclic subgroup used here has no positive rational homology above degree one. There is no conclusion that its two degree-one classes differ in the abelianization of \(U\). Still less does the example prove any nonvanishing in the unmarked group.

### The finite lattice check

For four through seven blowups I re-enumerated all 4,282 candidate subsets of exceptional classes with pairwise positive intersection. For two subsets in the same reflection-group orbit let \(K\) be their common stabilizer and \(T\) the set of elements carrying one to the other. The finite conjugation orbits of \(K\) on \(T\) have sizes \(s_i\). Then \(\min s_i\) is the smallest subgroup index which makes a single transporter centralize that subgroup, and \(\gcd s_i\) generates the image of augmentation on the integral invariants \(\mathbb Z[T]^K\). These two numbers can in principle differ. They agree in all the tested cases.

| Minimum index | Pair types | Ordered pairs |
|---:|---:|---:|
| 1 | 59 | 6,223,080 |
| 2 | 20 | 946,260 |
| 4 | 5 | 53,460 |
| 8 | 4 | 123,120 |
| Total | 88 | 7,345,920 |

The two single-pattern types with a marked gap in the supplied transfer archive contribute 11 pair types. Six have index one, four index two and one index four. The calculation uses lattice classes only, without an assertion of geometric realizability. The presence of a finite orbit is automatic in a finite group. The nontrivial measurements are the minimum index and the exact integral degree.

For each type RE2 produced a Smith certificate for the row of distinct sizes and a solution certificate for augmentation one over the rationals. The replay reconstructed the orbits and verified all 176 certificates with both producers disabled. Changing one signed matrix entry in each request led to 176 rejections.

### What would suffice now

For the marked elliptic calculation the relative homology has a filtration with factors drawn from
\[
              (L_3\otimes\chi)_C,\qquad H_1(C;L_2\otimes\chi),
                     \qquad H_2(C;L_1\otimes\chi).
\]
Here \(C\) is the common quotient after factoring out the corresponding inertia kernels and \(\chi\) records inversion. What must die is the **image** under the boundary followed by the unmarked switch map. The derivative obstruction concerns a sufficient condition for all three coefficient kernels to vanish. A proof that a particular relative class maps to zero need not compare individual derivatives. In particular any attempt to use the negative example as a counterexample to the conjecture would skip both a homological and a geometric step.

## 3. Higher weights and arbitrary fields

### What the rank proofs use

There are three distinct quantities in these sources. The dimension of a finite presentation can grow, the rank of the map from the original space can fall, and the degree or cost of a certificate may still grow. The first calculation in the transfer map, where 32 original directions all disappear but the enlarged problem has ten new ones, distinguishes the first two. The last is needed to pass between fields.

In [gln's pro-p tree proof](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/ProPTrees/RankCount/RankChain.lean#L107-L121), image containment and two dimension bounds prove exactness, with a specific connecting-map input. In [the kernel tower](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/Towers/KernelTower.lean#L471-L499), a preimage after transition is obtained by one hypothesis. A separate hypothesis says the ambiguity dies after a transition. This second statement is what makes the choice linear. In [Zeta23's coupling calculation](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/ZeroShiftSchurDichotomy.lean#L468-L508) a functional must vanish on the kernel of a particular block. After that, solving in the range gives a preimage with a controlled ambiguity. Thus all three methods require a statement on the actual kernel. Simply finding some low-rank vectors does not meet it.

For a fixed old space \(V\) of dimension \(a\), let \(N_i\subset V\) consist of combinations killed at stage \(i\) of a directed family. If the \(N_i\) increase, then for any \(b\le a\)
\[
 \dim V/\bigcup_i N_i\le b\quad\Longleftrightarrow\quad
 \exists i,\quad \dim N_i\ge a-b.
\]
Take the finitely many basis vectors of the union and move all witnesses to a common stage. The assertion gives no bound independent of parameters.

### A dense-sample criterion for a uniform bound

The most relevant idea from [stabilization in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Resolution/Simultaneous/OrbitCutoff/Stabilization.lean#L155-L191) is to insist on a witness at *each* possible remaining obstruction. The source charges persistent increases to transcendence degree, and its [uniform cutoff](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Resolution/Simultaneous/OrbitCutoff/Stabilization.lean#L387-L422) requires a one-direction cutoff and contraction estimates. The [joint estimates in Zeta23](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/S34/JointCoverage.lean#L65-L98) put all inequalities on one set of data, and [the eventual lift in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/CentralCovers/BoundedRelationCover.lean#L181-L209) uses finite presentation to choose a single sufficient length for the relations. Here is a precise way of using those ideas with algebraic families.

Let \(X\) be a Noetherian space, and \(T_s\) an increasing sequence of constructible subsets. They represent the parameters for which the desired result has a witness of cost at most \(s\). Then
\[
  \exists s,\ T_s=X\quad\Longleftrightarrow\quad
  \text{every nonempty irreducible closed }Z\subset X
  \text{ has some }s_Z\text{ with }T_{s_Z}\cap Z\text{ dense in }Z .
\]
One may take the dense sample from any subset of \(Z\), such as geometric closed points. For the reverse implication, a dense constructible subset of an irreducible space contains a nonempty relative open. On the proper closed complement use Noetherian induction. On a reducible closed set split into two proper closed sets. In either case take the maximum of the two bounds. This gives one global bound even though the samples and their bounds were chosen independently.

A useful contrapositive is stronger than just the existence of inputs requiring large witnesses. If uniformity fails, there is one irreducible closed family \(Z\) on which all the successful fixed-cost loci are contained in proper closed subsets, which may depend on the cost. There is no inference from the union of those loci being dense. For example, an increasing sequence of finite subsets can exhaust the closed points of the affine line over the algebraic closure of a finite field.

For a fixed old rank problem, let \(T_s\) be the locus where the original \(a\) directions have remaining rank at most \(b\) using witnesses of total size at most \(s\). For any finite list of allowed linear patterns these conditions are constructible if the entries are regular functions and auxiliary parameters range over finite-type varieties. One tests ranks by minors and uses constructibility of the projection. Rational coefficients in the *space of chains* should stay in characteristic zero. When boundary columns are specified by finitely many integer incidence patterns the rational ranks are computed separately once per pattern. Reducing the incidence matrices modulo the characteristic of the labels can give the wrong answer.

### Application to the proposed all-weight test

Here the reduction to representation fillings uses the earlier paper comparisons on two strings, a single relative simplex and finite faces. Fix weight \(q\ge2\), degree \(n\ge2q\), matrix size \(e\) and a bound \(M\) on the orders of the loop groups on every proper face. Take invertible matrices on the arrows of an \(n\)-simplex. Call this labelled input \(Y\) and let \(L=M!\). With \(\iota\) the specified vertex interchange, use the signed expression
\[
 f_Y=\tfrac12(1-\iota)\sum_{j=1}^n c_j
                 \big(\psi^{Lj}[Y]-e[1]\big),\qquad
          \sum_{j=1}^n c_j j^i=[i=q]\quad (1\le i\le n).
\]
The cost is the sum of squares of the dimensions of the supporting simple representation pairs in a filling, counted once per supported pair. The representation data and fillings are considered over algebraic closures. For the finite-field test the input can be defined over any finite field.

The all-weight question under the stated comparisons and lower weights asks for a cost bound depending only on \(n,q,e,M\). The criterion above gives the following replacement. On *each irreducible closed family* of these inputs it is enough to find a Zariski dense sample of geometric closed points with a common cost cap depending on the family. For all characteristics at once, use the constructible parameter space over \(\mathbb Z\), stratified into finitely many locally closed pieces. In characteristic zero work over \(\overline{\mathbb Q}\). In fixed positive characteristic use \(\overline{\mathbb F}_p\).

To see why the bounded tests are constructible, a face group of order at most \(M\) can be encoded by a finite multiplication table and matrices satisfying it. With cost fixed, there are finitely many dimensions and multiplicities for the simple factors of the input and the faces of filling lists. Record flags, isomorphisms of simple quotients, and which of the simple factors agree. Simplicity is expressed by excluding a proper invariant subspace of each possible dimension. Adams operations for a fixed exponent use fixed integral polynomials in exterior powers, so these lists have finite length bounds. For each resulting pattern the boundary problem for the coefficients is one rational linear system with fixed integer incidence data. Retain the patterns for which this rational system is consistent. All remaining conditions and their projections are constructible. This procedure never interprets a rational chain coefficient as an element of the matrix field.

On the geometric points of a finite-type space over a finite field one can test the density hypothesis by counts. On a fixed irreducible affine family of dimension \(d>0\), more than \(C Q^{d-1}\) successful \(\mathbb F_Q\)-points for arbitrarily large ratios to \(Q^{d-1}\), **at the same fixed cost**, force density. Indeed a proper closed subset has dimension at most \(d-1\). On each of its components use finite Noether normalization over the algebraic closure. Even if the normalizing coordinates are defined over an extension, the point count bound follows by choosing \(d-1\) or fewer of the original coordinates as a transcendence basis on each component, restricting to a dense open with bounded finite fibres, and using induction on the complement. This works over every finite extension of the field of definition. For dimension zero one needs the point itself.

The Noetherian argument is formalized in `Research/Dense.lean`. Its inputs include constructibility, monotonicity and the dense-sample assumption. I have not obtained that assumption for all representation families. Small finite samples with a growing cap do not establish it.

## 4. The Lean project and its comparisons

### The rank theorem

The [rectangular calculation in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MatrixApprox/Factor.lean#L416-L435) and [square calculation in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/LinearAlgebra/JordanTypes/BlockKroneckerRanks.lean#L15-L53) obtain the sum of ranks for a block-diagonal family. In the actual application the blocks are subsequently projected to two lower-dimensional spaces. The loss of rank matters. The proof in the new Lean file works directly with linear maps.

For a finite-dimensional space \(S\) of maps \(V\to U\), put
\[
 b(S)=\dim\big(\sum_{f\in S}\operatorname{im} f\big)
           +\operatorname{codim}\big(\bigcap_{f\in S}\ker f\big).
\]
There are two useful results with no geometric input.

* If a nonempty family of rank-one maps spanning \(S\) cannot be partitioned into two nonempty families spanning complementary subspaces of \(S\), then \(b(S)\le\dim S+1\). The proof recursively separates the family and bounds the loss in rank of a chosen separating map.
* Given \(f_i\in S_i\) with \(\sum_i f_i=0\), the number of specified nonzero summands is at most \(\sum_i b(S_i)-b(\sum_i S_i)\). Thus the nonzero blocks that must survive both projections can be charged to the actual dimension loss.

For the application in *A sharp transcendence degree bound for exterior relations on curve fields*, take a relation on \(r\) nonzero alternating tensors in multiplicative groups of fields of transcendence degree one. Assume there is no nonempty proper zero subsum. The paper constructs rank-one mixed derivative matrices and records their ranks after projecting away a subfamily \(A\). Write \(d(B)\) for transcendence degree, \(q(B)=d(A\cup B)-d(A)\), and \(h(B)\) for the dimension of the span of the mixed matrices on \(B\). For \(R=I\setminus A\) the needed jet inequality is
\[
  2\left(q(R)+h(R)+\sum_{j\ge3} h(\{i\in R:n_i\ge j\})\right)
          \le\sum_{i\in R} n_i .
\]
Here \(n_i\ge 2\) is the dimension of the supporting space of the \(i\)-th tensor.

The Lean theorem `WebRanks.matrix_bound` constructs the block partitions, controls the surviving blocks and carries out the extremal argument, giving \(3d(I)\le r+1\). Its precise input `RankModel` includes the jet inequality, the realization of the two dimension functions, cancellation and retention of nonzero proper subsums with no loss of transcendence degree. This distinction matters for extrapolation. An arbitrary collection of integers with a stated rank is not a realization of these hypotheses.

### The comparison still required

The separate stable primitive Lean project incorporates 16 unchanged modules from the source project in math. It represents the stable rational primitive homology of general linear groups using homogeneous chains. Its operation is tensor square minus twice exterior square. The new positive-characteristic argument compares integral polynomial representations with the same rational character on homology. It uses an integral intertwiner, Smith reduction, associated graded maps and rational averaging for the successive finite additive subgroups. The stable model now covers weight one in every characteristic. The accompanying comparison to rational Quillen K-theory is on paper.

I checked the following routes to closing that formal comparison.

* [The inverse Hurewicz induction in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/FiniteType/HurewiczInverse.lean#L258-L289) takes a simply connected space and a range of homology vanishing as input. For the stable general linear group one has to handle the fundamental group and identify primitives in the correct group completion.
* [The reduced-product argument in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/FibrantReplacement/SpecialGroups.lean#L25-L39) requires special simplicial groups and works with the specified finite coefficient rings. [The diagonal argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/Duality/SmashProduct.lean#L204-L222) assumes the comparison row by row. One needs to construct the relevant spectrum or plus construction, verify the comparison on the chosen model, and prove compatibility with the Adams operation.
* [The filtered product result in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/Homology/FilteredHomology.lean#L192-L208) and [its triple version](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/Simplicial/StageTripleHomology.lean#L55-L86) are useful after supplying a compatible finite-stage diagram. They carry a comparison through a colimit once it is available. The formal K-theory comparison also needs the maps at finite stages.

The six Lean files in this second audit prove 67 named statements. They have separate roles.

| Module | What is proved |
|---|---|
| `Transport` | Equivariant averaged prism and equality of rational homology maps |
| `Pointed` | Finite conjugation orbit criterion, finite lifting, surjectivity and injectivity implications |
| `Obstruction` | Failure of the finite-orbit condition from a representation with two incompatible power sequences |
| `LocalRows` | Alternating projection sum for local pairs, residual membership and recombination |
| `CutBound` | Rank-one product inequality, projected rank loss and \(3d\le r+1\) from the geometric input conditions |
| `Dense` | Constructible dichotomy and uniform cost from bounded dense samples on every irreducible closed family |

### Remaining proof obligations

For fixed faces, prove a generation or reduction statement that does not assume the active equations admit a tree with rational bags. The case of arbitrary functions on an elliptic curve over \(\overline{\mathbb Q}\) already tests the gap. In the marked-plane approach one must obtain the required closed marked representatives and control the actual unmarked image of the relative classes. The finite-orbit criterion cannot be imposed on all stabilizers. For all weights, prove a common cost cap on dense samples on arbitrary irreducible parameter families, or give another argument that kills the original class space. An end-to-end Lean proof must also establish the comparisons for the chosen formulation.

## Source index

The links below point to the exact ranges checked. Each description indicates the contribution or a hypothesis that restricts its use. The CSV in the archive contains both full-file and excerpt hashes. The associated Lean proofs and papers specify the mathematical claims for which the new work takes responsibility.

| No. | Repository | Source and use |
|---:|---|---|
| 1 | math | [Anchors](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/TreewidthL1/Anchors.lean#L342-L405) · Connected occurrences contain intervening paths |
| 2 | math | [TreeMarkov](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/TreewidthL1/TreeMarkov.lean#L276-L323) · Peeling a leaf outside a connected set |
| 3 | math | [BagLabels](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/TreewidthL1/BagLabels.lean#L490-L524) · Gluing bag states and the extra separator obligation |
| 4 | Zeta23 | [SeparatorTree](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorTree.lean#L230-L258) · Rooted cancellation using the edge involution |
| 5 | Zeta23 | [SeparatorTree](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorTree.lean#L450-L496) · Finite labels and local checks for a rooted tree |
| 6 | gln | [HNNExtension](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/EveryField/Operators/CompactInduction/HNNExtension.lean#L140-L166) · A telescope from the ascending HNN hypotheses |
| 7 | math | [Factor](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MatrixApprox/Factor.lean#L416-L435) · Summing ranks of rectangular diagonal blocks |
| 8 | gln | [BlockKroneckerRanks](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/LinearAlgebra/JordanTypes/BlockKroneckerRanks.lean#L15-L53) · A square matrix version via coordinate kernels |
| 9 | Zeta23 | [Increment](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/LinearAlgebra/SpectralBooks/Increment.lean#L37-L68) · Diminishing increments under enlargement |
| 10 | gln | [RankChain](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/ProPTrees/RankCount/RankChain.lean#L107-L121) · Exactness from image inclusion and dimensions in a pro-p tree |
| 11 | Zeta23 | [ZeroShiftSchurDichotomy](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/CCM/ZeroShiftSchurDichotomy.lean#L468-L508) · Kernel annihilation, existence and residual ambiguity |
| 12 | math | [Stabilization](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Resolution/Simultaneous/OrbitCutoff/Stabilization.lean#L84-L119) · Persistent increases consume transcendence degree |
| 13 | math | [Stabilization](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Resolution/Simultaneous/OrbitCutoff/Stabilization.lean#L155-L191) · A maximum witness at every kernel drop |
| 14 | math | [Stabilization](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Resolution/Simultaneous/OrbitCutoff/Stabilization.lean#L387-L422) · Uniform cutoffs keeping a finite list of marks |
| 15 | math | [Shortening](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Resolution/Simultaneous/OrbitCutoff/Shortening.lean#L215-L240) · Word shortening uses nonexpansion |
| 16 | math | [FiniteTests](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Resolution/Simultaneous/CappedMotion/FiniteTests.lean#L348-L375) · Finite tests require a valuation loss bound |
| 17 | math | [SpecializationComparison](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Divisors/LineBundles/Global/SpecializationComparison.lean#L67-L78) · Specialization respects Chow relations |
| 18 | math | [RelationLifting](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Divisors/LineBundles/Open/RelationLifting.lean#L48-L69) · Lifting relations from an open set |
| 19 | Zeta23 | [Specialisation](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/Shimura/AbelianScheme/Specialisation.lean#L73-L80) · Stalk injectivity under flatness |
| 20 | gln | [IndependentEmbeddings](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Curves/GenericPoints/IndependentEmbeddings.lean#L10-L21) · Creating algebraically independent copies |
| 21 | gln | [NoBasePoint](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Curves/GenericPoints/NoBasePoint.lean#L14-L43) · An independent point avoids the base locus |
| 22 | gln | [PlaceDichotomy](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Curves/GenericPoints/PlaceDichotomy.lean#L20-L42) · A place on a constant compositum |
| 23 | gln | [AvoidTranslates](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/Torelli/Curve/RiemannRoch/AvoidTranslates.lean#L41-L84) · Simultaneous avoidance requires sufficiently many points |
| 24 | math | [PrimeOrderApproximation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Divisors/LineBundles/Affine/PrimeOrderApproximation.lean#L50-L70) · Prescribing finitely many codimension-one orders |
| 25 | math | [ProjectiveMoving](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Divisors/LineBundles/LineBundle/ProjectiveMoving.lean#L30-L55) · Moving a rational section past a principal divisor |
| 26 | gln | [MovingDivisors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/PicardTorsionPairing/DivisorClasses/MovingDivisors.lean#L20-L30) · Moving a divisor away from a finite set |
| 27 | gln | [MovingDivisors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/PicardTorsionPairing/DivisorClasses/MovingDivisors.lean#L47-L56) · One representative avoiding two supports |
| 28 | math | [Resolution](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Birational/Resolution.lean#L19-L26) · What the resolution predicate guarantees |
| 29 | math | [Existence](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Birational/Existence.lean#L102-L117) · Resolution existence using Chow's lemma |
| 30 | math | [ResolutionTransport](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Birational/ResolutionTransport.lean#L112-L156) · Common resolution of two models |
| 31 | math | [MarkedCubic](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/PlaneCurves/MarkedCubic.lean#L453-L486) · Actual marked cubic over the complex numbers |
| 32 | math | [MarkedDisplacements](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/PlaneCurves/MarkedDisplacements.lean#L314-L328) · Control of nearby marked points |
| 33 | Zeta23 | [PadicSeriesDefs](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/CM/Sigma/PadicSeriesDefs.lean#L24-L61) · Monomial sections and Taylor data on a CM lattice |
| 34 | Zeta23 | [CurveTheta](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Lib/CM/Sigma/CurveTheta.lean#L394-L398) · Transport of sections through an isogeny |
| 35 | math | [TransitiveCanonical](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/Homology/TransitiveCanonical.lean#L92-L108) · Equality on homology by centralizing a stabilizer |
| 36 | math | [NormalBarConjugation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/NormalBarConjugation.lean#L59-L87) · Inner conjugation on the quotient bar complex |
| 37 | gln | [Centraliser](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/TeichmullerForms/LGroup/PointPushing/Centraliser.lean#L218-L244) · Comparing generator conjugators to obtain one |
| 38 | gln | [PushFromGenericPoint](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/PointPushing/PushFromGenericPoint.lean#L17-L42) · Point pushing from generic lifts |
| 39 | math | [IntegralTransgressionHomology](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/Homology/IntegralTransgressionHomology.lean#L95-L118) · Transgression surjectivity requires a perfect source |
| 40 | gln | [QuotientCoinvariants](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/CompactSupports/QuotientCoinvariants.lean#L2058-L2082) · Relative exactness under three input hypotheses |
| 41 | gln | [KernelTower](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/Towers/KernelTower.lean#L471-L499) · Choice-independent lifts after a transition |
| 42 | gln | [KernelTower](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/Towers/KernelTower.lean#L537-L562) · A pro-isomorphism via controlled composites |
| 43 | math | [BoundedRelationCover](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/CentralCovers/BoundedRelationCover.lean#L145-L179) · A finite bound for perfectness |
| 44 | math | [BoundedRelationCover](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/CentralCovers/BoundedRelationCover.lean#L181-L209) · Lifting a finitely presented source eventually |
| 45 | math | [StageRefinement](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/Configurations/StageRefinement.lean#L62-L72) · Zero fibres for genuinely new labels |
| 46 | math | [CoefficientContraction](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/Homology/CoefficientContraction.lean#L94-L115) · Contraction from a terminal object |
| 47 | math | [FilteredHomology](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/Homology/FilteredHomology.lean#L192-L208) · Homology of a filtered system of finite products |
| 48 | math | [StageTripleHomology](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/SimpleAmenable/Simplicial/StageTripleHomology.lean#L55-L86) · Transporting the comparison across three factors |
| 49 | Zeta23 | [PatchCrossing](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean#L70-L81) · A crossing condition stated as an input |
| 50 | Zeta23 | [Moments](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/New/Filling/Moments.lean#L309-L344) · Choosing a translate via a dimension bound |
| 51 | Zeta23 | [PhaseBProfile](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseBProfile.lean#L496-L511) · Finite coding requires an injection |
| 52 | Zeta23 | [DirectHalfCoverage](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/DirectHalfCoverage.lean#L65-L73) · Direct half coverage by a specific translated family |
| 53 | Zeta23 | [JointCoverage](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/S34/JointCoverage.lean#L65-L98) · Joint inequalities require compatible data |
| 54 | Zeta23 | [JointCoverageCompletion](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/S34/JointCoverageCompletion.lean#L35-L75) · Completing compatible partial certificates |
| 55 | math | [HurewiczInverse](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/FiniteType/HurewiczInverse.lean#L258-L289) · Homology to homotopy requires connectivity |
| 56 | gln | [SpecialGroups](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/FibrantReplacement/SpecialGroups.lean#L25-L39) · Reduced products require special simplicial groups |
| 57 | gln | [SmashProduct](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/Duality/SmashProduct.lean#L204-L222) · The diagonal argument needs row comparisons |
| 58 | gln | [MayerVietoris](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/EmptySupport/MayerVietoris.lean#L95-L116) · Finite relative homology needs all intersections |
