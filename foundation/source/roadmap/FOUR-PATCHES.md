# Gluing rational subfields on a curve

29 December 2026 · Research proof for review · [Projective comparison](../campaign6/Comparison.md) · [Earlier matrix gluing](TWO-FIELDS.md) · [Involutions](FAREY.md)

Let $k=\overline{\mathbb Q}$ and $F=k(X)$ for a smooth connected projective curve. Use the alternating projective configuration spaces $P_j$ and $D=\ker(d:P_5\to P_4)/dP_6$ of [the comparison](../campaign6/Comparison.md). A rational subfield means $L=k(t)$ with $t\in F$ nonconstant. A list is defined over $L$ when its two parameters after normalization lie in $L$. The individual points in its original chart may have larger fields of definition.

**Theorem 1.** Suppose a projected cycle is a finite sum $z=\sum z_i$, with $z_i\in P_5(L_i)$ for rational subfields $L_i$ of $F$. No individual closedness is required. Then $z$ bounds in each of the following situations.

1. There are at most four fields, of arbitrary indices.
2. There are arbitrarily many fields but their intersection contains a nonconstant element.
3. All $F/L_i$ are Galois, with no bound on the number of fields.
4. The overlap graph admits an elimination of degree at most two, as described in §4. If each four distinct fields have intersection $k$, elimination of degree at most three suffices.

This includes curves of positive genus. A list whose two normalized coordinates generate a positive-genus field is outside the hypothesis. In particular involutive lists $H(x)$ lie in the scope of the calculation, but [the direct argument](FAREY.md) on that family has no field-count restriction and does not need the rational-field comparison for transcendental parameters.

## 1. A fixed-space argument

We use the natural characteristic-zero [comparison](../campaign6/Comparison.md#3-identifying-the-coefficient-module) with $K_4^{(2)}$ on rational coefficients, including the comparison input from [Kupers–Rudenko–Sierra, Proposition 10.5(v)](https://arxiv.org/pdf/2606.23863#page=102). Thus $D(k(t))=0$ by localization and the constant-field calculation. For a finite Galois extension $N/L$ we have $D(N)^{\operatorname{Gal}(N/L)}=D(L)$ by transfer. Here the identification is natural under automorphisms, as is the description by the double Steinberg coefficient. Restriction to $N$ is injective. The projective comparison and these field inputs are on paper.

Suppose $h$ is nonconstant in every $L_i$. Take a finite Galois closure $N/k(h)$ containing $F$, and put $G=\operatorname{Gal}(N/k(h))$ and $H_i=\operatorname{Gal}(N/L_i)$. Average a linear section of the deletion map on its image over $G$. Denote the equivariant section by $s$. Each
$$
 z_i-s(dz_i)
$$
is a cycle fixed by $H_i$, so its class vanishes in $D(N)$. Their sum is $z$ by linearity. Restricting to $N$ therefore proves assertion 2. This argument works with any finite collection of subgroups of a common finite action for which the associated fixed spaces of the homology are zero.

For assertion 3 in genus at least two take the finite automorphism group of $X$ and its fixed field. In genus zero $D(F)=0$. In genus one choose an origin and let $T=X(k)/X(k)_{\rm tors}$, a rational vector space. A finite subgroup giving a rational quotient has a common fixed point on $T$ by averaging. This point is unique since the group contains an element with nonidentity linear part (a finite translation quotient has genus one), and $1-\alpha$ for such a linear part is an isogeny.

Two groups with different fixed points on $T$ have no common nonconstant invariant function. Otherwise the generated group would act over a finite extension and be finite. Groups with the same fixed point generate a finite group. Translate a representative to the origin and observe that every translation part is torsion. Finitely many such points and their images by the finite group of origin-preserving automorphisms generate a finite subgroup. It remains to separate the different fixed points. In each block the boundary is constant, since a nonconstant cross ratio can occur only in one block. The correction by a constant chain is justified in §2. Apply assertion 2 to each block.

## 2. The part detected by a rational subfield

For $k\subseteq L\subseteq F$ set
$$
 V_L=(L^\times/k^\times)\otimes_{\mathbb Z}\mathbb Q,\qquad V=V_F .
$$
The spaces $V_L$ embed in $V$ and commute with finite intersections. For an element in the intersection clear the finitely many denominators and take a common positive power of its representative. Constants are in every field. The same intersection rule holds for exterior squares by taking adapted bases for two subspaces and iterating.

There is also a compatible basis on the $P_4(L)$. Choose one orientation for each surviving anharmonic orbit of cross ratios. An odd stabilizer gives zero. Membership in $L$ is constant along an orbit. We use
$$
 P_4(k)\cap dP_5(F)=dP_5(k).
$$
Indeed, specialize a finite equality at a $k$-point of the curve avoiding poles, collisions and degeneracies of the finitely many normalizations used in the equality. Thus, if the boundaries of blocks in §1 are constant, they are boundaries over $k$. Choose one linear section of $d$ on this constant image. Its corrections sum to zero. This also applies to the decomposition into connected components below.

For a rational $L$, the following elementary isomorphism will be important.
$$
 \frac{P_4(L)}{P_4(k)+dP_5(L)}
  \ \xrightarrow{\ \sim\ }\ \bigwedge^2 V_L,\qquad
 [x]\longmapsto x\wedge(1-x).                                    \tag{1}
$$
The formula is alternating and kills the five terms by expansion. The map is natural for inclusions. For $L=k$ both sides vanish. Every nonconstant intersection of rational subfields is rational by Lüroth's theorem.

Here is a direct proof. Work on the line with function field $L$. If $x=A/B$ has degree $d>1$, take one point over each of $0,\infty,1$ and the degree-one function $y=l/m$ taking the same three values there. In homogeneous notation $A,B,B-A$ are divisible by $l,m,m-l$ respectively. Each of $y/x,(1-x)/(1-y),y(1-x)/(x(1-y))$ has degree at most $d-1$ by cancellation of two factors in a pair of forms of degree $d+1$. The five terms decrease the degree. Hence degree-one symbols span modulo constants and boundaries.

Write such a symbol as $(a,b,c,t)$, with $a,b,c$ constant in the projective $t$-line. In divisors it maps to
$$
 (e_b-e_a)\wedge(e_c-e_a).
$$
The divisor map on the line identifies $V_L$ with all rational degree-zero divisors. The displayed triangles generate the exterior square. Their only relations, besides alternation, come from the four faces on four vertices. For example cone from a fixed vertex and use the basis of differences from that vertex. Each four-face relation comes from the boundary of $(a,b,c,d,t)$ modulo constants. This proves (1).

## 3. From projected cycles to skew tensors

Let $T$ be an arbitrary rational functional on $P_5(F)$ vanishing on $dP_6(F)$. Choose $c_i$ on $P_4(L_i)$ with $T=c_i d$ on $P_5(L_i)$, possible by $D(L_i)=0$. Require all $c_i$ to agree on the constants. Indeed first prescribe their common value on $P_4(k)$ extending the forced assignment on $dP_5(k)$, then extend over the sum with $dP_5(L_i)$ using the equality in §2, then to the full space.

Put $V_i=V_{L_i}$. On an overlap the difference $c_i-c_j$ descends by (1) to a functional $g_{ij}$ on $\bigwedge^2(V_i\cap V_j)$. Use $g_{ji}=-g_{ij}$. On each triple,
$$
 g_{ij}-g_{ik}+g_{jk}=0\quad\text{on }\bigwedge^2(V_i\cap V_j\cap V_k).              \tag{2}
$$

For $b_i=dz_i$, write $b_i=\sum_j b_{ij}$ with $b_{ji}=-b_{ij}\in P_4(L_i\cap L_j)$. For every basis symbol the coefficients sum to zero. Distribute them along a star on the indices containing it. Map $b_{ij}$ by (1) to $x_{ij}$. Then
$$
 x_{ji}=-x_{ij},\quad x_{ij}\in\bigwedge^2(V_i\cap V_j),\quad
 \sum_j x_{ij}=0,\qquad
 T(z)=\sum_{i<j}g_{ij}(x_{ij}).                                         \tag{3}
$$
Call these $x_{ij}$ a flow. An elementary triangle has one common value on $ij,jk,ki$ supported on the triple intersection. It pairs to zero in (3).

Conversely, every such flow comes from a cycle in the stated collection of fields. Lift its edges antisymmetrically by (1). At $i$ the sum of the lifts has the form $dz_i+a_i$ with $a_i$ constant. Thus $\sum_i a_i$ belongs to $dP_5(F)\cap P_4(k)=dP_5(k)$. By changing one $z_i$ by a constant chain arrange $\sum_i a_i=0$. Subtract constant edge lifts of this last relation, again along a star. This proves the assertion. Consequently the pairing in (3) on flows modulo triangles is an exact test of the image in $D(F)$ for the chosen fields. Arbitrary functionals satisfying (2) need not come from a global $T$.

## 4. Eliminating a field

The overlap graph has one vertex per field. Join two vertices when the intersection is nonconstant. It suffices to start with any graph supporting the particular flow in (3). An elimination of degree at most $d$ removes a vertex with at most $d$ remaining neighbors, connecting its neighbors pairwise before proceeding. Empty or zero intersections can always be omitted. A degree-one flow is zero there. At degree two the two values are opposite, hence supported on the triple intersection. Subtract the corresponding triangle. These observations prove the first part of assertion 4.

Here is the degree-three step. For three vector subspaces $A,B,C$ with $A\cap B\cap C=0$, let $x,y,z$ lie in their respective exterior squares and satisfy $x+y+z=0$. Then there exist
$$
 u\in\bigwedge^2(A\cap B),\qquad v\in\bigwedge^2(A\cap C),\qquad
 w\in\bigwedge^2(B\cap C)
$$
with $x=u+v,\ y=-u+w,\ z=-v-w$.

To prove this view a bivector $x$ as a finite-rank map $V^*\to V$ satisfying $\phi(x\psi)=-\psi(x\phi)$. Its support is its image, as follows by choosing a basis on a finite subspace containing the vector factors. In particular it annihilates forms zero on its support. Choose maps $a,b,c:V\to V$ with sum the identity and vanishing on $A,B,C$ respectively. These exist by taking a left inverse to
$$
 V\longrightarrow V/A\oplus V/B\oplus V/C.
$$
Put $u=xc^*$. Since $zc^*=0$, also $u=-yc^*$. Thus its image lies in $A\cap B$ and $cu=u$. It follows that $u=cxc^*$ is skew. Similarly $v=xb^*$ is skew, supported on $A\cap C$, and $w=ya^*$ is skew, supported on $B\cap C$. The three equations follow immediately. All maps constructed have finite rank.

Apply this to the three outgoing edge spaces $V_i\cap V_j$ for a vertex $i$ and its neighbors $j$. Their common intersection is zero precisely in the case needed for the degree-three step. Subtract the three triangles supplied by $u,v,w$. Now all incident entries at $i$ are zero. This proves the second part of assertion 4. For four fields either this step applies or all four have a common nonconstant element, covered by §1. The proof of assertion 1 follows because linear functionals separate rational vector spaces.

## 5. Relative form and the limit of triangle splitting

Assertions 1, 2 and 4 also work for one-variable rational patches over any algebraically closed characteristic-zero base $k$ inside an arbitrary field $F$, with conclusion that the class comes from $D(k)$. Apply the argument to functionals zero on the constant group and use localization $D(k(t))=D(k)$. Specialize finite constant equalities on a finitely generated model over $k$. For assertion 2 the compositum of the patches is finite over $k(h)$, so take a normal closure of that compositum and do the averaging modulo the constant group. Restriction back to the compositum is injective modulo constants by transfer, since the transfer of a restricted constant is the degree times that constant. The same relative conclusion holds for assertion 3 on a curve.

There is a sharp limit to the **abstract linear argument** with no extra conditions on $V_i$. In $V=\mathbb Q^4$ let $n_0,\ldots,n_3$ be the coordinate forms and $n_4$ their negative sum. Let $V_i=\ker n_i$ and put
$$
 x_{ij}=\iota_{n_j}\iota_{n_i}(e_0\wedge e_1\wedge e_2\wedge e_3).
$$
This gives a nonzero flow. Each $x_{ij}$ is supported on $V_i\cap V_j$ and the divergence vanishes by $\sum n_i=0$. Every triple intersection has dimension one, so there is no nonzero triangle. A comparison supported only on edge $01$ can take value one on this flow while satisfying all of (2). These vector spaces have not been identified with the unit spaces of a field diagram, nor has the comparison been obtained from a projective cocycle. This example leaves both the unrestricted patch theorem and the vanishing question open.

## 6. Reproduction

~~~sh
(cd lean && lake build BeilinsonSoule.FourPatches BeilinsonSoule.PatchAverage)
python -X utf8 -IB roadmap/overlap_flows.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/overlap_flows.py --engine ../RE2-alpha11 --solver PATH --lean LEAN --out ../alpha11-overlap
~~~

[SkewFlows](../lean/BeilinsonSoule/SkewFlows.lean) proves the splitting with a range bound. [TetrahedronFlow](../lean/BeilinsonSoule/TetrahedronFlow.lean) constructs the four triangles. [FourPatches](../lean/BeilinsonSoule/FourPatches.lean) proves cancellation against compatible comparisons on the indicated domain. A linear functional on a subspace can be extended to the full space for that statement. [PatchAverage](../lean/BeilinsonSoule/PatchAverage.lean) constructs the averaged section and proves the finite group argument from fixed-cycle exactness. Equation (1), the field identifications, and the passage to the hypotheses of these Lean theorems are on paper.

[The script](overlap_flows.py) uses the [alpha.11 engine](ALPHA11.md). It checks four coordinate blocks in dimension eight, omitting block $i$ at vertex $i$. There are 36 skew edge coordinates, divergence rank 32 and triangle rank 4. In §5 there are ten coordinates and rank nine. Removing the fifth vertex leaves six coordinates and rank six. The native signed joint solver and a separate formal replay recover triangle coefficients $(1,-3,7,-5)$ in the block case and ten ones under the pin $x_{01}=1$ in the five-wall case, using the displayed generator as basis on each edge. They give a separating functional for that pin after deletion of the fifth wall. Both altered orientations and the altered pin are rejected. The finite computations test signs and scope.

The construction in §1 uses the same averaging pattern as [the equivariant lift in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/WildCovers/EquivariantLift/Averaging.lean). Here it acts on a rational section of the entire boundary image. The use of a single compatible correction is parallel to [the simultaneous tests of zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4). The use of divisors to retain independence on a finite set of functions is related to [the finite curve test in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Reconstruction-of-Function-Fields-from-Mod-ell-Milnor-K-Theory-October-5-2026/mod-ell-bogomolov-pop.pdf) §4. None of their arithmetic conclusions is used here.
