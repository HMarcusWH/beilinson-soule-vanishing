# A resolution by plane rulings

Research proof for review · 30 December 2026 · [Plane changes and finite holonomy](PLANE-SWITCHES.md) · [Second marked test](PAIR-COMPLEX.md#4-the-quotient-relevant-to-generation)

This note extends [the plane argument](PLANE-SWITCHES.md) to some **infinite** groups of loops. Use the same hypotheses, notation and rational signs as there. In particular $E$ is a fixed elliptic curve over $\overline{\mathbb Q}$. A place occupied by a mark in a plane is labelled by the rational fibration obtained by projecting from that mark.

**Theorem 1.** If the holonomy of a pairing of the closed marked lift $h$ is virtually free in each component, then
$$
                         h\in\operatorname{im}\theta+N.               \tag{1}
$$
It allows a loop with a nontorsion translation on the curve, notwithstanding its degree growth. There is also a relative group homology criterion in §4. In all cases the output is a finite rational combination of actual quartics after forgetting marks.

## 1. An infinite collection of planes

Fix one plane $P_0$ with its cubic and a centre $o$ off the curve. A model $P$ consists of a birational map out of this base plane, obtained by composing the quadratic plane changes of [§2](PLANE-SWITCHES.md#2-plane-changes) based at triples of distinct noncollinear points of the current smooth cubic. Take the model up to postcomposition with a projectivity, transporting the cubic along with it. There is no condition on intermediate projection centres. Each map identifies the abstract curve with the new cubic, whether or not its restriction as a map of planes is defined at every point of the original cubic.

The common resolution construction applies to **any finite collection of paths**, by using a tree with one path from the base to each occurrence. Any further finite collection of marks can also be blown up there. We say a model is present on such a resolution $B$ if its morphism $B\to P$ exhibits $B$ as a sequence of blowups at points of the successive strict cubics. This condition is preserved on enlarging $B$ by further such blowups. An elementary change at three proper blowup points yields another model present on $B$.

A ruling is the rational map from the base plane to a projective line given by projection from a mark in one of the models. Identify maps up to projectivity of the target line. Use the graph $R$ with these rulings for vertices and a single edge between two distinct rulings if they occur in a common plane. All marks at a plane give distinct rulings, and a common plane for an edge is not part of its label. Each plane contributes a complete graph on its marks. The graph $R$ is connected because the two plane graphs in an elementary transition share three vertices.

Let $F$ be the space of formal pentad columns, $S'$ the space on formal switch edges (with both signs), $Z$ the direct sum over planes of the finite one-cycles in their individual complete graphs. Use $C_1(R)$ for oriented edges with reversal negating them, and $C_0(R)$ for vertices. All of these are rational spaces of finite sums. Consider the sequence
$$
  F\xrightarrow{\theta'} S'\xrightarrow{\rho'} Z
   \xrightarrow{\lambda} C_1(R)\xrightarrow{d} C_0(R)
         \xrightarrow{\epsilon}\mathbb Q\longrightarrow0.             \tag{2}
$$
Here $\rho'$ places the boundary of the triangle of three common rulings at one plane and its negative at the other. The map $\lambda$ forgets the plane. The subspace $Z$ is a direct summand of the whole row space as vector spaces, but we will also need an equivariant splitting below.

**Theorem 2.** Sequence (2) is exact from $S'$ onwards.

The composition rules are immediate from the labels. Exactness at $S'$ follows from the [descending plane theorem](PLANE-SWITCHES.md#4-a-descending-plane-argument), since an input closed in the formal rows uses finitely many models and all its marks can be put on one resolution. For the next two terms we prove two height facts.

## 2. Two height facts

Work on a single $B$ as in the plane argument. At a plane $P$ write $H$ for its line class, $e_x$ for the total exceptional class over a proper mark, and also use total exceptional classes for infinitely near points. Write $L$ for intersection with a fixed ample divisor followed by the full vector of lattice coordinates as a lexicographic tiebreaker. Put $D=L(H)$ and $u_i=L(e_i)$. A class exceptional at an infinitely near point on the strict cubic has smaller weight than the class over its predecessor, because the difference is effective. Weights of effective nonzero classes are strictly positive. Use only marks that are proper blowup points at the current plane. A ruling is then represented by $H-e_x$. Equality of two ruling maps implies equality of their classes on $B$ by pulling back the fibre of a point. The converse holds for these complete pencils, since pulling the system of lines through one point to a higher blowup preserves its two-dimensional space of sections.

At another plane of line class $H'$ on $B$ write
$$
                      H'=aH-\sum b_i e_i
$$
using all the blowups over $P$. The multiplicities are nonnegative integers. We have $\sum b_i=3(a-1)$ and $\sum b_i^2=a^2-1$ by the cubic and the square. For distinct planes $a\ge2$ by the square and determination of the plane by its line class.

**One common ruling.** If $H-e_x$ occurs at the other plane then $a-b_x=1$. Subtraction gives
$$
          \sum_{i\ne x} b_i=\sum_{i\ne x} b_i^2=2(a-1).
$$
Hence outside $x$ all multiplicities are zero or one.

**Two common rulings.** If $H-e_y$ also occurs, then $b_y=a-1\le1$. It follows that
$$
                         H'=2H-e_x-e_y-e_j                            \tag{3}
$$
for one further exceptional class $e_j$. It may represent an infinitely near point. In particular, if $P'$ is lower in height, then $u_x+u_y+u_j>D$. Whenever $c$ is a heaviest proper mark of $P$ distinct from $x,y$, it follows that $u_x+u_y+u_c>D$. The three proper marks are thus noncollinear, and the change at $x,y,c$ descends. It is not necessary to change at $x,y,j$.

**Connectivity of the intersection.** Among all proper marks at $P$ let $c$ be a heaviest, assuming there is at least one. If the ruling from $x\ne c$ occurs at a lower plane using a proper mark there, then the two rulings from $x,c$ occur together at some lower plane.

Indeed use the one-ruling calculation and let $I$ be the set of indices outside $x$ with $b_i=1$. The strict height inequality is
$$
                     \sum_{i\in I}u_i>(a-1)(D-u_x).
$$
Partition the $2(a-1)$ indices into pairs. At least one pair has sum greater than $D-u_x$. Replace one member by $c$, retaining an index $j\ne c$. If $c$ already occurs in the pair replace itself. In all cases
$$
                             u_x+u_c+u_j>D.                           \tag{4}
$$
If the point for $e_j$ lies above a proper point different from $x,c$, replace it by that proper point. If it lies above $x$ or $c$, replace it by the first infinitely near point over that mark. This preserves the strict inequality by the predecessor comparison. With a proper third point use the usual plane change. We give details in the other case, since treating an infinitely near point as a third proper mark would not suffice.

Project from $x,c$ to $Q=\mathbb P^1\times\mathbb P^1$. The blowup of the two marks contracts the line $xc$ and is also the blowup of $Q$ at one point $r$. This follows in coordinates by intersecting the two lines to invert the projections. The strict cubic maps isomorphically to a smooth curve of bidegree $(2,2)$. It meets the contracted line with intersection one on the blowup. The strict transform of that line cannot pass through the chosen first infinitely near point, since otherwise $H-e_x-e_c-e_j$ would be effective, contrary to (4). Thus the latter point maps to a different proper point $r'$ of the curve on $Q$. The morphism $B\to Q$ already blows it up. Blow up $r'$ first in this description and contract the two fibres through it to a plane. Its line system is $(1,1)$ through $r'$, and its line class on $B$ is $2H-e_x-e_c-e_j$. It is a plane of the required kind. In particular the two contracted fibres meet the strict $(2,2)$ curve once each after blowup, and both ruling pencils come from proper blowup points of this plane. It is lower by (4).

To see this plane in the original orbit of proper changes, use an intermediate point $r''$ of the $(2,2)$ curve avoiding both coordinate fibres through $r$ and through $r'$. For two points of $Q$ sharing neither coordinate, the change between the associated planes is an ordinary quadratic transformation. In the first plane its third point is the image of the second point of $Q$, away from the first two marks and their line. Thus one may pass through $r''$ and use two proper changes. This intermediate chart is used only to establish membership in the orbit. It need not occur on $B$.

## 3. Exactness at the global rows

Let $z\in Z$ have $\lambda z=0$. Choose a common $B$ resolving all the input planes and marks. At a highest plane with nonzero component, every edge of that component occurs at some lower plane. Cone its one-cycle at a heaviest proper blowup point $c$. For any edge avoiding $c$ the two-ruling calculation produces a descending switch with exactly this triangle. Edges containing $c$ make no coning term. Subtract the corresponding switches through $\rho'$. The highest component disappears, and the new components are strictly lower. Repetition terminates by finite initial segments, giving $z\in\operatorname{im}\rho'$.

Now take a finite one-cycle on $R$ and choose a witnessing plane for every edge. Resolve the finite collection and the witnessing marks. Express the cycle as the sum of individual plane chains, not necessarily closed on each plane. At a highest plane, every vertex with nonzero coefficient in its boundary occurs at a lower plane. If there are any, connect them to $c$ using edges available in lower planes by §2. The sum of the boundary coefficients is zero, so a signed sum of these edges has the required boundary, including the coefficient at $c$ if it occurred. Move this edge sum from the highest plane into the chosen lower planes. Record the remaining closed component in $Z$. When its boundary was zero, simply record it. The entire calculation still uses proper blowup points on $B$. Finite descent gives the required preimage under $\lambda$. Connectivity of $R$ finishes the proof of Theorem 2.

## 4. Passage to loop groups

Let $\Gamma$ be the holonomy of a component, or any larger group of the allowed birational changes of the base plane, preserving the cubic with the permitted actions on its abstract curve, acting by local isomorphisms fixing $o$. In the ordinary problem use only the identity on the curve. In the signed problem take the character $\chi$ given by the sign of the linear part on $E$. Use the trivial character in the ordinary problem. Write $M_{\Gamma,\chi}$ for coinvariants after twisting a module $M$ by this character. All homology here is rational group homology.

The action on (2) is by precomposition with inverse maps. The stabilizer of a model embeds in the projective automorphism group of a smooth plane cubic with the indicated restriction, hence is finite. Indeed its translations preserve the degree-three line bundle, so are of order dividing three, and restriction to the cubic determines a projectivity. The stabilizer of an edge of $R$ is finite as well. After a possible exchange of two rulings, its elements preserve each. The induced action on the cubic preserves each degree-two line bundle, so has finite image by the same argument with two in place of three. An element acting trivially on the curve preserves both projections pointwise on their bases by restriction, hence is the identity by their birational product. This last assertion does not require the element to preserve the witnessing plane. The stabilizer of a formal switch is finite since it permutes its two models.

Thus $C_1(R),Z,S'$ are projective as rational group modules, with or without the twist. For $Z$ sum over model orbits, inducing the cycle space at a representative from its finite stabilizer. The other cases are the same, using the orientation signs. The inclusion of $Z$ into the full row module also splits equivariantly. Choose a projection at a representative, average over the finite stabilizer and extend along the orbit.

Let $A=\ker(\epsilon:C_0(R)\to\mathbb Q)$. Exactness gives
$$
 \frac{\ker\big(\rho':S'_{\Gamma,\chi}\to Z_{\Gamma,\chi}\big)}
      {\operatorname{im}\big(\theta':F_{\Gamma,\chi}\to S'_{\Gamma,\chi}\big)}
              \simeq H_2(\Gamma; A\otimes\chi).                       \tag{5}
$$
Indeed $C_1(R),Z,S'$ are the first three terms of a projective resolution of $A$ in degrees $0,1,2$. The next differential can use any projective module surjecting onto $F$, by right exactness of coinvariants. Equivalently $F$ itself is projective using its finite model set at a generator.

To obtain the class for $h$, choose a path from the base to each occurrence of a switch. Use the same path extended by the switch for the opposite end. Keep the sign of the induced identification of the curve. Changing a path acts by a loop with precisely its character, so gives the same signed coinvariant. Thus the marked pair cancellations hold in coinvariants of the whole row module, and hence in $Z_{\Gamma,\chi}$ by the splitting. This gives a class in (5).

The operation of discarding bad models and retaining actual switches at good endpoints is well-defined on these coinvariants with values in the actual signed switch space. For any model, evaluation at $o$ is defined by a resolution over the base blowing up only the strict cubic. Precomposing with a permitted loop preserves the image of $o$ and gives exactly the prescribed curve sign. Consequently the original $h$ is recovered. If the class in (5) is zero, the argument using [the truncated pentads](PLANE-SWITCHES.md#5-restoring-the-projection-point) now gives (1).

In particular any group $\Gamma$ of rational homological dimension at most one suffices. For a free group the free resolution from the vertices and edges of its Cayley tree has length one. For a finite-index free subgroup one can take the inverse image of the corresponding subgroup of the holonomy in the graph fundamental group, and pass to that finite covering of the graph. Every row pairing lifts. The resulting loop group is free, so its switch sum satisfies (1). Divide by the covering degree. This proves Theorem 1.

There is also a direct proof in the free case. Let $s$ range over free generators and write the signed action with the twist already taken. Choose a finite representative $b$ in $S'$ of the lifted class. Since its boundary vanishes in coinvariants,
$$
                     \rho' b=\sum_s(s-1) z_s,\qquad z_s\in Z
$$
with finite support, by telescoping words. Apply $\lambda$. The action on unoriented ruling edges has trivial stabilizers since the group is free and the stabilizers finite. Orient the edges by choosing an orientation on each orbit and transporting, absorbing the character in the basis. In a direct sum of regular modules the only relation $\sum_s(s-1) c_s=0$ is the zero relation, by the finite forest argument on a Cayley tree. Hence $\lambda z_s=0$. By §3 choose $b_s$ with $\rho'b_s=z_s$. The chain $b-\sum_s(s-1)b_s$ is closed before passing to coinvariants. Apply the plane theorem and project back. This gives a finite construction without a group homology computation.

## 5. Scope and a smaller group test

The exact sequence of $A\to C_0(R)\to\mathbb Q$ and induction from ruling stabilizers give the test
$$
 \bigoplus_{[u]}H_3(\Gamma_u;\chi)
 \longrightarrow H_3(\Gamma;\chi)
 \longrightarrow H_2(\Gamma; A\otimes\chi)
 \longrightarrow \bigoplus_{[u]}H_2(\Gamma_u;\chi)
 \longrightarrow H_2(\Gamma;\chi).                                  \tag{6}
$$
Here $[u]$ runs over the ruling orbits. Surjectivity of the first map and injectivity of the last suffice. For instance, for homological dimension at most two it is enough that each ruling stabilizer be virtually cyclic. This last case uses vanishing in degree two after restriction to a cyclic subgroup and rational transfer. For arbitrary $\Gamma$, no such restriction on the stabilizers has been proved here. Nor does a nonzero class in (5) by itself test the elliptic motivic group, since the maps to actual switches and the quotient by $N$ can lose classes.


## 6. The fundamental class of a labelled three-manifold

Use a nondegenerately labelled triangulated connected closed oriented three-manifold $L$ as in [the plane theorem](PLANE-SWITCHES.md#7-a-topological-source-of-trivial-holonomy). Work initially with actual pairs and the identity action on the cubic, so the character is trivial. The two-ruling argument gives a homomorphism
$$
                       \pi_1(L)\longrightarrow\Gamma.
$$
Here products and path comparisons are ordered to act by precomposition with inverse maps. We may choose $\Gamma$ to be the image. Let $\alpha\in H_3(\Gamma;\mathbb Q)$ be the image of the fundamental class under the classifying map.

**Proposition.** The obstruction (5) for this lift is, up to a common orientation sign, the image of $\alpha$ by (6). In particular (1) holds whenever $\alpha$ is a sum of images of ruling stabilizer classes, or whenever the homomorphism factors through a group of rational homological dimension at most two. This includes a free fundamental group even if the image has relations.

**Proof.** Give $L$ the principal discrete $\Gamma$-cover corresponding to the homomorphism, allowing a disconnected total space. Write $D_i$ for the rational simplicial chains of this cover. They are free $\mathbb Q[\Gamma]$-modules, and projecting to coinvariants gives the simplicial chains of $L$. A tetrahedron lifts with a plane model by composing transitions along a path. Incident tetrahedra agree on all ruling labels of the common face. The star of each vertex is connected through such faces containing it. Thus each lifted vertex has a well-defined ruling, equivariantly. Each edge has a well-defined oriented ruling edge.

Construct maps from $D_i$ to (2) in degrees $0,1,2,3$ as follows.

* Send vertices and edges to the labels just given.
* On every triangle choose one of the two incident planes equivariantly and use the boundary of its ordered triangle on that plane as an element of $Z$.
* On a tetrahedron, compare its own plane with the chosen plane at each of its faces. Use the edge from the chosen plane to the tetrahedron plane with the ordered common labels and the boundary sign, taking zero on equality. Sum these contributions in $S'$.

These commute with differentials. At the top, the extra face boundaries on the tetrahedron's own plane sum to zero. On the oriented fundamental cycle the top map gives the proposed switch lift, since the two occurrences of a shared triangle have opposite signs.

For a chain explanation of (6), take a free resolution $U_*$ of the trivial module for $\Gamma$. Lift the augmentation of $D_*$ to a chain map into $U_*$, which is possible by freeness of $D_i$ and exactness of $U_*$. On coinvariants it represents the classifying map, for instance by comparison with chains on a contractible free $\Gamma$-space. Lift the augmentation of $U_*$ further into (2), beginning with a lift $U_0\to C_0(R)$. The map in degree one lands in $C_1(R)$, lifting the composite $U_1\to U_0\to C_0(R)$ with image in $A$. This is precisely the connecting homomorphism construction for $0\to A\to C_0(R)\to\mathbb Q\to0$, using the shifted projective resolution of $A$ in (2). The composite and the displayed geometric chain map are homotopic through degree three. Starting with their difference on vertices, lift each successive cycle into the next term by projectivity of $D_i$ and exactness of (2), ending with $F$. Thus they agree modulo pentads on the fundamental class. This proves the proposition.

A presentation of the loop group by generators alone does not provide a factorization of the homomorphism through a free group. Likewise ordinary simplicial approximation may collapse edges. This calculation makes neither assumption for a general marked lift.

## 7. A reflection in the full pointed group

Now use the signed problem. Let $G$ be the group of all compositions of the permitted elementary changes and projectivities returning to the base plane, preserving $E$ by a translation or translated inversion, and acting by a local isomorphism fixing $o$. Let $\chi$ be the sign on $E$. The intermediate planes in such a composition need not have good centres. A ruling is *good* if it occurs at a model whose image of $o$ is off its cubic.

**Lemma.** For every good ruling $u$,
$$
                             H_2(G_u;\chi)=0.                        \tag{7}
$$

Choose a good model for $u$, write $z$ for its centre, $x$ for its mark, $m$ for the sum of its cubic and $p=m-x$ for the sum of the ruling divisor. We work in that plane and transport back by conjugation. The kernel $B$ of the action of $G_u$ on $E$ has finite index, since the degree-two line bundle is preserved. Its elements induce the identity on the base of the ruling. On the generic fibre they fix the two conjugate points of the degree-two cover individually. Over the splitting field, send these points to zero and infinity. Then $B$ embeds in the multiplication group on this coordinate, so it is abelian. A transformation over the base interchanging the two points acts on $B$ by inversion.

We construct such a transformation in the allowed group, fixing $z$. Blow up $x$ and take a smooth conic through $x,z$. Its strict transform is a section of the ruling. Choose it so that it meets the strict cubic in five distinct points $q_1,\ldots,q_5$ off $x$, away from ramification and away from the fibre at $z$. These are open conditions. Conics through $x,z$ have no other base point, can be transverse at $x$, and meet the smooth cubic simply elsewhere for a general member in characteristic zero. The section meets the fibre at $z$ at $z$ itself. The five points have distinct ruling parameters, and
$$
                         \sum_i q_i=2m-x=m+p.
$$
On the generic fibre take an affine coordinate $t$ with this section at infinity. If the two conjugate points have sum $\beta$, take $t\mapsto\beta-t$. This does not depend on the chosen affine coordinate. It induces the involution $a\mapsto p-a$ on the cubic. It is an isomorphism over every fibre where the section misses the cubic, including the fibre at $z$, and fixes the section there. Indeed locally away from the section the finite degree-two divisor has a monic quadratic equation with regular trace, even at a double point.

Here are details showing that this map uses only the allowed changes. At each of the five exceptional parameters choose a base coordinate $s$ vanishing simply there. In a local trivialization $w=1/t$ we have $\beta=c/s$ with $c$ a unit by transversality and distinctness of the two points. The fibre map in these coordinates is
$$
                        w'=\frac{s w}{c w-s}.
$$
Make an elementary transformation at $w=0$ on $s=0$, that is, blow up that point and contract the old fibre. Use $w_1=w/s$ on the new ruled surface. The next centre is $w_1=1/c$ on $s=0$. It is on the strict cubic since the branch through $w=0$ has $w=s/c+O(s^2)$. After the second elementary transformation take $w_2=(c w_1-1)/s$. Then
$$
                   w'=\frac{1+s w_2}{c w_2},
$$
a projectivity with unit determinant up to a unit scale. This resolves the map by two elementary transformations along the curve at each of the five parameters. These are local changes on disjoint fibres. The final ruled surface is isomorphic over the base to the original one by the displayed maps, which agree on the generic fibre.

Two successive elementary transformations on distinct fibres at points off the plane's exceptional section amount to (2) at the current mark and those two points. On the blowup of the three proper points the two contracted ruling fibres are the lines from the mark to the other two points. The line between those two points gives the new exceptional section on contracting them. If the current mark on the curve is $r$ and the two positions are $a,b$, the new mark is $r+p-a-b$ and the ruling sum stays $p$. Use the following order, where a repeated index denotes the second centre on that fibre.
$$
                        (1,2),(1,3),(4,5),(2,4),(3,5).
$$
Just before these five changes the marks in order are
$$
 x,\quad q_3+q_4+q_5-p,\quad q_4+q_5-q_1,\quad
 p-q_1,\quad 2p-q_1-q_2-q_4 .
$$
For the second mark the equivalent expression is $m-q_1-q_2$. It cannot equal $q_1$ or $q_3$ if the first three conic points are noncollinear and $q_1$ is not the third intersection on its tangent line with $q_2$. We discuss the tangent exclusion below. The third mark differs from $q_4,q_5$ by distinctness. The fourth differs from $q_2,q_4$ since the ruling parameters differ. Equality of the fifth with $q_3$ or $q_5$ would force respectively $q_5=x$ or $q_3=x$ by the sum. All three points used in each plane change are therefore proper and noncollinear.

For the additional tangent exclusion, fix $q_1$ generally first. There are conics through $x,z,q_1$ transverse there with remaining intersections off the tangent residual point $m-2q_1$. Alternatively for any admissible set of five points one may label $q_1$ first and choose $q_2$ among the other four avoiding this single point. Three distinct points of the smooth conic cannot be collinear. This justifies the ordering without an independence assumption on the five points. At the end the plane is identified with the original plane by the ruled isomorphism, which preserves the unique exceptional section of self-intersection $-1$ on a once blown up plane. Its descent to the plane is a projectivity. This completes the construction within $G_u$.

Finally $H_2(B;\mathbb Q)=\bigwedge^2(B\otimes\mathbb Q)$, so inversion on $B$ acts by $+1$. The constructed element acts by $-1$ after twisting by $\chi$. Finite-index descent to coinvariants under $G_u/B$ proves (7).

## 8. Reduction to third homology

Write $K=\ker\partial\cap\operatorname{im}\delta$ on complete triples as in the pair complex, and $R_5=\operatorname{im}(\delta\theta)$.

**Theorem 3.** For the full pointed group of §7 there is a linear map
$$
      \frac{H_3(G;\chi)}
       {\sum_{[u]}\operatorname{im}\big(H_3(G_u;\chi)\to H_3(G;\chi)\big)}
                       \ \longrightarrow\ K/R_5                       \tag{8}
$$
whose image contains $\delta(\ker\rho)/R_5$. In particular, assuming the [first marked test](FIRST-TEST.md), this is a surjection. This conclusion concerns actual marked lifts and needs no assumption on the ranks of the labels or a bound on the number of loops.

**Proof.** First, all the actual planes with centres can be realized from the chosen base model with $o$. A quadratic change at a triple of prescribed sum changes the embedding sum from $m$ to any different specified $n$. Choose two marks generally and the third by their required sum $2m-n$. They are noncollinear, and can be taken on distinct fibres. For instance with the first fixed the two remaining marks vary with fixed sum. If they always lay in the same fibre, that fibre would have fixed third point, whereas the fibres vary. The other coincidences exclude finitely many choices. Identify embeddings with equal sum using their complete linear systems.

For two centres on this same plane, it suffices to move between them by a composition fixing $E$ pointwise. One may insert a general third centre so that each joining line cuts the cubic simply in three points. Use any one such intersection as mark. On the specified ruling fibre the other two points are the ends, and the centres avoid both. Use a projective coordinate on this fibre with the ends zero and infinity. For any prescribed nonzero finite point $a$ on the fibre, the construction of §7 with $a$ as distinguished point gives the map $t\mapsto a^2/t$ on the fibre. It is a local isomorphism along that fibre on the blowup. Products of two such maps move one centre to the other, since the base field is algebraically closed, and act trivially on the cubic. This establishes the assertion about models. These changes between different centres are allowed paths of models, without imposing the requirement that a loop fix $o$.

There is a map from (5) for $G$ to $K/R_5$. Send a formal switch to the unmarked difference of its two actual triples when both planes are good, and to zero otherwise. To check the closed condition, give a formal row on a good plane the ordered pair of unmarked fibres, zero on repetitions. Give rows at bad planes value zero. This commutes with the boundary. Indeed for an edge from a good plane to a bad one the three fibres have a repetition, so their two-fibre deletion is zero. Membership in $\operatorname{im}\delta$ is built into the construction. Whole formal pentads map into $R_5$ by the truncation in the plane theorem, including zero on the affected ones. These operations are equivariant with the specified signs. Composing with (6) gives (8).

For a closed actual $h$ use the assertion of the first two paragraphs to lift each switch at a good plane. The opposite plane is also good. Matched rows agree in signed coinvariants. In fact two maps from the base realizing the same marked row up to one of the permitted identifications are related by a loop in $G$. On a common resolution obtained by blowups on the strict curve each map is a local isomorphism at $o$ when its image off the cubic is prescribed. Compose the first map, the matching projectivity and the inverse of the second. Its character accounts for the required orientation sign. This proves that $h$ gives a class in (5).

It remains to show that this class maps to zero in $H_2(G;C_0(R)\otimes\chi)$ under (6). Keep only the good planes in $Z$, giving $Z^+$. In $C_1(R)$ keep edges witnessed on at least one good plane, giving $C_1^+$. In $C_0(R)$ keep good rulings, giving $C_0^+$. These are orbit summands with the same twist. The first two modules are projective. Write $\partial_b$ for a group bar differential with module coefficients. A lift $b$ as a finite chain on the good switches satisfies
$$
        \rho'b=\partial_b z,\qquad z\in C_1(G;Z^+\otimes\chi)
$$
by closedness in coinvariants and the splitting of the inclusion of the good plane summands. Since $\lambda\rho'=0$, one has
$$
    \lambda z=\partial_b c,\qquad c\in C_2(G;C_1^+\otimes\chi)
$$
by projectivity of $C_1^+$. Thus $d c$ is a bar cycle with values in $A\otimes\chi$ and with vertex support in $C_0^+$. Its class is the class corresponding to $b$ in (5), up to a common sign. Indeed the two connecting maps, first for $C_1(R)\to A$, then for $Z\to\ker d$, send it successively to the class of $\lambda z$ and that of $\rho'b$ with values in $\ker\lambda$. Lifting the latter by $S'$ recovers the class of $b$.

By (7) and induction from stabilizers, $H_2(G;C_0^+\otimes\chi)=0$. Thus $d c$ maps to zero in the full vertex module homology. Exactness of (6) proves that the original class is in the image of $H_3(G;\chi)$. This proves Theorem 3.

**Remaining question.** It would suffice to prove that (8) is zero. One stronger sufficient condition would be generation of the signed third group homology by ruling stabilizers. We have no such generation proof. In particular we have not deduced anything about this degree from generation of a birational group by individual transformations.

## 9. Verification and background

From the repository root with the pinned Lean environment run

~~~sh
(cd lean && lake build BeilinsonSoule.RulingNumbers BeilinsonSoule.RulingFree BeilinsonSoule.RulingReflection)
~~~

[RulingNumbers](../lean/BeilinsonSoule/RulingNumbers.lean) proves the numerical support and cardinality assertions from the two intersections, and the inequality for replacing a member of a pair by a maximum. For the finite comparisons of weights a lexicographic vector can be converted to an integer by using a sufficiently large base. [RulingFree](../lean/BeilinsonSoule/RulingFree.lean) constructs the integral of each increment on the actual free group by its action on pairs, proves the direct-sum regular module assertion, and performs the correction under the module hypotheses in §4. [RulingReflection](../lean/BeilinsonSoule/RulingReflection.lean) proves the pivot conditions and final mark of the five changes in an arbitrary abelian group, and the last local coordinate identity over a field. For numerical incidence ranks see the [plane examples](PLANE-SWITCHES.md#8-the-concurrent-cases). The formal files do not implement algebraic surfaces or the group homology comparison.

For background on inertia and decomposition groups see [Blanc, *On the inertia group of elliptic curves in the Cremona group of the plane*](https://arxiv.org/abs/math/0703804) and [Blanc, Pan and Vust, §3](https://arxiv.org/pdf/0804.0933#page=9). The direct proof in §7 avoids needing a factorization theorem for maps with infinitely near centres. The incidence methods use the inspirations recorded in [the plane proof](PLANE-SWITCHES.md#9-reproduction-and-formal-scope).

Here are direct checks of both middle maps in (2) on the complete sets of models of §8 in the plane note. For every plane use the triangle boundaries through its first mark as a basis of its one-cycle space. Reading edges avoiding that mark gives the inverse on cycles. Reconstruct the full signed matrix of $\rho'$ and check $\lambda\rho'=0$, $d\lambda=0$ on every coordinate. The ranks are from the right, in order $d,\lambda,\rho',\theta'$.

| Blowups | Vertices | Edges | Plane cycles | Switches | Pentads | Ranks |
|---:|---:|---:|---:|---:|---:|---|
| 4 | 5 | 10 | 15 | 10 | 1 | 4, 6, 9, 1 |
| 5 | 10 | 40 | 96 | 80 | 16 | 9, 31, 65, 15 |
| 6 | 27 | 216 | 720 | 720 | 216 | 26, 190, 530, 190 |
| 7 | 126 | 2016 | 8640 | 10080 | 4032 | 125, 1891, 6749, 3331 |

Binary minor lower bounds add to the ambient dimensions. The first three rows also have six rational RE2 certificates with independent replay and sign-change rejection. With the [adapter and binary of the plane check](PLANE-SWITCHES.md#9-reproduction-and-formal-scope) run

~~~sh
python -X utf8 -IB roadmap/ruling_resolution.py --engine ../RE2-76 --native ../re2-76-target/release/encabulator-mcp-native.exe --out ../ruling-cases
python -X utf8 -IB roadmap/ruling_resolution.py --engine ../RE2-76 --out ../ruling-cases --replay
(cd lean && lake build BeilinsonSoule.RulingDiagram)
~~~

The [diagram argument](../lean/BeilinsonSoule/RulingDiagram.lean) treats the comparison in (5)–(8) via the two commuting differentials. In particular it proves both directions between the two quotient tests for related chains, and constructs the related chains under the specified lifting hypotheses. Exactness of the geometric resolution, interpretation of the bar modules and verification of the sufficient vertex condition remain external.
