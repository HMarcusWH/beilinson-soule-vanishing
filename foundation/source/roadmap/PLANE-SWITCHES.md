# Closed marked lifts on a common rational surface

Research proof for review · 29 December 2026 · [Pair complex](PAIR-COMPLEX.md) · [Earlier local links](PAIR-LINK.md) · [Verification](plane_switches.py)

Let $E/k$ be elliptic, $k=\overline{\mathbb Q}$. Keep the rational spaces $S,C,A_3$ and maps $\rho,\delta,\theta$ of the pair complex, before or after simultaneous translations and odd inversion. A marked lift $h$ is **closed** when $\rho h=0$. The second test asks for $h\in\operatorname{im}\theta+N$, where $N=\ker\rho\cap\ker\delta$.

Here is a sufficient condition with no restriction on the number of switches or how their marked rows overlap. It is an alternative to requiring a particular attachment pattern in the 27-page brief, pp. 10–11.

## 1. Statement

A plane for $E$ means the complete plane embedding by a degree-three line bundle. Its degree-three projection pencil is specified by a centre $z$ outside the cubic. A choice of a mark $x$ on a fibre retains the other two points as an effective divisor, the *residual pair*. In a switch the three residual pairs and their orders are retained in a second plane with a second centre. Between its two planes use the quadratic transformation based at the three marks, as detailed below.

Form a finite graph as follows.

1. Clear denominators in $h$. Use one vertex for each occurrence of a switch end, with its own plane, centre and ordered triple of marks. Join opposite ends of each switch by its quadratic transformation. Use the inverse on reversal.
2. Take the three signed two-mark deletions at each end, including the end sign and the coefficient sign. Pair cancelling occurrences. Join their vertices by the plane projectivity matching the two-mark rows. In the signed quotient include the chosen translation or translated inversion on $E$, and reorder the two marks with the permutation sign. The combined signs must cancel.

The second step is possible by closedness. Two marked fibres determine the pencil. A translation or translated inversion matching the complete rows identifies the line bundles, induces a projectivity and takes centres to centres. A row killed by its own stabilizer can be paired after doubling the whole chain. Ordinary repeated coefficient copies may be used. Multiple edges are allowed.

In each component take the group of birational maps of a base plane obtained by composing transitions around loops. Changing base vertex conjugates this group. Call it the holonomy of the chosen pairings.

**Theorem 1.** If the pairings can be made with finite holonomy, then
$$
                      h\in\operatorname{im}\theta+N.                  \tag{1}
$$
In particular $\delta h$ has a finite quartic filling. For trivial holonomy there is no need to take a covering graph. It suffices that the loop group have bounded degree, as proved in §6 below.

The hypothesis concerns maps of planes. Agreement on the centre and on the embedded curve by itself would be weaker. We do not know that every closed lift has such pairings, even allowing changes in $N$. The theorem alone does not assert vanishing of the elliptic motivic group.

## 2. Plane changes

Use $H$ for the class of a line in a plane, $m$ for its sum on $E$, and $e_x$ for the total exceptional class over the point $x$ blown up once. A triple in a nontrivial switch consists of marks $x,y,z'$ on different fibres. Here $z'$ denotes a point of $E$, distinct from the projection centre $z$. Its other plane has sum
$$
                     n=2m-x-y-z'.
$$
The three marks are noncollinear since $m\ne n$. The quadratic change has new line class
$$
                   H'=2H-e_x-e_y-e_{z'} .                            \tag{2}
$$
It is given by $[X:Y:Z]\mapsto[YZ:XZ:XY]$ in the frame of the three marks. Blowing them up exchanges the exceptional curves with the opposite sides. The restriction of the conics through the three points is the complete degree-three system on $E$. Indeed there is no kernel since the cubic is irreducible, and both dimensions are three.

The exceptional class opposite $x$ is $e'_{x'}=H-e_y-e_{z'}$, with mark $x'=m-y-z'$ on the same abstract $E$. Thus $H'-e'_{x'}=H-e_x$ as ruling classes, and similarly for the other two. Projection from the mark is the pencil of that ruling. Its member through the distinguished point cuts the same residual divisor at both ends. The plane centre lies on none of the sides because the three fibres are distinct. Its transformed point is outside the new cubic, and its pencil contains exactly the required three marked fibres. These observations identify the transition geometrically, including tangent fibres using their scheme multiplicities.

For four distinct marks with no collinear triple, the four changes of triples together with the original model give five plane models. The five common ruling labels are
$$
                    H-e_i\quad(1\le i\le4),\qquad 2H-\sum e_i .
$$
Each model displays all but one of the labels. Two models are related by (2) on the three common labels. These statements follow either by substitution in (2), or by contracting the five sets of four disjoint exceptional curves on the blowup. In a plane displaying four labels, the four corresponding points are distinct with no collinear triple. For example after changing at the first three, the fourth point is off the contracted sides and the three new coordinate lines avoid it. When all five centres stay off $E$ and the four fibres are distinct this is exactly the [ordered pentad](QUARTIC-SWITCH.md#3-signs-and-the-projected-boundary). All centre-free arguments below take place on models, retaining the line classes on the same surface.

## 3. A finite resolution

Assume first that holonomy is trivial. Transport each plane back birationally to the base plane. The result is independent of the path. On the curve these identifications allow the indicated translations and translated inversions. Multiply a transported occurrence by the sign of its curve identification. This sign is identical at the two ends of a switch. It makes the two matched marked rows cancel literally at the same plane. It also recovers the original coefficient on projecting back to the signed quotient. In the ordinary problem all these curve identifications and signs are the identity.

All the resulting plane maps have a common resolution $B$, a sequence of blowups at points of the successive strict transforms of $E$. From every one of the planes $B$ has this description. To see it, follow a finite spanning tree. Whenever the next transition is quadratic, arrange that the three proper marks in the current plane have been blown up. If any is missing, blow up its point on the strict transform of $E$ in $B$. In the description over the current plane we can do these three blowups first, since centres elsewhere commute with them. Use (2) on the intermediate plane blowup. It is also a blowup of the next plane at three points on the cubic, followed by the same remaining blowups. This proves the assertion inductively, including successive centres above the same point. Non-tree identifications agree as rational maps, hence as morphisms to a plane. If necessary include each remaining edge in this procedure as well. There is one distinguished point $o\in B$ over the base centre. Every original centre is its image, since (2) is an isomorphism near each centre in the graph.

For finite holonomy, replace the graph component by the finite graph recording the composite map from the base vertex. Over each vertex the maps form a torsor under the loop group, and each incident edge lifts exactly once at every copy. In this graph the holonomy is trivial. Divide by the common fibre size after projecting the result. This operation uses finite rational chains.

Fix $B$ and now ignore $o$ temporarily. Use **all** plane morphisms of the indicated kind from $B$, identifying target projectivities. Each plane is determined by the numerical class $H$, since in a point blowup of the plane the line and total exceptional classes are a basis of the Picard group with diagonal form $(1,-1,\ldots,-1)$. These classes distinguish numerical classes. The complete system of $H$ gives the morphism since a blowup has direct image of the structure sheaf equal to the structure sheaf. There are finitely many proper blowup points at each plane, and the total exceptional class for each such point is unique.

A formal switch edge uses any three distinct noncollinear proper blowup points. It goes to the plane given by (2). The ordered labels of the three rulings are shared by both ends. A formal row consists of a plane and two ordered such labels, alternating in them. A formal pentad uses any four such points with no three on a line. The incidence on edges is the signed sum of the three two-label deletions at the first end minus the same sum at the other. The incidence of a pentad on the ten edges is the usual two omissions with sign $(-1)^{i+j-1}$ for $i<j$ numbered from zero, ordered first from the plane missing $i$ to the one missing $j$. Reordering the residual three labels multiplies by its sign. The square is zero by double deletion at each plane.

The transported input is a closed chain on this formal system. Paired rows are literally at one plane with identical proper points. Even if different copies of a marked row at one actual pencil now belong to different models, every chosen pair has remained together.

## 4. A descending plane argument

**Theorem 2.** On this centre-free system all finite closed formal switch chains are sums of formal pentad columns. Integral inputs can use integral coefficients.

Choose an ample integral class $D$ on $B$. For line classes order the integer $D\cdot H$ first, breaking ties lexicographically by all lattice coordinates of $H$ in a fixed basis. Call this ordered vector $L(H)$, extending $L$ additively to all classes. Each initial segment in this order on line classes is finite. Indeed $H^2=1$, and in the diagonal real space the orthogonal complement of $D$ is negative definite since $D^2>0$. Bounding $0<D\cdot H\le c$ bounds the component in the direction of $D$, hence bounds the whole vector by its norm equation. The lattice is discrete. No finiteness of the set of all models is assumed.

Take a highest plane of a nonzero closed finite input. Orient all its incident switches outward and put
$$
                      d=L(H),\qquad u_x=L(e_x).
$$
The triple of each such switch satisfies
$$
                             u_x+u_y+u_{z'}>d .                        \tag{3}
$$
This follows immediately from (2) and distinctness of the plane classes. In turn (3) implies noncollinearity for any three distinct proper blowup points. A line through all three would give an effective class $H-e_x-e_y-e_{z'}$ by pulling back its strict transform from their blowup. Its intersection with $D$ would be positive, contrary to (3).

At this plane the signed incident triangles form an ordinary two-cycle on the proper marks, since the row at the plane is exactly deletion on the three marks. Choose a mark $a$ maximizing $u_a$ among the marks used. Cone the cycle at $a$ in the alternating simplex. A triangle containing $a$ gives zero tetrahedron. For each of the others, all four triples of the resulting tetrahedron satisfy (3), by replacing any one summand with $u_a$. They give the four lower neighbours of the original plane in a formal pentad. Thus every coning tetrahedron is permitted. The boundary of the cone is the incident two-cycle, including the triangles originally containing $a$. Subtract the corresponding signed pentads, oriented to give these tetrahedron boundaries at the plane. All their edges away from this plane have both ends strictly lower. This removes the plane and preserves closedness. Finite descent proves the theorem.

**Dual proof.** Assign an alternating edge value $f(v,w;x,y,z')$ with values in any abelian group, negating on end reversal. Suppose its signed sum on each pentad is zero. Then there are skew pair functions $g_v$ on the planes such that
$$
           f(v,w;x,y,z')=d g_v(x,y,z')-d g_w(x,y,z')                 \tag{4}
$$
for that edge, using the common ruling labels. Here $d g_v(x,y,z')=g_v(y,z')-g_v(x,z')+g_v(x,y)$. Construct in increasing order. For a descending triple put $F_v=f(v,w)+d g_w$, with $w$ the lower neighbour. Put it zero on other triples. Define $g_v(x,y)=F_v(a,x,y)$ using a heaviest proper mark at $v$ whenever any switch descends. For descending triples containing $a$, (4) follows by alternation. For others, the six edges among the four lower neighbours already satisfy (4). In the ten-term relation use those six expressions. What remains is the ordinary four-term identity on $F_v$, giving (4). This constructs one potential on all rows, with all earlier choices retained.

## 5. Restoring the projection point

Call a model good if the image of $o$ is outside its cubic. A formal edge whose ends are both good gives an actual switch. Indeed starting at a good end, the other end fails to be good precisely when the centre lies on a line through two of the three proper marks. Those are exactly the contracted sides in (2), and the quadratic map is an isomorphism elsewhere off the cubic. Equivalently two of the three marks give the same projection fibre. Delete every edge having a bad end. Keep the others as actual switches, respecting signs. Write $p$ for this linear operation.

For a formal pentad $T$ there are two cases.

* All five ends are good. At any one plane the four marks have distinct fibres, since a side through its centre would cause a bad neighbour. Hence $p(T)$ is an actual pentad column.
* There is a bad end. Then
$$
                                 \delta p(T)=0.                       \tag{5}
$$
To prove it, group the contributions at each of the **good** planes separately. Its four marks include two with the same fibre since it has a bad neighbour. The signed sum of the four triples of fibres is the deletion of a list with repetition. It is zero. The terms omitted in $p$ already give zero in this sum, since each omitted triple has a repeated fibre. This proves (5) with no condition on how many other ends are bad.

In general a truncated pentad of the second kind need not have zero marked boundary. Apply $p$ to the *sum* provided by Theorem 2. The original switches survive, since the original projection points were all off the cubic. Subtract the actual pentad columns. The remainder is closed because both the input and these actual columns are closed. Its unmarked image vanishes by (5), so the remainder belongs to $N$. This proves (1).

In dual terms evaluate a functional on unmarked triples at every good plane and set its value to zero on bad planes. On a triple in a good plane use zero for a repeated fibre. The difference between the two plane evaluations is then zero on any edge incident to a bad plane. A functional killing $\delta\theta$ satisfies the ten-term relation at every pentad by (5). Equation (4) is the corresponding primitive on the formal rows.

## 6. The bounded-degree criterion

**Lemma.** In Theorem 1 the loop group is finite if and only if its degrees are uniformly bounded. Every element inducing a nontorsion translation on the cubic has degrees of its positive powers growing at least linearly.

Here is a direct proof. A finite list of fundamental loops and their inverses generates the group. Every map considered admits a resolution by successive blowups on the strict cubic at both ends, by the construction of §3 applied to a path. In the source lattice write the target line class as $dH-\sum b_i e_i$. Then $d$ is the degree, $b_i\ge0$ since the target line class is nef and $e_i$ effective, and
$$
              \sum b_i=3(d-1),\qquad \sum b_i^2=d^2-1 .             \tag{6}
$$
Use intersection with the strict cubic and the square of the line class, respectively. Denote by $q_i$ the point on the abstract source curve under the blowup centre, with infinitely near centres recorded at that same point.

For a composite, all required centres on the source curve lie among the inverse images of the successive finite lists of centres under the preceding curve maps. Indeed over the intermediate plane two sequences blowing up only the strict cubic have a common refinement given by the maximum of the two chain lengths over each point. To continue from one sequence to that refinement add only the missing blowups on the strict cubic. This also extends the resolution already obtained over the original source. Extra blowups give coefficient zero on an already resolved system.

Suppose $g$ induces $x\mapsto x+t$. In a resolution of $g^r$, the points $q_i$ are $q_i^0-j_i t$ for $0\le j_i<r$, with $q_i^0$ in a fixed finite set. Restrict its target line class to the source cubic. The sum of that line bundle is $m-3rt$. Consequently
$$
        \left(3r+\sum b_i j_i\right)t
                     =(1-d)m+\sum b_i q_i^0 .                        \tag{7}
$$
If $t$ is nontorsion choose a linear functional on the rational span of the points sending $t$ to $1$. The left side is at least $3r$. By (6) the absolute value of the right side is at most $(d-1)(|m|+3\max |q_i^0|)$ in this functional. This proves the claimed growth.

With a uniform degree bound the subgroup of translations in the curve action is torsion. It is finitely generated since it has index at most two in the finitely generated image, hence finite. Thus every word can be resolved over a fixed finite set on $E$ by the composite observation. For degree at most $D_0$ it suffices to retain at most $3(D_0-1)$ successive blowups over each point of this finite set. Indeed positive multiplicities in a chain precede the zeros. For consecutive centres the strict exceptional curve has class $e_i-e_{i+1}$, or this class is effective after further pullback, so nefness gives $b_i\ge b_{i+1}$. These assertions use that all subsequent centres follow the smooth strict cubic. After omitting trailing zeros the line systems therefore have only finitely many possible classes on one finite blowup. They are complete nets by §3. Maps giving the same class differ by a target projectivity preserving the cubic. There are finitely many possibilities since their curve actions belong to the finite image and a projectivity fixing the cubic pointwise is the identity. This proves the lemma.

It is important that the bound concern *all words*. The number of initial switches, or the largest degree of a chosen generating list of loops, would give no such bound by this proof.

## 7. A topological source of trivial holonomy

Let $X$ be the [pair complex](PAIR-COMPLEX.md#1-the-four-vertex-test) with actual pairs as vertices, before taking any quotient. A simplicial map is called nondegenerate here when every tetrahedron has four different image vertices. Suppose $L$ is a finite triangulation of a connected closed oriented three-manifold with finite fundamental group. Give a nondegenerate map $L\to X$. The image of its fundamental cycle gives a closed lift in the pair complex construction. Then (1) holds for this lift. In particular this applies to a nondegenerately labelled triangulated three-sphere.

In fact every tetrahedron has a unique plane with its four marked fibres. Across a common face either the two pencil descriptions coincide or the transition is the quadratic change of that triple. Give the first situation the identity transition. In the dual cellulation go around a primal edge labelled by residual pairs $U,V$. Every plane along this loop has two distinguished ruling pencils, projection from the mark at $U$ and from the mark at $V$. Their abstract bases are the two complete degree-two systems of sums $s(U),s(V)$ on the fixed curve. A line through the first mark is labelled by its remaining intersection divisor with $E$, a point of the first system. This identification is a projectivity, and similarly for the second.

Together the two projections give a birational map to the product of those two projective lines. Two general lines through distinct points intersect in one point. Every transition preserves both projections with these identifications, by the common ruling identities of §2. Hence every such loop gives the identity birational map. The two-cells in the dual cellulation are exactly these loops, and its three-cells introduce no further fundamental group relations. Thus holonomy is an image of $\pi_1(L)$ and is finite.

For clarity, take the boundary of each oriented tetrahedron on its own plane. On a shared face the contributions are either opposite there or the two ends of a switch. Their sum gives a formal switch chain after development to a finite covering as in §3. It is closed at every plane by double deletion on each tetrahedron. This also handles the identity transitions without forming zero-length switches. Theorems 1 and 2 give the assertion.

This gives a geometric source of closed lifts with arbitrary overlaps. A map that folds an edge to a vertex need not retain the two distinct rulings used in this argument. Ordinary simplicial approximation by itself does not give the required nondegeneracy.

## 8. The concurrent cases

The [calculation](plane_switches.py) uses the complete lattice of line classes generated from a plane by (2) with $n=4,5,6,7$ simple blowups in general position. The number of models is $5,16,72,576$, respectively. Start a model with $H$ and $e_i$. For every triple replace $H$ and the three corresponding exceptional curves as in §2. Retain the sorted exceptional set, checking that a previously seen $H$ gives precisely its old set. The edge labels are the shared rulings. Orient by the increasing order of the planes and order the three rulings lexicographically. Each four-mark choice gives a pentad with the fifth label of §2, counted once at the smallest of its five planes.

Suppress a plane if it contracts one of the specified exceptional curves through the distinguished point. For $r\le\lfloor n/2\rfloor$ use the first $r$ classes
$$
      H-e_1-e_2,\qquad H-e_3-e_4,\qquad H-e_5-e_6 .
$$
For $n=7,r=4$ add $3H-e_1-\cdots-e_6-2e_7$. This is a lattice calculation with the indicated incidence conditions. The enumeration does not assume these lists describe all possible special loci of the point or construct a plane cubic with each prescribed incidence. The strict geometry in §§2–5 is valid whenever the listed data describe the relevant curves.

For a geometric example with $n=6,r=3$, project a smooth plane cubic from a general point and choose two simple marks from each of three general fibres. Three on a line are excluded by choosing the last fibre after the first two. To see the conic exclusion, take the nine intersections with the three concurrent lines. The six selected points are on a conic exactly if the three omitted points are collinear, by subtraction from the divisor of the three lines and the complete quadratic system. This is again avoided by the last choice. Through the projection centre there is no further line of a pair of marks. A conic through five of the six marks already meets a line of a whole pair at its two marks, so cannot pass through the centre. This accounts for all the contracted classes in this case, since the 27 exceptional classes are the six exceptional curves, the fifteen lines and the six conics.

Here $J$ is the signed two-mark boundary and $T$ is the matrix of whole surviving pentads. Rows refer to marks at a particular plane, before possible further identifications in the elliptic problem.

| $n$ | $r$ | Planes | Switches | Rows | Pentads | $\dim\ker J$ | Rank of $T$ | Gap |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 5 | 10 | 30 | 1 | 1 | 1 | 0 |
| 4 | 1 | 3 | 3 | 15 | 0 | 0 | 0 | 0 |
| 4 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| 5 | 0 | 16 | 80 | 160 | 16 | 15 | 15 | 0 |
| 5 | 1 | 11 | 40 | 100 | 5 | 5 | 5 | 0 |
| 5 | 2 | 6 | 12 | 48 | 0 | 0 | 0 | 0 |
| 6 | 0 | 72 | 720 | 1080 | 216 | 190 | 190 | 0 |
| 6 | 1 | 56 | 480 | 800 | 120 | 110 | 110 | 0 |
| 6 | 2 | 40 | 272 | 536 | 48 | 47 | 47 | 0 |
| 6 | 3 | 24 | 96 | 288 | 0 | 1 | 0 | 1 |
| 7 | 0 | 576 | 10080 | 12096 | 4032 | 3331 | 3331 | 0 |
| 7 | 1 | 504 | 8280 | 10368 | 3096 | 2611 | 2611 | 0 |
| 7 | 2 | 432 | 6560 | 8672 | 2240 | 1940 | 1940 | 0 |
| 7 | 3 | 360 | 4920 | 7008 | 1464 | 1318 | 1318 | 0 |
| 7 | 4 | 288 | 3360 | 5376 | 768 | 745 | 744 | 1 |

All signed compositions $JT$ are checked over the integers. Binary minor lower bounds therefore give exact rational ranks whenever they add to the number of switches. This suffices for the first four seven-point rows. For $n\le6$ the nonempty cases have separate exact gap certificates. There are also individual checks of (5) for every affected column at those sizes. Change a signed matrix entry in each certificate test and require rejection.

**The 96-switch cycle.** In the row $(6,3)$ the unique direction is represented with 48 coefficients of each sign and has zero unmarked image. Include by zero on the other switches in the row $(6,0)$. Both the descent of §4 and an independent rational solve fill it by 40 pentads. Of the 216 possible columns, restriction gives 120 zero columns and 96 columns with three entries each. In both fillings exactly 32 columns remain visible. This number is smallest possible, since 96 entries have to be hit with at most three per column. There is no claim of minimality for the number of invisible columns.

**The larger gap.** The last row has 768 pentads. Unit pivots and an exact rank certificate give rank 744. The 24 independent dependencies are substituted in the original columns. Choose 744 coordinate positions on which the image is independent modulo two, hence over the rationals. A closed vector can be reduced uniquely to zero at these positions by the pentad image. On the remaining 2,616 switch coordinates the system admits 2,520 successive integral unit eliminations. Record each removed variable as a linear combination of retained variables. The final matrix is literally the $288\times96$ matrix in the row $(6,3)$. Reverse substitution gives the very same signed vector, included by keeping the seventh blowup exceptional. The script checks the inclusion of planes, edges and ordered rulings, and verifies all 5,376 original equations. The remaining direction has zero unmarked output by the same pairing of the six marks. Thus collision in these two calculations loses exactness on the chosen set of whole marked columns, but both losses disappear on passage to the test with $N$.

## 9. Reproduction and formal scope

Use the pinned source adapter and release binary of [RE2](INTEGRATED.md) at commit f90f802c. From the project root, choose an unused output directory for the first command.

~~~sh
python -X utf8 -IB roadmap/plane_switches.py --engine ../RE2-76 --native ../re2-76-target/release/encabulator-mcp-native.exe --out ../plane-cases
python -X utf8 -IB roadmap/plane_switches.py --engine ../RE2-76 --out ../plane-cases --replay
(cd lean && lake build BeilinsonSoule.PlaneProjection)
~~~

[PlaneHeight](../lean/BeilinsonSoule/PlaneHeight.lean) proves the signed ten-term identity for gradients, the recursive construction of a primitive, and the evaluation on a finite closed chain for an abstract system of planes with the indicated descending extensions. [PlaneProjection](../lean/BeilinsonSoule/PlaneProjection.lean) proves the unmarked cancellation from repeated fibres, the pentad evaluation formula, the zero result when all five lists are unavailable, and the inequality for replacing a mark. The birational geometry, topological statements, construction of the input system and passage from the finite arithmetic to geometric examples are on paper.

For the use of earlier neighbours in a well-order compare [Harmonic heights, §1.2](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Harmonic-heights-and-the-Artin-K-pi-1-conjecture-September-23-2026/paper.pdf). The incidence potential and its verification were informed by the [gln calculation for incidence differences](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Combinatorics/IncidenceCohomology/CoboundaryKernel.lean) and [the separate witness calculations in zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4). None of their main theorems is required.
