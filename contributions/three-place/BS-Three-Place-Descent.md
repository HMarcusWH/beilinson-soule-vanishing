# Three places and the graph of projective pairs

**Research note and replay review · 30 December 2026**

## Finding

The swap hypothesis in Theorem 6.1 of *Projective cycles and products of trees* can be weakened. Over three places, the pair contributions form a finite **circulation on a multigraph**. It is enough for the contributing edges to form a forest. One does not need every rank-two pair to admit an exchange.

There is a second, independent condition on any surviving circulation. It gives a top-dimensional cubical chain that must vanish coefficient by coefficient. For the full group preserving the chosen outside vertices the two conditions together describe the remaining group modulo vertex contributions exactly.

The arguments below are paper deductions from the chain setup in the supplied manuscript. They do not prove that the degree-four apartment map is always onto. The accompanying code tests the cubical calculation and the graph algebra. The geometric comparison has not been formalized in Lean.

## 1. What the uploaded material establishes

The standalone PDF is byte-identical to main.pdf in the uploaded ZIP. The following checks were rerun.

| Item | Result |
|---|---|
| Archive | 69 file digests passed |
| Donor references | 24 pinned ranges in 13 files matched the three Git trees |
| RE2 | All 26 linear certificates replayed at 9f10857a158088fe0bf6ec92f1fdf58dbdb9749c, with an altered input rejected in each test |
| Ordered examples | Both 30-pentad examples passed, including the 48-term construction. The alternative six-term answers were checked separately |
| Boundary companion | 15 file digests, 1,440 ordered input terms, 5,494,440 raw pentads, 27,472,200 ordered deletions, zero final endpoint remainder |
| Crossing repair | 12,318 blocks, 49,272 ordered terms, 495 fibers. The sign and endpoint perturbations were rejected. The supplied rational-function samples passed |
| Lean | The same 90 names occur in the sources, audit target, printed statements and axiom log. This is a static comparison. The included Nanoda and paranoid-checker results are the authors’ logs |

The supplied Lemma 2.2 and Research/LoopRelators.lean, theorem correction, take the boundary and kernel equalities as inputs. With the earlier notation these are $dQ=dT$ and $DQ=0$. They give the implication to a filling. The new manuscript makes no assertion that a fixed Fox matrix always has such a $Q$. The old four-term counterexample and the 57-word repair are compatible with the manuscript. The 30-pentad examples and the 192-pentad test are distinct.

Theorem 1.1 identifies the whole relative problem over a curve in even degree four with
$$
 \operatorname{coker}\left(
 \bigwedge^4((F^\times/k^\times)\otimes\mathbb Q)
 \longrightarrow H_4(\mathcal X/\mathrm{PGL}_2(F);\mathbb Q)\right).
$$
A proof concerning three active places does not supply surjectivity on this unrestricted product. We use the configuration groups directly throughout. Any identification with Quillen K-theory is separate.

## 2. The graph and the theorem

Use the dimension convention of the uploaded paper. For a smooth connected projective curve over an algebraically closed field $k$, put $F=k(X)$, $P=\mathbf P^1(F)$, $G=\mathrm{PGL}_2(F)$ and
$$
 C_q=\bigwedge^{q+1}\mathbb Q[P],\qquad
 \mathcal H_n(F,H)=H_n((C_*)_H).
$$
Write $\mathcal H_n(F/k)$ for the quotient of $\mathcal H_n(F,G)$ by the image of the constant configurations. Use finite ordinary chains. Fix three ordered places $S$ and original lattice vertices off $S$, standard almost everywhere. Let $J$ be the full subgroup preserving those outside vertices and let $H\le J$. Denote the product of the three active trees by $B$. Subdivide at edge midpoints as in the paper.

The graph $\Gamma_H$ has vertices the $H$-orbits of rational points in $P$. For every $H$-orbit of unordered pairs $\{x,y\}$ include one edge between the endpoint orbits precisely when

1. the pointwise stabilizer $H_{xy}$ has translation lattice $\Lambda_{xy}$ of rank two on the product of the three lines between $x$ and $y$, and
2. no element of $H$ exchanges these endpoints.

Keep loops and parallel edges. An endpoint orbit equality alone is insufficient to imply an exchange. Choose an orientation on each edge. All translation lattices lie in the same rational plane
$$
 W=\{(a_1,a_2,a_3)\in\mathbb Q^3:a_1+a_2+a_3=0\}.
$$
This follows by applying the product formula to the eigenvalue ratio, a unit off $S$. We identify $\bigwedge^2 W$ with $\mathbb Q$ by projecting to coordinates 1 and 2. This convention measures area in the **common height coordinates**. A fundamental torus can represent a multiple of the common unit.

Let $V_4(H)$ be the sum of the images of $\mathcal H_4(F,H_v)$ over vertex stabilizers of $B$.

**Theorem A.** There is a natural injection
$$
 \mathcal H_4(F,H)/V_4(H)\ \hookrightarrow\
 Z_1(\Gamma_H;\mathbb Q).
 \tag{1}
$$
In particular any cycle whose obstruction has forest support maps to zero in $\mathcal H_4(F/k)$. The same follows when its obstruction becomes zero after enlarging $H$ inside $J$. The theorem applies in arbitrary characteristic with rational coefficients.

**Why this matters.** The exchange hypothesis in the paper makes the graph edgeless. A forest can have infinitely many non-exchanged rank-two pairs. A finite chain uses only finitely many of them. A single unswapped edge between distinct vertices can never support the obstruction. A self-loop or a pair of parallel edges can.

## 3. Proof of the graph calculation

Use $D_{p,q}=(C_p(B;\mathbb Q)\otimes C_q)_H$, with tree boundary $h$, configuration boundary $d$ and total boundary $h+(-1)^p d$. Set $M=\operatorname{Tot}D$, and let $U$ be the kernel of the horizontal augmentation $f:M\to(C_*)_H$.

**Point stabilizers.** If $K\le H$ fixes $x$, let $L_x$ denote its translation image on the three heights towards $x$. Then
$$
 H_j(B/K;\mathbb Q)\simeq\bigwedge^j(L_x\otimes\mathbb Q).
 \tag{2}
$$
Here no common opposite point for $K$ is required. The height map goes to $\mathbb R^3/L_x$. Each translation vector is given, up to consistent sign, by the valuations of the ratio on the invariant line and its quotient. Outside $S$ a matrix can be rescaled to an integral automorphism, so both eigenvalues are units. In particular $L_x$ has rank at most two.

To prove (2), choose three reference lines towards the specified ends. Shift each coordinate of a tree cell an integer $N$ steps towards its end. These shifts commute with $K$. Joining vertices to their images by tree paths, then using one coordinate at a time, gives a chain homotopy to the identity. For finitely many chosen cells a large shift places them on the reference lines. Conversely, to lift a finite chain calculation on the height quotient, choose representatives for its cells and faces on the reference lines. Each required identification by a translation has a lift in $K$ by definition of $L_x$. A lifted line and the reference line have the same forward end, so above some height the lift acts exactly by the required translation on the reference ray. A single sufficiently large simultaneous shift therefore respects all the finitely many identifications. It lifts any height cycle and any height bounding equation, including the specified boundary representatives. Translations on the height quotient act trivially on homology. These two finite-chain arguments prove surjectivity and injectivity. This avoids postulating a section of the height homomorphism.

**The two horizontal rows.** Horizontal degree zero of $U$ is exact by right exactness of coinvariants. Higher horizontal homology agrees with that of $D$. For $q\ge2$ it vanishes by the free ordered-triple argument and rational alternation. For $q=0$, use (2) orbit by orbit. For $q=1$, project to the line between the two endpoints in each factor. This is an equivariant deformation retraction for the pair stabilizer. On degree two an exchange acts by $+1$ on area and by $-1$ on the coefficient, so that orbit contributes zero. Lower ranks also give zero. Each remaining orbit contributes exactly one line $\bigwedge^2 W$.

Only horizontal degree two in the pair row could contribute to $H_3(U)$, since the degree-three point row is zero. Its vertical differential is precisely
$$
 e_{xy}\longmapsto [\bar y]-[\bar x].
 \tag{3}
$$
Indeed, the two height systems on the pair apartment differ by simultaneous sign reversal and translation. Both induce the same map in exterior degree two. The minus sign is the deletion sign. In using ordered pairs one can equivalently take their signed half-difference. There is no extra factor two with that normalization. If using a generator of each integral lattice separately one must include the corresponding area indices instead.

After the vertical differential, higher differentials have no possible source or target in these two rows. Equivalently a horizontal pair cycle $w$ with $dw$ horizontally null can be completed by a point chain $t$ with $ht=-dw$. There is no remaining configuration boundary below the point row. We obtain
$$
 H_3(U)=\ker(\partial_{\Gamma_H})=Z_1(\Gamma_H;\mathbb Q).
 \tag{4}
$$
The exact sequence of $f$ identifies the kernel of the connecting map from $\mathcal H_4(F,H)$ with the image of $H_4(M)$. In the vertical calculation all positive-dimensional tree cells have stabilizers with a finite point orbit by Lemma 4.1 of the manuscript. Their positive configuration homology vanishes by the finite-orbit cone. Since $B$ has dimension three, only the vertex contributions can reach degree four. These are precisely $V_4(H)$. At a nonexceptional vertex they vanish. At an exceptional vertex the specialization prism of Lemma 4.2 for subgroups of the constants shows that their **image in the full group** comes from constants. This proves (1) and the relative conclusion.

Finally, a nonzero finitely supported circulation in a forest would have a leaf in its nonzero support. Equation (3) at that vertex forces its sole incident coefficient to vanish. This is exactly the algebra of the supplied Research/LoopTree.lean theorem forest_zero. The new geometric work is the identification (3)–(4).


## 4. A chain calculation and a finite stopping rule

For a given pentad cycle choose a vertex lift $x_0\in D_{0,4}$. Solve
$$
 dx_0=h x_1,\qquad dx_1=h x_2.
$$
The first step uses the horizontal augmentation, the second the triple row. The total chain $x_0-x_1-x_2$ has boundary $-dx_2$. Thus the obstruction in (1), up to a common sign, is the vector of pair areas of $dx_2$, a horizontal two-cycle. No degree-four filling was used. Equivalences of different choices follow from the connecting homomorphism.

For an unexchanged pair, transport to an orbit representative and retract to its product of lines. On the quotient of the cubical grid by its lattice, give a face in directions 1 and 2 its oriented area, and the other faces zero. Sum with coefficients. In a half-edge grid the physical area is the signed count divided by four. Use a single convention at all endpoints. This computes the corresponding coordinate in (4).

**Explicit inversion when the area vanishes.** Use mesh units so that vertices have integer coordinates and all translations have coordinate sum zero. Write $z_{ij}(a)$ for the oriented coefficient of a face at its lower corner $a$, with axes $i<j$. Let $z$ be a finite two-cycle. The projection dropping the third coordinate gives a finite top cycle on
$$
 \mathbb R^2/\operatorname{pr}_{12}\Lambda.
$$
The projected coefficient at $(a_1,a_2)$ is the sum along the whole third-coordinate fiber. Adjacent projected squares have equal coefficients by the cycle equation. If the quotient is noncompact this constant must be zero by finite support. Otherwise it is zero precisely when the total area is zero. Projection is injective on the sum-zero lattice, so each fiber is an integer line with no period.

In the zero case take the cube coefficient
$$
 c(a)=-\sum_{j\ge0}z_{12}(a-j e_3).
$$
It is supported between the first and last nonzero face on each occupied fiber, because the whole fiber sum vanishes. The 12-face coefficient of $hc$ is $c(a-e_3)-c(a)=z_{12}(a)$. A two-cycle with only 13- and 23-faces has coefficients constant along the third direction by inspecting its 1- and 2-edges. Finite support forces both to vanish. Hence $hc=z$. This is a finite construction with no search over a larger support. To return to the original trees include the prism between the identity and the line retraction. For a swapped pair one can first take the signed projection under exchange, perform the calculation and apply the signed projection to the primitive.

If every coefficient of the graph flow vanishes, this gives $dx_2=h x_3$. Then $hdx_3=0$. There is no horizontal fourth column, and the point-row degree-three homology vanishes, so $dx_3=0$. The finite-orbit cones at positive cells and the return steps in Theorem 6.1 finish the descent to a vertex class. This is the place to use Research/LoopDouble.lean, theorem three_trees. The input equality previously obtained by assuming the rank-two row vanished can instead be proved for the particular cycle.

The code flux.py implements the grid calculation for an already identified pair lattice. It does not decide equality of arbitrary group orbits or enumerate all holonomy subgroups.

## 5. What can survive a graph cycle?

There is an additional finite-support condition. Let $Y_H=B/H$ and use the vertical augmentation $v:M\to C_*(Y_H)$. For a graph circulation $a$, choose a horizontal pair two-cycle $w\in D_{2,1}$ representing its classes. For each active edge one may take a torus cycle in the line product, scaled by the reciprocal of its area index. By (3), $dw$ is horizontally null. Choose $t\in D_{3,0}$ with
$$
 ht=-dw .
$$
It is unique since the point row has no nonzero horizontal three-cycles. Define
$$
 \Theta_H(a)=v(t)\in Z_3(Y_H;\mathbb Q).
$$
Indeed $w+t$ is a cycle in $U$. Replacing $w$ by $w+hr$ changes $t$ by $-dr$, killed by $v$. The quotient has no four-cells. Thus $\Theta_H(a)=0$ is an equality on actual oriented cube orbits, with no unspecified bounding chain.

**Theorem B.** The image of (1) lies in $\ker\Theta_H$. For the full group $J$ preserving the prescribed outside vertices there is an isomorphism
$$
 \boxed{\mathcal H_4(F,J)/V_4(J)\simeq
 \ker\big(Z_1(\Gamma_J;\mathbb Q)\xrightarrow{\Theta_J} Z_3(Y_J;\mathbb Q)\big).}
 \tag{5}
$$

**Proof.** By the exact sequence of $f$, the image in (4) is the kernel of $H_3(U)\to H_3(M)$. Composition with $v$ gives precisely $\Theta_H$. This proves necessity.

For $J$, there is at most one exceptional vertex orbit in the active product. A projectivity taking one such vertex to another necessarily preserves their common outside coordinates. If such a vertex occurs, its entire global stabilizer belongs to $J$ and is conjugate to the constant group. As in Lemmas 4.1–4.2, the positive homology of $\ker v$ is supported entirely at that vertex. Its map through $H_3(M)$ to $\mathcal H_3(F,G)$ is injective by specialization on finite constant chains. If there is no exceptional orbit the positive homology of $\ker v$ is zero. In either case, a class of $H_3(M)$ coming from $U$ is killed by $f$. If it is also killed by $v$, it lifts to $H_3(\ker v)$ and the just-proved injectivity forces it to be zero. This proves sufficiency and (5). $\square$

A nonzero graph cycle alone is therefore inconclusive. For a proposed finite set of edge orbits, choose a cycle basis, compute each corresponding three-chain and retain all cube orbits. Full column rank of the resulting matrix rules out any contribution on that support. This check is on the three-place group. Further identifications in the full group can still kill its kernel.

## 6. Removing the swap assumption for two geometric classes

Put $U_0=X\setminus S$. Choose a rank-two vector bundle $E$ on $U_0$ with the prescribed outside lattices. It can be obtained by the finite lattice modification construction of Lemma 4.1. A generic point $x\in P$ determines a saturated line subbundle $L_x\subset E$. For distinct $x,y$ let $D_{xy}$ be the effective divisor of the determinant
$$
 L_x\otimes L_y\longrightarrow\det E .
$$
Its multiplicity is the order to which the two lines meet at the outside place. The divisor is unchanged by a projective transport preserving the outside vertices. The condition $D_{xy}=0$ means those vertices all lie on the corresponding pair apartments.

### 6.1 A local test for which edges can occur

For the group $J$, the eigenvalue ratios in its pointwise pair stabilizer are exactly
$$
 \{a\in\mathcal O(U_0)^\times:\ a\equiv 1\bmod D_{xy}\}.
 \tag{6}
$$
In a local lattice basis, if the multiplicity is $m>0$ the two lines can be written as $(1,0)$ and $(1,\pi^m)$ after absorbing a unit. The matrix acting by $a,1$ on them has diagonal $a,1$ and upper-right entry $(1-a)/\pi^m$. Projective preservation requires a unit ratio and then exactly the displayed congruence. At multiplicity zero the two lines form a basis, so a unit ratio is sufficient. This proves (6).

In particular, if the full unit lattice has rank two, retaining rank two for a nonempty divisor is equivalent to the two unit generators modulo constants having torsion restrictions in $\mathcal O_D^\times/k^\times$. Each can then be raised to a power and rescaled to restrict to 1. Conversely any full-rank sublattice contains multiples of both generators. A single reduced point always passes this rank test. Thus it is useful to control the corresponding edges even when the translation rank does not drop.

### 6.2 Matchings and one extra place of collision

**Theorem C.** Suppose the measured obstruction of a three-place cycle uses only pairs transverse outside $S$, or more generally only pairs with
$$
 D_{xy}\in\{0,p\}
$$
for a single reduced point $p\in U_0$ whose class is non-torsion in $\operatorname{Pic}(U_0)$. Then the image of the cycle in $\mathcal H_4(F/k)$ vanishes. For the transverse case alone no non-torsion condition is required. The same holds for support confined just to the one color $D_{xy}=p$, without a non-torsion condition.

**Proof.** Enlarge the group to $J$. This can merge edges or erase their signed classes. It cannot change the determinant divisor of a transported pair. The connecting homomorphism is natural for this enlargement.

Fix $x$ and split $E=L_x\oplus N$ on the affine curve $U_0$. The quotient line is projective, so such a splitting exists. Another line $y$ is the graph of a rational map $\varphi_y:N\dashrightarrow L_x$. The polar divisor is $D_{xy}$ by the local determinant computation. When the divisor is zero, any two such graphs differ by a regular shear fixing $x$. When the divisor is a simple point $p$, the two leading polar parts are nonzero elements of a one-dimensional $k$-space. Rescale one by a constant and subtract. The difference is regular, so a diagonal scaling and a shear again carry one graph to the other while fixing $x$. These automorphisms lie in $J$.

Thus at any endpoint orbit there is at most one edge of each of the indicated colors. If its ends represent the same vertex, first transport $x$ to $y$ and then use the stabilizer of $y$ to carry the transported other endpoint back to $x$. The composite exchanges them, so that loop is absent. Each color separately is a matching.

For the union, define the vertex label
$$
 \ell_x=[L_x]-\tfrac12[\det E]\ \in \operatorname{Pic}(U_0)\otimes\mathbb Q.
$$
A projective transport changes the chosen lattice bundle by a line twist, which cancels in this expression. The edge rule is $\ell_y=-\ell_x-[D_{xy}]$. A reduced cycle in the two matchings must alternate colors. Every two successive steps then translate by $[p]$ or by $-[p]$, with the same sign around the cycle. No positive multiple can vanish under the stated hypothesis. This excludes cycles, including parallel-edge cycles. Apply Theorem A. $\square$

This proof is local to the support of the obstruction. The whole orbit graph need not be finite or acyclic. With multiple simple collision points the necessary label equation along an even cycle is an alternating divisor relation in $\operatorname{Pic}(U_0)\otimes\mathbb Q$. Repeated colors can cancel, so independence of the point classes alone is not a general forest proof.


## 7. A strict example of the weaker graph hypothesis

The following example distinguishes the hypotheses even when there is no common finite orbit. It can also be handled by free-product descent.

Take $k=\overline{\mathbb Q(c)}$ with $c$ transcendental, $F=k(t)$ and $S=\{0,1,\infty\}$ on the rational curve. Let $A$ consist of dilations by $a=t^i(t-1)^j$, and adjoin the projective involution
$$
 b=\begin{pmatrix}c&1\\1-c^2&-c\end{pmatrix}.
$$
Every generator preserves the standard vertices off $S$. No finite orbit is common to the group. A finite orbit under multiplication by $t$ is contained in $\{0,\infty\}$ and $b$ carries both points outside it.

Here $H=A*\langle b\rangle$. To check the free product directly, conjugate by $\mathrm{diag}(c,1)$. The leading matrix of the new involution as a Laurent polynomial in $c$ is
$$
 c\begin{pmatrix}1&1\\-1&-1\end{pmatrix}=cR.
$$
Since $R\,\mathrm{diag}(a,1)R=(a-1)R$, the highest coefficient of the trace of a cyclically reduced mixed product with $r$ involution letters is $\prod_{i=1}^r(a_i-1)$ in degree $r$. It is nonzero and the determinant is independent of $c$. The trace squared cannot equal four times the determinant, so the matrix is not scalar. This handles every mixed word by cyclic reduction.

In the free-product tree the edge stabilizers are trivial. A rank-two pointwise pair stabilizer is abelian. It cannot contain an element translating on the tree, since the centralizer of such an element acts by translations on its axis and the kernel fixes an edge. A nonidentity infinite-order element must therefore fix a unique vertex, also fixed by the commuting subgroup. It is an $A$-type vertex. Thus every rank-two pair is conjugate to $\{0,\infty\}$. An element exchanging that pair would normalize $A$, which fixes a unique vertex, so it would itself lie in $A$, impossible.

The endpoints lie in distinct orbits. Otherwise a conjugate $gAg^{-1}$ and $A$ would have a common fixed endpoint and lie in a solvable affine group. If the two $A$-vertices are different, choose a reduced representative of $AgA$ starting and ending in $b$. Alternating arbitrary nontrivial powers of a nonidentity dilation and its conjugate by that representative yields reduced nontrivial words, giving a nonabelian free subgroup. This contradicts solvability. The equal-vertex case would give $g\in A$. Hence the effective graph has one non-loop edge, even though its stabilizer has rank two and there is no swap. Theorem A applies.

## 8. Scope beyond this degree and the Fox problem

The graph argument extends to **even configuration degree $n\ge4$ with $s=n-1$ active places**. Replace $W$ by the sum-zero hyperplane in $\mathbb Q^s$, area by its top exterior coordinate and rank two by rank $s-1$. The point row in horizontal degree $s$ vanishes by (2). The pair row in degree $s-1=n-2$ has even exterior degree, so reflection again acts by $+1$. The vertex argument is unchanged because $n>s$. This gives the analogue of (1). For $s<n-1$ both relevant horizontal terms vanish by the rank bound. These are configuration statements. No assertion identifying higher degrees with Adams weights is used.

For a zero vertex contribution in the original group, (1) can give an actual relation extension. If $[z]=0$ in $\mathcal H_4(F,H)$, write $z=dL+\Delta B'$ using finitely many transports. With $dz=\Delta r$, the four-tuple vector $r-dB'$ has zero displacement. Ordered circuit extraction on it yields a finite matrix $D'$ and $D'U'=r-dB'$. Then $D'dU'=dr$ with closed triangle coefficients. This supplies $Q$ after appending words and padding the old $T$ by zeros. In this application the bounding chain is obtained from the independent tree descent, so it need not be assumed initially. If the result is only modulo constants, those constants must be handled independently. Enlarging from $H$ to $J$ may also require extra generators. There is no conclusion of solvability on a prescribed original matrix.

**The outstanding test.** On three places, compute the areas of the surviving nontransverse pairs, reduce by endpoint incidence, and test the remaining cycles with (5). For four or more places in degree four there can already be genuine four-dimensional quotient chains. The argument in (1) that discards them uses the strict dimension inequality. Extending it without another hypothesis would silently assume away the apartment cokernel in Theorem 1.1.

## 9. Reproduction and limits

The archive BS-Three-Place-Replay.zip contains this note, the source-packet audit driver, the exact cubical solver and the test transcripts. The uploaded originals are unchanged.

- The grid solver recovered 128 independently generated finite three-chains across eight lattices, and detected and then canceled 64 nonzero area classes. It rejected eight open faces.
- The graph check compared leaf stripping against the component formula on 3,002 labelled multigraphs with one through five edges on four vertices, including loops and parallel edges.
- A separate formal plane-and-slab diagram tests why a balanced graph flow may still yield a nonzero top chain after projecting the point primitives. These 45 tests illustrate the linear algebra. They are not claimed as geometric counterexamples over a function field.
- The paper packet was checked against the Git revisions pinned in its references.csv. RE2 was run in Python replay mode with native production disabled. The nested boundary verification used the compressed exact identities and the supplied rational-function samples. It did not individually expand every symbol into a rational function.
- No fresh Lean build, Nanoda export, or paranoid-kernel run is included. The new theorems use the manuscript's geometry and the arguments here. The finite tests alone cannot establish them.

