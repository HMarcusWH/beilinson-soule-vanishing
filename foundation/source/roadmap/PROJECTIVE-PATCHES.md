# All projective patches retain a group homology summand

29 December 2026 · Research proof for review · [Rational cover](RATIONAL-COVER.md) · [Five-regular representatives](FIVE-REGULAR.md)

Fix $k=\overline{\mathbb Q}\subset F$, let $G=\mathrm{PGL}_2(F)$ as a discrete group, and set $\Omega=F(t_i\mid i\in I)$ for a countably infinite set $I$ of independent variables. All coefficients are rational. Let $V(L)=(L^\times/k^\times)\otimes\mathbb Q$ and $S(L)\subset\bigwedge^2 V(L)$ be the span of $\delta f=[f]\wedge[1-f]$.

For a finite set $A\subset I$ of size at least four and labels $a_i\in G$, form the field
$$
             L(A,a)=k\bigl(R(a_i t_i,a_j t_j,a_l t_l,a_m t_m)
                     \mid i,j,l,m\text{ distinct in } A\bigr),
$$
where $R$ normalizes the first three arguments to $\infty,0,1$ and takes the image of the fourth. It is the field of projective configurations of the indicated independent points. The labels can be arbitrary fractional linear transformations over $F$, and simultaneous left multiplication changes nothing. The field is pure of degree $|A|-3$ over $k$.

Let $\mathcal P$ be the family of all these patches and $\mathcal P_b$ its part with $|A|\le b$. As in the cover calculation the group in Čech degree $p$ is the direct sum of $S(L_J)$ over unordered $(p+1)$-element families $J$ with orientation, where $L_J=\bigcap_{L\in J}L$. The boundary uses the inclusions on deleting a patch.

**Theorem.** For $p\ge1$ there is a split injection
$$
               H_{p+3}(G,\mathbb Q)\ \longrightarrow\
                              H_p(\mathcal P,S).                       \tag{1}
$$
It is given by the configuration classes. Already $\mathcal P_b$ gives the same split summand in degree $p$ if $b\ge p+5$. In degree one the composite of (1) with the map to the full cover is projective evaluation
$$
       H_4(G,\mathbb Q)\ \longrightarrow\ D(F)
                  \longrightarrow D(\Omega)
                  \simeq K_4^{(2)}(\Omega)_{\mathbb Q}.                 \tag{2}
$$
Here $D$ is the homology of alternating projective lists at length five. The first arrow is onto. Its kernel is the image of the diagonal torus. The middle arrow is an isomorphism by the field comparison and invariance under adjoining variables. The full cover of transcendence degree at most three already suffices for (2).

The summand in (1) can be nonzero even for a purely transcendental $F$ where the target in (2) vanishes. Thus admitting every such projective patch with an arbitrary number of marked variables still fails to supply every filling. A concrete instance is given in Section 6.

## 1. Intersections

For $J$ a nonempty finite family put $W=\bigcap_{A\in J} A$, suppressing labels on supports. Partition $W$ by declaring $i,l$ equivalent if $a_i^{-1}a_l$ is the same in every patch in $J$. In terms of representatives, fix one tuple $a$ and write $h_i^{(b)}=b_i a_i^{-1}$ for every other tuple $b$. The blocks are the simultaneous equality classes of all these $h_i^{(b)}$. Let $z_i=a_i t_i$. Then
$$
                L_J=k\bigl(R(z_i,z_j,z_l,z_m)
                    \mid i,j,l,m\text{ in one block}\bigr).           \tag{3}
$$
Blocks of at most three entries contribute no generators. In particular every intersection is pure.

To prove this, independence over $F$ first restricts a common rational function to the common variables. Its expression in the $z_i$ has coefficients in $k$, since a rational function over $k$ independent of some of its variables remains defined over $k$ on forgetting them. This follows also by specializing the unused variables to constants. Over an algebraic closure of $F$ it is invariant under the diagonal projective group and every diagonal conjugated in the individual factors by $(h_i^{(b)})^{-1}$.

The Lie algebra these diagonals generate in $\mathfrak{sl}_2^{W}$ is a direct sum of diagonal algebras on the blocks. Here is a verification. A Lie subalgebra projecting onto each of several copies of a simple nonabelian Lie algebra is a product of diagonals, possibly twisted by automorphisms. Induct by projecting away the last copy. The kernel in that copy is an ideal, so is either the whole copy or zero. In the zero case the last projection is a surjection from a product of the preceding simple factors. Their images are commuting ideals and exactly one is nonzero. Its map is an isomorphism. The ordinary diagonal removes all twists. The adjoint action of $\mathrm{PGL}_2$ is faithful, so two projections agree on every generating diagonal exactly for indices in the same block.

In characteristic zero the stabilizer therefore contains the connected product of projective groups on these blocks. Alternatively each infinitesimal unipotent action integrates by the rational one-parameter subgroup, since a rational function with zero derivative is constant. Normalizing three coordinates per block gives precisely (3), also over $k$. Conversely all the indicated cross ratios are common. This proves (3) and also shows that patch labels are unique up to simultaneous translation, since every variable of a patch of size at least four occurs essentially in some cross ratio.

Under deletion of a patch, each old block is contained in one new block. On this inclusion the old and new representatives differ on the old block by a single projectivity. In particular the canonical expressions of cross ratios are unchanged.

## 2. A natural projection for arbitrary symbols

For a finite set $B$ put $E_q(B)=\bigwedge^q\mathbb Q[B]$, with $d$ the alternating deletion operator, and put $C(B)=\ker(d:E_3(B)\to E_2(B))$. Use the sums $E_q(J), C(J)$ over the blocks of $J$, with ordinary inclusions when a patch is deleted. We use $q\ge1$. There is a natural map
$$
     \eta_J:C(J)\longrightarrow S(L_J),\qquad
          d[i,j,l,m]\longmapsto\delta R(z_i,z_j,z_l,z_m).             \tag{4}
$$
This is well-defined by exactness of the simplex on each block and the signed five-term identity. Anharmonic transforms give the alternating signs since constants disappear in $V$. We construct a retraction which handles even symbols depending on several blocks jointly.

Choose an embedding $k\hookrightarrow\mathbb C$. The simultaneous block invariants in (3) are now rational functions on a product of complex projective lines with complex point variables $u_i$, each identified with a point of the round unit sphere $S^2\subset\mathbb R^3$. This procedure uses only rational functions of the abstract normalized coordinates. It requires no embedding of $F$. For $s=\sum_\nu r_\nu\delta f_\nu$ set
$$
                   \Phi_s(u)=\sum_\nu r_\nu D(f_\nu(u)),
$$
where $D$ is the Bloch–Wigner dilogarithm. This bounded measurable function on the product is invariant under separate simultaneous projectivities on each block, off a set of measure zero. It is well-defined modulo an additive constant.

Here is a direct proof of the latter assertion. On the common open of definition use
$$
            dD(f)=\log|f|\,d\arg(1-f)-\log|1-f|\,d\arg f .
$$
If the sum of the symbols is zero, the corresponding sum in the exterior square before dividing by constants is a sum of wedges with a constant slot. Thus $d\Phi$ is a real linear combination of $d\arg g$ for rational functions $g$. Its integral around a small meridian of each prime divisor is zero by single-valuedness. These integrals divided by $2\pi$ are the same linear combinations of divisor orders. The kernel of the finite divisor matrix over the reals is spanned by rational relations. On clearing denominators each of the latter gives a product with zero divisor on the projective product, hence a constant. This gives $d\Phi=0$. The common nonempty Zariski open is connected, which proves the assertion. This argument also applies if two presentations first become equal in a larger configuration field.

For normalized rotation-invariant area $\mu$ on the sphere and distinct indices put
$$
        T_{ijl}(s)=\int\Phi_s(u)\,\det(u_i,u_j,u_l)\ d\mu^{W}(u).     \tag{5}
$$
An additive constant contributes zero. If any index is unused, integration over that variable gives zero. If the three indices belong to more than one block, a block contains just one of them. Rotating that entire block and averaging gives zero as well.

For $i,j$ in a single block $B$ we claim
$$
                         \sum_{l\in B} T_{ijl}(s)=0.                  \tag{6}
$$
The infinitesimal motion at $u$ in that block given by $v-(v\cdot u)u$ for a fixed $v\in\mathbb R^3$ is conformal, with divergence $-2v\cdot u$. Indeed it is the spherical gradient of the linear function $v\cdot u$ and its covariant derivative on tangent vectors is $-(v\cdot u)$ times the identity. Its flow is a projectivity, as can also be seen from dilation in stereographic coordinates along the $v$-axis and rotation. Write $X_v$ for the sum of these fields over the block. Change variables by the flow in an integral against an arbitrary smooth test $h$. Invariance of $\Phi_s$ gives
$$
       \int\Phi_s\left(X_v h-2h\sum_{l\in B} v\cdot u_l\right)d\mu^W=0.
$$
Only the smooth test and the Jacobian are differentiated. Their derivatives are bounded on a compact domain for time in a compact interval, so measurability and boundedness of $\Phi_s$ suffice. Take $v$ successively in an orthonormal basis, and $h=\det(v,u_i,u_j)$. Summing gives (6) because the sum of the derivative terms is
$$
             -\det(u_i,u_i,u_j)-\det(u_j,u_i,u_j)=0.
$$
Thus the triple coefficients are in $C(J)\otimes\mathbb R$. They are natural under deleting a patch. When blocks merge there are no mixed coefficients by the separate rotation argument, and integrating out unused labels changes nothing. Within each old block the cross ratios defining the rational functions have the same formula in the new variables.

## 3. Normalization is nonzero

For $s=\delta R(z_0,z_1,z_2,z_3)$ the coefficients are supported on these four labels and form a multiple $\gamma\, d[0,1,2,3]$ by (6). The constant $\gamma$ is independent of every other label. In particular
$$
 4\gamma = \int D(R(u_0,u_1,u_2,u_3))
      \det(u_1-u_0,u_2-u_0,u_3-u_0)\ d\mu^4.                         \tag{7}
$$
Indeed expand the determinant. The two factors of the integrand have the same zero locus on distinct tuples, the coplanar quadruples on the sphere, equivalently real cross ratio. Each has fixed nonzero sign on each of the two remaining components. The components are connected by parametrizing with a projectivity and a point of either open half-plane. Interchanging two entries switches the signs of both factors. Hence the product has one strict sign almost everywhere and $\gamma\ne0$. For the sign of $D$ one can use its ideal tetrahedron volume formula, or integrate the differential along a ray $z=re^{i\theta}$ for $0<\theta<\pi$ to obtain
$$
           \frac{d}{dr} D(re^{i\theta})
               =\frac{-\log r\,\sin\theta}{1-2r\cos\theta+r^2}.
$$
It increases up to $1$, then decreases to its zero limit. Conjugation gives the other sign.

Divide by $\gamma$. This gives a natural real retraction of (4). A fixed rational-linear projection $\mathbb R\to\mathbb Q$ taking $1$ to $1$, applied to every coefficient, gives a rational retraction. Equivalently one can work over $\mathbb R$ and use faithful scalar extension for injectivity. In particular the split map holds on the whole Čech complex. No regularity is being imposed on a functional on projective cycles.

## 4. The homology of the retract

Resolve $C$ by
$$
          \cdots\longrightarrow E_6\longrightarrow E_5
                       \longrightarrow E_4\xrightarrow{d} C\to0.      \tag{8}
$$
This is exact at every intersection by the augmented simplex on each block. In each positive length $q\ge4$ the horizontal Čech complex of $E_q$ is the sum, over oriented $q$-subsets with a $G$-label at each index modulo one simultaneous left multiplication, of the chain complex of a simplex. One can fix the increasing orientation using a total ordering of $I$. Indeed such a labeled set belongs to a block of $J$ precisely when every member of $J$ extends its label orbit. The simplex consists of all extensions, and the set itself is an extension. Thus horizontal homology is concentrated in degree zero with those labeled subsets as basis. With the size bound $b$ the same conclusion applies for $q\le b$, and there are no terms for $q>b$.

Before taking label orbits let $A_q$ be the oriented chains on $q$ distinct indices, each with a label in $G$. No two vertices of such a simplex may use the same index. The augmented chain complex with $A_1$ in degree zero is a free resolution of $\mathbb Q$ over $\mathbb Q[G]$. The diagonal action is free even on unoriented simplices, and a fresh index cones any finite cycle. The differential is deletion of a labeled entry. Consequently the two computations of the first-quadrant double complex of (8), with $E_4$ at vertical degree zero, give
$$
                 H_p(\mathcal P,C)=H_{p+3}(G,\mathbb Q),\qquad p\ge1.
$$
Only lengths up to $p+5$ are needed at degree $p$. This proves (1).

## 5. The map to the full cover

In degree one the edge description of (8) takes a cycle of labeled five-sets, chooses a patch extending each, and pairs equal four-faces with opposite coefficients. Clearing rational denominators allows ordinary pairings. Between two chosen patches put the class of the oriented four-face in $C$ on the corresponding edge, with the boundary signs. Repeated patches give zero edge. At each vertex the sum vanishes by $d^2=0$. This is precisely the connecting construction from (8), since the paired four-faces lift the horizontal boundary equation in $E_4$.

Applying (4) and entering the [full array comparison](RATIONAL-COVER.md) therefore sends the class to the five-lists of projective points $a_i t_i$. The original five-sets can use patches of size five and every relation between them needs only size six. Passing to the full cover of three variables can thus be done from $\mathcal P_6$. The map from the full three-variable cover to the unrestricted one is an isomorphism on $H_1(S)$.

The same evaluation with every $t_i$ replaced by one fixed point $a\in\mathbb P^1(F)$ induces the same map to projective homology over $\Omega$. To see this order by index, and use the alternating prism between the two evaluations, keeping both images at the repeated vertex. The side faces cancel. Repeats in the projective target give zero. Forgetting the indices on the ordered source maps its resolution to the ordinary homogeneous group resolution by an augmentation-preserving chain map. This identifies the map with (2).

The calculation in [Section 1 of the graph proof](FIVE-REGULAR.md#1-lifting-a-projective-cycle-to-the-group-complex) gives surjectivity of the first arrow. In total degree four the only other surviving filtration position is possibly $(0,4)$, the image of the point stabilizer. Indeed $E^2_{1,3}=0$ since the pair-to-point map is an isomorphism in odd vertical degree. Stabilizers in columns at least two are finite. The homology of the point stabilizer comes from its diagonal torus by the same scalar action argument. Hence the kernel is exactly the image of the torus. This description does not require the torus map to be injective.

## 6. A nonzero restricted class over a rational field

Take $F=k(s_1,s_2,s_3,s_4)$ with independent variables, and put $a_i=\operatorname{diag}(s_i,1)$ in $G$. The alternating bar sum of $(a_1,a_2,a_3,a_4)$ over the 24 permutations is a cycle because the entries commute. It is nonzero in $H_4(G,\mathbb Q)$, as the following direct detector shows.

For the adjoint representation $\rho$ on $\mathfrak{sl}_2(F)$ let $\theta(g)=d\rho(g)\rho(g)^{-1}$, with differential over $k$. It is a one-cocycle for conjugation through $\rho$. Take its fourth cup power, then matrix product, exterior multiplication of one-forms and the trace. These are equivariant multilinear operations with trivial action on the resulting $\Omega^4_{F/k}$. Thus the result is a four-cocycle. On diagonal elements $\theta(a_i)$ has diagonal entries $d\log s_i,0,-d\log s_i$ in the standard weight basis. Conjugation has no effect on these diagonal matrices. The evaluation is
$$
                   48\,d\log s_1\wedge d\log s_2\wedge
                              d\log s_3\wedge d\log s_4\ne0.
$$
The corresponding array therefore survives on the entire projective family. Its image under (2) is zero, already by evaluating at the fixed point of the diagonal subgroup. This explains why a proof of vanishing must use information beyond projective patches, even if it is allowed arbitrarily many independent labeled variables.

## 7. Scope and sources

For the analytic identities see Zagier, [The dilogarithm function, Sections 3–4](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf#page=8). The group comparison uses [the coefficient calculation](../campaign6/Comparison.md). Compare the [Čech complex in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/Algebra/Cech/CechComplex.lean), [elementary expansions in math](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/312.md), and [separate comparison maps in zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer). The conclusion concerns the kernel of an enlargement of covers. It does not construct a nonzero class of the conjectural vanishing group.

## 8. Formal scope and replay

The alternative block proof used in [ProjectiveLie](../lean/BeilinsonSoule/ProjectiveLie.lean) is elementary. Write a traceless matrix as $hH+eE+fF$ in the usual basis. Bracketing twice with the constant $H/2$ and subtracting from the original isolates $hH$. Brackets with constant $E,F$ then isolate the other coefficients as multiples of $H$. The functions occurring on $H$ form a unital algebra by taking brackets of multiples of $E,F$. For any given index, normalize separating functions to be one at this index and zero at each selected inequivalent index. Multiplying them gives its block indicator. This yields the entire copy of the traceless Lie algebra on that block.

[ProjectiveSphere](../lean/BeilinsonSoule/ProjectiveSphere.lean) proves the determinant identities, the deduction of (6) from the three integral tests and the factor four in (7). The integral itself, its well-definedness and the nonzero sign are proved on paper. [ProjectiveRetract](../lean/BeilinsonSoule/ProjectiveRetract.lean) verifies reflection of boundaries by local retractions and composes this with the length-five comparison on finite data. In this application use the vector space of all labeled triple orbits to contain the various $C(J)$. The intersection of the individual subspaces is exactly $C(J)$, since each common triple has a single label orbit and hence lies in one block. The cycle condition separates over the disjoint blocks. Use the same argument for lengths four to six. Linear maps defined on a patch may be extended arbitrarily to the ambient space. Only their restrictions and pairwise agreement enter the comparison. The field constructions of these maps and the passage to the infinite family are outside these Lean statements.

~~~sh
cd lean
lake build
python3 -X utf8 -IB verify_incidence.py ../../check
~~~
