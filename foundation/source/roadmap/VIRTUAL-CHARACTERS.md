# Virtual characters and removal of the centre

29 December 2026 · Research proof for review · [Polynomial test](POLYNOMIAL-TEST.md) · [Two strings](TWO-STRINGS.md)

This note computes the contribution of the centre of every connected joint group in the homogeneous polynomial test. It allows unrelated finite covers on the different faces. The answer uses ordinary symmetric powers of $U=F^\times\otimes_{\mathbb Z}\mathbb Q$. Throughout $F$ is algebraically closed, of any characteristic.

The [calculation one weight higher](RATIONAL-FIELDS.md) uses the quotient and the derivative together to test vanishing over rational function fields.

## 1. Statements

Use the graph $G_N$ on the vertices $0,1$ with $N$ parallel arrows from $0$ to $1$, in a specified order. With $N>0$ its group at either vertex is free of rank $N-1$. We grade by **the number of arrows** $N$, with alternating deletion as differential. Thus $N=n+1$ for group degree $n$. The involution $\iota$ exchanges vertices and reverses the arrows. We take its negative eigenspace. At $N=0$ the two vertices are separate, so the negative space of constants is a line. As in [FINITE-FACES §3](FINITE-FACES.md#3-changing-the-vertex-and-multiplying-lists), this convention keeps all positive degree homology of the exact list complex. By [the moment isomorphism](POLYNOMIAL-TEST.md#1-the-test-on-matrix-tuples) the same holds for each positive weight separately.

Write $C^q$ for this version of $L^q$, the homogeneous moments of degree $q$. Thus $C^0=\mathbb Q$ in degree zero only, and $C^q_0=C^q_1=0$ for $q>0$. Write $\mathcal H^q_N=H_N(C^q)$ and $\mathcal H=\bigoplus_{N,q}\mathcal H^q_N$.

For a finite family take its **one joint** Zariski closure as in [POLYNOMIAL-TEST §1](POLYNOMIAL-TEST.md#1-the-test-on-matrix-tuples). We may use the simple constituents and assume its identity component is reductive. Define $D^q$ by the same test but restrict the polynomial to a maximal torus of the **derived group of the identity component**. This changes the space of relations. In particular every representation with virtually solvable image now gives zero in positive polynomial degree. The operation retains every simple factor, including those permuted by components.

**Theorem.** There is an algebra structure on $\mathcal H$ and a map $U\to\mathcal H^1_2$ with the following properties.
1. $\mathcal H$ is a free module over $\operatorname{Sym}(U)$ by this map. The degree of $U$ is $(2,1)$ in the order $(N,q)$.
2. Projection to the derived tori induces
$$
                 H_N(D^q)=\big(\mathcal H/(U)\mathcal H\big)^q_N .           \tag{1}
$$
In particular, at the first weight $q$ of possible failure of strong vanishing, for all $N>2q$ one has
$$
                     K_{N-1}(F)_{\mathbb Q}^{(q)}
                            \simeq H_N(D^q).                               \tag{2}
$$
Here the hypothesis on the smaller weights is the one in [TWO-STRINGS §1](TWO-STRINGS.md#1-statement). In that range a contribution $U\mathcal H^{q-1}_{N-2}$ is zero. For $q=1$ the same conclusion follows from $C^0$ directly.

**Toric calculation.** The subcomplex of $C^q$ spanned by lists that become triangularizable on a finite-index subgroup has homology
$$
               \begin{cases}
                 \operatorname{Sym}^q U & N=2q,\\
                 0                      & N\ne2q .
               \end{cases}                                                \tag{3}
$$
Its map on homology to $C^q$ is injective. This is a calculation for arbitrary cycles in that subcomplex. It does not require that the relations on a cycle be witnessed in a single virtually solvable group.

Formula (2) in particular tests degree four and weight two by quadratic forms on the semisimple factors alone, with all simultaneous identifications retained. This remaining complex need not be zero on chains. Its exactness in the stated range is open.

## 2. Passing to finite covers

For a finite-rank free group $P$ put
$$
           B^q(P)=\varinjlim_{K\triangleleft_{\rm fi}P} L^q(K),
         \qquad
           W(P)=\varinjlim_{K\triangleleft_{\rm fi}P}\operatorname{Hom}(K,\mathbb Q).
$$
Here $K$ ranges over normal subgroups of finite index and the transition maps are restrictions. All these restrictions on $L^q$ are injective since finite index preserves the identity component of any joint closure. One may use arbitrary finite-index subgroups, by passage to the normal core. The spaces have an action of $P$ by conjugation with each vector fixed by a finite-index subgroup. For a homomorphism $P'\to P$ take the inverse image of $K$ and restrict. More generally one may pull back along a homomorphism from a finite-index subgroup of $P'$ to $P$. Choices agreeing on a further finite-index subgroup give the same map. Transport between groups based at different vertices is by conjugation along the path. We call these coefficient spaces virtual since we allow passage to a finite cover.

There are natural identifications
$$
                    B^q(P)^P=L^q(P),\qquad B^1(P)=W(P)\otimes U.             \tag{4}
$$
For the first, an invariant element at a normal stage $K$ is recovered by induction to $P$ divided by the index. Indeed restriction of the induced representation at $K$ is the sum of all the conjugates, which implies the assertion on moments. For the second, degree one is determinant. A character having zero weight on the connected torus of the joint closure has finite image. Conversely a finite-image character restricts trivially to the torus. Clearing rational denominators gives $L^1(K)=\operatorname{Hom}(K,U)$ since $K$ is finite-rank free and every finite set of values in $U$ uses finitely many elements of $F^\times$. Take the filtered union.

More explicitly, $B^\bullet(P)$ is the filtered union of rings
$$
          \big(\operatorname{Sym} (X^*(T)\otimes\mathbb Q)\big)^{\mathcal W},
                                                                            \tag{5}
$$
where $T$ runs through maximal tori of connected joint groups and $\mathcal W$ is their Weyl group. Indeed after a finite-index restriction the image lands densely in the identity component, so (5) follows from [the truncated character calculation](POLYNOMIAL-TEST.md#2-a-finite-stage-of-the-representation-ring), now with no disconnected component action. Conversely any representation at a finite-index stage is included after restriction of an induction to $P$. Taking a further normal finite-index subgroup puts all the finitely many actions in one connected stage. If necessary replace the actions by their composition factors there. A restriction of a simple to a normal finite-index subgroup is semisimple, since the sum of translates of any simple submodule is the original module. This argument also works in positive characteristic.

The degree-one space of (5) is the central character space over $\mathbb Q$. The rational character space splits as this fixed part and the span of roots. Indeed the product of the connected centre and the semisimple derived group maps onto the connected reductive group with finite kernel. Consequently (5) is a polynomial algebra over the derived-torus invariants in the central variables. Killing its linear part restricts to the derived torus. These descriptions commute with pullbacks in the sense of quotient rings, since degree one always pulls back to degree one. They do not assert that restriction preserves a chosen splitting.

The Koszul complex for multiplication by $B^1(P)$ resolves $B^\bullet(P)/(B^1(P))$. This follows at each stage of (5) by the polynomial description and passes to filtered colimits since each tensor uses only finitely many elements. In total polynomial degree $q$ its term in resolution degree $p$ is
$$
                  \bigwedge^p (W(P)\otimes U)\ \otimes B^{q-p}(P)
                         \quad(0\le p\le q).                              \tag{6}
$$
Take invariants under $P$ and then the negative vertex part. Invariants on these modules are exact by finite averaging. More explicitly to lift a fixed vector, lift it arbitrarily and average its lift over the finite quotient fixing that lift through a normal subgroup. The resulting resolution is one of $D^q$. To see that the quotient uses exactly the common derived tori prescribed in §1, note that a surjection of connected reductive groups induces a surjection of the derived groups. Thus restricting to larger joint groups introduces no extra zero relations on a previous derived torus. Conversely an invariant in the quotient lifts by exactness to an invariant moment.

## 3. A two-degree shift

We need the homology of the terms (6). Let $M$ be any coefficient functor with the virtual pullbacks of §2, here a tensor product of copies of $W$ and $B^j$ with constant vector spaces. At a graph form the following complexes with respect to deletion.
* $V(M)$ consists of compatible values at the two vertices. Write $M_v=M(\pi_1(G_N,v))$ and use transport along each edge. For $N>0$ this is $M_0^{P}$ with $P=\pi_1(G_N,0)$. At $N=0$ it is $M(1)\oplus M(1)$.
* $R(M)=M_0\oplus M_1$ consists of arbitrary values at the vertices.
* $E(M)=\bigoplus_i M_0$ consists of one value at the start of each oriented edge. On restricting along a deletion one forgets the missing component and restricts all others. On reversing an edge use negative transport to the other end.

There is an exact sequence of complexes commuting with vertex swap
$$
 0\longrightarrow V(M)\longrightarrow R(M)
     \xrightarrow{\delta} E(M)\longrightarrow V(W\otimes M)
       \longrightarrow0,\quad
          \delta_i m=m_0-a_i^*m_1 .                                       \tag{7}
$$
Here $a_i^*$ transports from vertex $1$ to $0$. The kernel is immediate. The cokernel is degree-one cohomology of a graph with local coefficients. Contract a tree edge to see it as crossed homomorphisms on the free group modulo principal ones. Restrict a crossed homomorphism to a normal finite-index subgroup acting trivially on the finite span of all translates of its generator values. There it becomes an ordinary homomorphism with values in that finite span, invariant under the outer action. This gives the displayed last arrow. For a finite-dimensional module on which $K$ acts trivially, restriction identifies degree-one cohomology with $\operatorname{Hom}(K,M)^P$ by the restriction sequence, since both positive degrees one and two of $P/K$ vanish by averaging. This proves bijectivity after filtered union, since every vector and every prescribed finite set of edge values is in such a module. The formula uses only transport and restriction and hence is natural. At zero arrows the first map is an isomorphism and the last two spaces are zero.

Both $R(M)$ and $E(M)$ are acyclic in all degrees. Add a new first arrow $X$. To extend the value based at $v$ take loops having an even number of occurrences of $X$, counting both orientations. This is a subgroup of index at most two. Erase $X$ and read the remaining labels as an alternating path starting at $v$, forgetting the old orientations. The result is a based loop. Adjacent inverse steps remain cancellable or disappear entirely. The even condition makes this a homomorphism. Use the resulting virtual pullback. With no old edges the target group is trivial. On $E$ use this construction for each old component and put zero at $X$. The face deleting $X$ returns the given value, and every other face commutes with this extension, including on the empty graph for $R$. Hence the extension contracts the augmented complexes. Exactness of taking an eigenspace and (7) give isomorphisms
$$
             H_N V(W\otimes M)^-\ \xrightarrow{\ \sim\ }\
                      H_{N-2}V(M)^-.                                      \tag{8}
$$
Negative subscripts mean zero.

## 4. The inverse shift and permutations of factors

Here is a useful formula for the inverse of (8). Let $f$ be a negative cycle in $V(M)$, written at vertex zero. Add the letters $Y,X$ in that order. On the subgroup of loops having an even total number of new letters, erase the old letters to get a loop on $Y,X$ and erase the new letters to get a loop on the old graph. For either erasure start at vertex zero. Let $m$ be the number of occurrences of $X$ in odd positions minus those in even positions of the **new** word, with positions starting at one. Then $m$ is an additive character of that subgroup. With the evident virtual pullbacks the inverse shift is represented by
$$
                              2m\otimes f.                                 \tag{9}
$$

To see this, apply the contracting extension on $R$ with $X$ to the cycle. The defect under $\delta$ at any old edge is zero by transport along that edge. At $X$ it is twice the old value after erasure, since the two extensions use opposite starting vertices and $f$ changes sign. Apply the extension on $E$ with $Y$ to this defect. It has only the $X$ component, given after the two erasures. More precisely the two successive pullbacks initially use a subgroup on which the separate erasures are loops. Restriction to this subgroup gives the same element as the single erasure of both labels, by the definition of virtual pullback.

To take its image under the last arrow of (7), sum the transported edge values around a loop. Before a given $X$ let $r$ be the number of old letters and $j$ the number of new ones. The sign of traversal is $(-1)^{r+j}$. Transport of the value changes its sign by $(-1)^r$. Indeed a prefix with an even number of old labels acts by ordinary old transport, whereas an odd prefix also interchanges the old vertices in the erased reading. In the reverse direction include the extra $X$ in the prefix for transport to the starting vertex of that edge. This does not change $r$. These identities can be checked on the intersection of the finite-index subgroups used in all transports in the loop. Thus the product of signs is $(-1)^j$, giving (9). The calculation also holds for the empty old graph, where the input has opposite values at the two vertices. The two connecting maps recover $f$ since the extensions contract the differential, proving the formula including its normalization.

Iterate (9) with $p$ ordered pairs of new letters. The result on a common finite cover is $2^p$ times the tensor product of the $p$ separate winding characters with the erased old value. The order of the pairs is immaterial on homology when the $W$ factors are permuted with them. Indeed exchanging two pairs is an even permutation of the labels. On homology any permutation acts by its sign in the following precise sense. First represent the cycle by a Moore cycle, using simplicial normalization in positive label degrees. In degree one this is automatic for the negative complex, which is zero there. Formula (9) gives another Moore cycle since deleting one letter of the pair makes the winding zero. For a Moore cycle the adjacent exchange rule follows by pulling it back to the three adjacent labels $i,j,i$ in place of $i,j$. Only the deletions of the two copies of $i$ contribute, with the same sign. The pullbacks used here are provided by relabelling the graphs. Degree zero needs no exchange rule.

It follows that the $p$ copies of $W$ in this calculation transform trivially under permutations on homology. Taking the alternating summand in the $p$ copies of $W\otimes U$ therefore gives, for the horizontal homology of (6) after invariants and the negative projection,
$$
                     \bigwedge^p U\otimes\mathcal H^{q-p}_{N-2p}.           \tag{10}
$$
With the symmetric summand and $M=\mathbb Q$ instead, (9) gives (3) as a vector space. To identify the subcomplex, a virtually triangularizable representation has only characters on a connected stage, and conversely every polynomial in such characters is a linear combination of moments of characters there. For the latter use polarization and products of characters. Average and induce back as in (4). The finitely many induced characters have virtually diagonal images. The injection in (3) will follow below.

## 5. Multiplication and a derivative

We describe the multiplication and prove the freeness needed for (1). For $N$ labels take the exact category of representations on the two vertices with all arrows invertible, using two independent spaces with no arrows for $N=0$. On $K$-groups take the negative projection $e^-=(1-\iota)/2$. For the empty graph identify the projection of $(x,0)$ with $x$, so that $(x,-x)$ corresponds to $2x$. Use this same convention for constants when identifying (9) with products below.

On disjoint consecutive alphabets use the biexact product of [FINITE-FACES §3](FINITE-FACES.md#3-changing-the-vertex-and-multiplying-lists). More explicitly double each representation, using the given arrow and its inverse as the odd involution on the two summands. Tensor the two doubled spaces, with each letter acting on its own factor. Collect the pieces of total parity zero and one as the new vertices. Switching either factor switches the output vertices. Thus $e^-x*e^-y=e^-(x*y)$. Deletion has the signed product rule in the grading by number of labels. The class of $e^-(F,0)$ is the unit. This defines the algebra on
$$
                 \bigoplus_N H_N\big((K_0)_{\mathbb Q}^{-}\big)
                                \simeq \mathcal H.                          \tag{11}
$$
To justify the right side, the isomorphism of [POLYNOMIAL-TEST §3](POLYNOMIAL-TEST.md#3-why-truncating-the-moments-retains-low-weights) splits each degree by the moment maps. The weights on homology are finite in each degree by [TWO-STRINGS §6](TWO-STRINGS.md#6-the-weight-argument). The product respects this splitting, as can be checked on the finite cover where both erased words have even length. On that cover write $P_0,P_1$ for the series of moments at the two starting vertices of the first factor, and $Q_0,Q_1$ for the second. The series at the first new vertex is $P_0 Q_0+P_1 Q_1$, using the common torus. Thus for negative inputs it is $2P_0Q_0$. With the empty factor normalized as above the same convention gives the unit. This proves degree additivity using the entire series, or its truncations. The product is graded commutative by the exchange rule of §4.

Let $u=[a]\in U$. On labels $Y,X$ with arrows $1,a$ use the class $z(u)$ of the negative projection of this rank-one list. Its first moment at vertex zero is $m u$. It is a cycle. With the convention of [FINITE-FACES §1](FINITE-FACES.md#1-statement) the bar generator is $YX^{-1}$ and $m(YX^{-1})=-1$, so this class represents $-u$ under the determinant identification $H_1(L^1)=U$. Thus $z$ is linear on $U$. For an arbitrary negative input on a nonempty alphabet, multiplication by $z(u)$ in the moment description is the inverse shift (9) followed by multiplication of the new character with the old moment. For the empty input (9) starts with the pair $(x/2,-x/2)$ and again gives the asserted product. All identities about homology here can equivalently be checked on the direct sum of the moment complexes, with the indicated product and the unit.

There is a linear map
$$
                     \nabla:\mathcal H_N\longrightarrow
                                   \mathcal H_{N-2}\otimes U                \tag{12}
$$
satisfying
$$
                 \nabla(z(u)b)= b\otimes u + z(u)\nabla b .                 \tag{13}
$$
Here we sum over the weights. We include the construction because the existence of this derivative is stronger than the fact that the product is represented on finite covers.

Apply connective rational $K$-theory to the exact categories on the graphs, retaining the empty graph and the alternating face differential. Use the filtration by the number of labels on the realization, counting the empty term in degree zero. Equivalently take the homotopy cofiber of augmentation from the nonempty simplicial realization to the empty term. The first page in bidegree $(N,t)$ is $K_t$ of that category over $\mathbb Q$ and $d_1$ is alternating deletion. The tensor product on consecutive alphabets makes this a multiplicative filtration. Indeed the product on two simplices is their ordered join, whose facets are the joins with a facet of one of the inputs in exactly the signed product rule. More explicitly take the tensor of each value of the augmented diagram with its simplex of barycentric parameters, using the cone for the augmentation. The quotient for $N$ letters is the value suspended $N$ times. Model the cone by the nonnegative coordinates of total at most one with total one collapsed to a point. The locus of a zero coordinate is glued by the corresponding deletion, including the origin for the empty term. Multiplication of cones uses the one-point compactification of the nonnegative orthant, identified with this model by dividing each coordinate by one plus the total. Concatenation of coordinates is associative and any zero coordinate is still a face. It induces the ordered product on the quotients. The biexact maps on $K$-theory commute with these identifications and supply the product, with the usual coherent tensor isomorphisms or a strictified model. Thus $d_2$ is a derivation on the second page. Only the product of degree-zero internal classes and its two degree-one outputs will be used. In those bidegrees this also follows from taking a lift of each cycle and applying the boundary product rule twice.

Take the negative summand throughout. The product commutes with the projection in the indicated sense. By dévissage and naturality as in [TWO-STRINGS §4](TWO-STRINGS.md#4-a-first-quadrant-spectral-sequence), the row $t=1$ is the row $t=0$ tensored with $U=K_1(F)_{\mathbb Q}$, also on the empty graph. These identifications are compatible with multiplication by the row $t=0$, since an external scalar in $K_1(F)$ can be put on either tensor factor. Use the convention placing the label suspension first. Moving an internal degree-one scalar past $b$ label suspensions then incurs the sign $(-1)^b$. The differential $d_2$ out of row zero now has the shape (12).

For clarity its value on $z([a])$ can be computed without any higher operations. Before projecting, the two deletions of $(1,a)$ are the two one-edge representations. Choose the isomorphism between them that is the identity at vertex zero and multiplication by $a$ at vertex one. A filling of their difference in the row of objects is the path of this isomorphism. Its next boundary, on the two isolated vertices, is the pair of automorphisms $(1,a)$, up to simultaneous inversion according to the boundary convention. This is the defining lift-and-boundary calculation of $d_2$. In additive $K_1$ it gives $(0,[a])$ up to sign. Projecting to the negative line gives $\pm[a]$ in our normalization. In label degree $N$ define (12) to be $(-1)^N d_2$ with the global sign chosen to give $[a]$ here. In the product rule for $d_2(z(u)b)$ the first term incurs the sign $(-1)^{N-2}$ from moving its internal scalar past the labels of $b$. The other term has the same sign adjustment in (12) for $b$ and for the product. This gives (13).

To conclude freeness, choose a homogeneous vector-space section of $\mathcal H\to\mathcal H/(U)\mathcal H$. Products of elements of the section with monomials in $z(u)$ span by induction on the label degree. If there is a relation, choose a finite linearly independent list of variables encompassing it and collect monomials. Apply to it the partial derivatives from (12) and linear functionals dual to those variables, with multi-index that of a nonzero coefficient of **least total monomial degree**. Reduce modulo $(U)\mathcal H$. Any term in which a derivative fell on the section still contains a variable. Of the least-degree monomials only the chosen one can survive, and its coefficient is multiplied by a nonzero product of factorials. This is impossible by the choice of a section. The argument does not require the partial derivatives to commute on the section.

## 6. The Koszul differential after the shift

Take the bounded resolution (6) on each graph, with $p$ decreasing and the alternating deletion direction $N$ decreasing. The action and the projections of §2 commute with both. Take horizontal homology first. The resulting page in degree $(p,N)$ is (10). The next differential is the usual Koszul differential on $\mathcal H$ for the variables $z(u)$,
$$
       (u_1\wedge\cdots\wedge u_p)\otimes b
         \longmapsto
       \sum_{i=1}^p(-1)^{i-1}
         (u_1\wedge\cdots\widehat u_i\cdots\wedge u_p)\otimes z(u_i)b .       \tag{14}
$$
One may take the sign of totalization on the horizontal differential. To check (14) represent the ordered terms before antisymmetrization by the $p$ separate pair shifts of §4. Multiplying one of the $W\otimes U$ entries into $B^{q-p}$ uses the same winding and erased old moment as the product of §5. Move its pair to the last of the new positions, an even permutation. All other pairs are exactly the remaining shifts. This gives the formula including its coefficient, since normalized antisymmetrization followed by the exterior projection is the identity.

By freeness, the homology in positive Koszul degree is zero. Indeed it suffices to check this on the polynomial ring, then tensor with the chosen section. The finite-variable calculation passes to arbitrary $U$ by filtered union. Degree zero gives the quotient in (1). The other order of calculation gives $H_N(D^q)$ since (6) is a resolution. The map is induced by projection, proving (1).

The pure winding classes of §4 in the symmetric tensor case map to the corresponding products of $z(u)$, using (9) at every step. These are independent by (13) applied to the unit and freeness. This proves the last assertion of (3).

## 7. What remains in degree four

In weight two the derived-torus space has one rational quadratic direction for each simple factor of a connected joint semisimple group, with equality of coefficients on factors identified by components. To see the assertion use the root system of that group. The reflection representation of each irreducible root system has a unique invariant symmetric bilinear form up to scalar. Indeed each simple reflection forces its root to be orthogonal to its fixed hyperplane, and the relative scalars on adjacent simple roots are then determined. There is no cross-term between different factors since a Weyl group has no fixed vector on the span of its roots. The index of a pullback on any simple factor can be calculated by evaluating on one nonzero cocharacter of that factor. Different factors must be retained separately.

Thus at $n=4$ the required equation is a finite sum of six-arrow boundaries whose projected quadratic coefficients on **all** the joint derived factors agree with the given five-arrow input. The test allows a [single input with finite proper faces](POLYNOMIAL-TEST.md#4-a-single-polynomial-on-one-relative-simplex). It is enough to solve in this quotient. The kernel removed here cannot contribute a further obstruction even at the first required degree, because (13) proves injectivity immediately below it. The existence of such a filling in general remains unproved.

## 8. Formal and numerical checks

The [Lean shift comparison](../lean/BeilinsonSoule/VirtualShift.lean) proves preservation of cycles, reflection of boundaries and surjectivity modulo boundaries in (8) from the exact sequence and the two contractions. It also checks the transported winding sign on every word. The graph interpretation of the sequence is on paper. [Regularity](../lean/BeilinsonSoule/Regularity.lean) checks a second proof of regularity, adequate for the Koszul calculation, directly from the commutator and local nilpotence. With any other set of variables killed, write $Z$ for multiplication and $D$ for its partial derivative. If $Zv=0$, then
$$
                     0=D^{i+1}Zv=(i+1)D^iv+ZD^{i+1}v .
$$
High derivatives vanish since (12) decreases label degree by two. Descending in $i$ gives $v=0$. The identity and descent hold modulo the submodule generated by any set of the other variables. The [Lean moment tests](../lean/BeilinsonSoule/TorusTest.lean) prove the all-weight grid test and the smaller quadratic test with signed multiplicities, given the common lattice coordinates.

Run the following from the source directory. Use the [alpha.11 solver build](ALPHA11.md) and a fresh output directory for the optional second line.

~~~sh
python -X utf8 -IB roadmap/virtual_characters.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/virtual_characters.py --engine ../RE2-alpha11 --solver PATH_TO_SOLVER --out ../alpha11-pages
(cd lean && lake build BeilinsonSoule.VirtualShift BeilinsonSoule.Regularity BeilinsonSoule.TorusTest)
~~~

The [script](virtual_characters.py) uses the engine to check signed Koszul columns and ranks at five pairs of variable count and polynomial degree. For example in five variables and degree five the dimensions are $126,350,350,150,25,1$ and the nontrivial successive ranks are $126,224,126,24,1$. It checks all four evaluation ranks, including a $36$-point quadratic test in rank eight that loses one rank on deleting its final test. It checks the signs in (9) through length twelve on the two distinguished letters and a symbol for an old letter. At length twelve there are $141214$ loops on the indicated cover detecting loss of the transport sign.

The optional W70 calculation takes the nonunital differential graded algebra on $z,u$ with $dz=u$, $du=0$, modulo all products of three or more generators, where $z$ has bidegree $(2,0)$ and $u$ has bidegree $(0,1)$ for labels and internal degree. Thus $z,u,z^2,zu$ is an ordered basis. Negate total degree and label count for cohomological indexing with decreasing filtration. Supply the strict commutative product with all higher normalized operations zero. The arity and degree caps $(2,3),(3,2),(4,1)$ give $9,193,617$ checked cells. The induced differential is zero on page one, has the coefficients one and two on page two and leaves the zero space on page three. The separate replay rejects changing the two to one. This checks a finite example of the product differential, not the spectral sequence of the exact categories.
