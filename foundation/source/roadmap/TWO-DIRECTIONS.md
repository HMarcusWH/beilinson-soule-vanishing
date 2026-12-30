# Two directions in every degree

29 December 2026 · Research proof for review · [One cut](CIRCLE-CUT.md) · [Tomei source](LINEAR-LAYERS.md#3-a-fixed-source-for-the-rank-question)

## 1. The square complex

Fix a characteristic and assume
$$
 K_d^{(j)}(L)_{\mathbb Q}=0\quad(0<j<q,\ d\ge 2j)
 \quad\text{for fields of that characteristic}.                       \tag{L}
$$
This suffices at the first weight of failure. In weight two this is unconditional. Fix $n\ge 2q\ge4$ and put $N=n+1$. We use rational coefficients and an algebraically closed field $F$ of the given characteristic.

Let $G_S$ be a graph on two vertices $0,1$ with parallel oriented edges indexed by $S$. Use the following subcomplex $W_N$ of $G_{[N]}\times G_{[N]}$.

* Retain the four vertices and all edges.
* Retain the square $(i,j)$ exactly when $i\ne j$.

A system on it consists of $4N$ invertible matrices of common size. The arrows out of $00$ are $a_i,d_j$ in the two directions and those into $11$ are $a'_i,d'_j$ in these directions. The only conditions are
$$
                      d'_j a_i=a'_i d_j \qquad(i\ne j).              \tag{1}
$$
The second label $j$ will be the **omitted** letter of a size-$n$ subset.

**Theorem.** There is an additive function $B_F$ on systems (1), with values in $K_n^{(q)}(F)$, invariant under isomorphism and additive in short exact sequences. It is natural under extensions of algebraically closed fields. It is unchanged by replacing all the $a$ arrows while keeping the $d$ arrows fixed, or conversely, subject only to invertibility and (1). There is no need to keep an extension of these systems to other directions.

Let $E$ be any flat system on the full dual cubes of $M_n$. For each of the $2^{n-2}$ settings $v$ of bits $2,\ldots,n-1$, restrict to the two remaining directions. These give systems $E_v$ on $W_N$. Then
$$
             v(E,[M_n])=\sum_{v\in\{0,1\}^{n-2}}(-1)^{|v|} B_F(E_v). \tag{2}
$$
Here $|v|$ counts the ones. On the left $v(E,[M_n])$ means the selected primitive value as in [the fixed source](LINEAR-LAYERS.md#3-a-fixed-source-for-the-rank-question). The orientation used there is retained.

Consequently it suffices to show that $B_F$ vanishes on (1) in arbitrary rank. More precisely the alternating-sum test (2) for systems coming from the full cubes is equivalent under (L) to the vanishing for all fields in the given characteristic in degree $n$ and weight $q$. We do not assume that arbitrary families of corners extend. Section 8 gives an additional argument in the other direction for the single-corner question.

This construction uses higher $K$-theory. It does not reflect an ordinary two-dimensional homology class into dimension $n$. The extra dimensions in $B_F$ come from compatibility on inclusions of the rectangular subcomplexes $G_S\times G_T$ for nonempty disjoint $S,T$.

## 2. A quotient for products

Use connective rational $K$-theory $K=K(A)$ for a field or one of the regular local rings in [the specialization argument](CIRCLE-CUT.md#2-a-natural-quotient-with-the-same-weight). Let $I=\tau_{\ge1}K$ be the fibre of the rank augmentation to $H\mathbb Q$, considered as a $K$-module. Use the quotient spectrum
$$
    P(A)=I\otimes_K I,\qquad
    D_2(A)=\operatorname{cofib}\big(P(A)\xrightarrow{\mu}K(A)\big). \tag{3}
$$
All tensor products of spectra are derived. In particular a coefficient acting by a module operation can be moved from the first to the second positive factor **with the specified balancing homotopy**. A tensor product over the rationals alone would not have this property. The composite $P(A)\to K(A)\to D_2(A)$ has a fixed nullhomotopy.

The multiplicative Adams operation $\psi^2$ acts naturally on (3). For this use [Elmanto–Morrow, Appendix B.1](https://arxiv.org/pdf/2309.08463#page=77), with the ordinary operation on homotopy groups as explained there. We claim that inclusion induces an isomorphism
$$
         K_n^{(q)}(A)\ \simeq\ (\pi_n D_2(A))_{(2^q)},               \tag{4}
$$
where the right side is the generalized eigenspace. In particular we may project $\pi_nD_2$ naturally back to the group on the left.

Indeed filter the two-sided bar for $I\otimes_K I$ by length. The normalized term of interior length $s$ is the $s$-fold suspension of $I^{\otimes_{\mathbb Q}(s+2)}$, since $K=\mathbb Q\oplus I$ by the augmentation and unit. The filtration is finite in each range by connectivity. Each tensor factor has positive weight on homotopy groups. For fields this uses the vanishing in nonpositive weights in positive degrees and the finite Adams decomposition, as in [the linear change argument](LINEAR-LAYERS.md#1-a-linear-change-preserves-the-selected-class). For the local rings use the injection to the fraction field in [CIRCLE-CUT §2](CIRCLE-CUT.md#2-a-natural-quotient-with-the-same-weight). If the weights $j_i$ sum to $q$, all are smaller than $q$. By (L) a nonzero such term has total degree at most
$$
                 s+\sum_{i=1}^{s+2}(2j_i-1)=2q-2 .
$$
Thus neither $\pi_n P$ nor $\pi_{n-1}P$ has the required eigenvalue. Exactness proves (4), including the assertion about the natural projection. All the vector spaces here have split annihilating polynomials in a fixed degree, without a finite-dimensionality assumption.

## 3. Evaluation on rectangular pieces

Write $\mathcal R_F(U)$ for the exact category of finite flat systems on $U$ and $R_F(U)=K(\mathcal R_F(U))$. It is a module over $K(F)$ by tensoring with constant systems. The evaluation (5) of [CIRCLE-CUT §3](CIRCLE-CUT.md#3-closing-a-circle) is $K(F)$-linear. For a graph $G_S$ put
$$
        L_S=\ker(\mathbb Q^S\xrightarrow{\sum}\mathbb Q).
$$
The inclusion of the one-cycles $L_S[1]$ in the graph chains is natural for inclusions of sets. Evaluation on these cycles lifts canonically to
$$
          R_F(G_S)\otimes_{\mathbb Q}L_S[1]\longrightarrow I.
$$
The source is 1-connective. The same connectivity argument works for modules over a connective ring spectrum. In particular the lift is a map of modules. Here $[j]$ puts a vector space in homological degree $j$.

Exterior product gives an equivalence
$$
        R_F(G_S)\otimes_{K(F)}R_F(G_T)
                    \ \simeq\ R_F(G_S\times G_T).                   \tag{5}
$$
To check it, each category is of finite length. Its $K$-theory is a direct sum of copies of $K(F)$ indexed by its simple objects, using tensor with those objects, by [dévissage, Weibel V.4.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf#page=34). Simples of the product are exactly the exterior products of simples. Indeed the images of the two group algebras are commuting finite-dimensional algebras. Each radical generates a nilpotent ideal in the joint algebra, hence acts trivially on a simple module. Over $F$ the semisimple quotients are products of full matrix algebras, giving the assertion by tensoring. The argument proves that the **natural** exterior product is an equivalence. There is no need to choose representatives of simple objects functorially.

It follows that evaluation on
$$
         L_S\otimes L_T[2]\ \subset C_2(G_S\times G_T)
$$
with any system on the product factors through $P(F)$, using the two positive evaluations. The entire statement holds naturally in inclusions of rectangles, paths of systems and their exact-category $K$-theories. In detail the precomposition of the proposed factorization by (5) agrees with evaluation by the exterior product pairing of fibre functors. These are natural maps on the diagrams. An objectwise equivalence of diagrams is an equivalence, so the factorization transfers back with its homotopy to evaluation. We obtain a coherent nullhomotopy in $D_2(F)$ on all these rectangles. Keeping the homotopy in this assertion is essential.

## 4. The chains and signs

Take the cubical complex on the middle bits, keeping all labels of sizes $2,\ldots,n-1$. Order its face category from a cube to its faces. A positive-dimensional middle cube $\sigma$ specifies a nonempty chain of labels. Let $S$ be its smallest label and $T$ the complement of its largest label. The available endpoint directions over this cube form precisely
$$
          U_\sigma=G_S\times G_T .
$$
For a vertex $v$ put $U_v=W_N$. An arrow to a face gives an inclusion of the endpoint complexes. At each positive-dimensional cube take the coefficient space $Z_\sigma=L_S\otimes L_T$, and at a vertex take $Z_v=Z_2(W_N;\mathbb Q)$, the cellular two-cycles. All maps are inclusions of cycles. Give these spaces internal degree two.

Let $C$ be the homotopy colimit of this diagram of chain complexes. Here is a chain model. A strict flag $\sigma_0>\cdots>\sigma_l$ in decreasing dimension gives $Z_{\sigma_0}$ in degree $2+l$. The differential deletes with alternating signs, applying the inclusion when deleting the first term. This is the normalized simplicial replacement. Map it to chains on $M_n$ by taking the endpoint cycle times the oriented simplex of the middle barycentres, in the order of the flag. The inclusions give exactly its faces.

For a top middle cube write the labels as
$$
   \{a,b\}\subset\{a,b,i_3\}\subset\cdots
       \subset [N]\setminus\{c,d\},\qquad a<b,\quad c<d.
$$
Write $\epsilon$ for the sign of $(a,b,i_3,\ldots,i_{n-1},c,d)$. Its coefficient cycle before subdividing, with the two endpoint axes put first, is
$$
         (-1)^{n-1}\epsilon(e_a-e_b)\otimes(e_c-e_d).                \tag{6}
$$
In the permutation $(a,b,\ldots,c,d)$ the last arrow omits $d$. This contributes a minus sign, and moving the last bit to second position contributes $(-1)^{n-2}$. The other three choices are the two transpositions of endpoints.

Set $t=n-2$. In a full flag ending at $v$ let $p$ be the permutation of the $t$ middle axes in their order of deletion. The relative orientation of the barycentric simplex is
$$
                       \operatorname{sgn}(p)(-1)^{t-|v|}.
$$
Each step from a centre to a facet centre has signed displacement $v_i-1/2$ in precisely the deleted direction. Thus the coefficient of a full flag in the oriented fundamental chain $u$ in $C$ is
$$
     -(-1)^{|v|}\operatorname{sgn}(p)\epsilon
                            (e_a-e_b)\otimes(e_c-e_d).              \tag{7}
$$
It is a cycle. For deletion of an intermediate cube or the last vertex the two completions have opposite signs. At a missing initial cube sum over completions of the chain of subset labels. For each endpoint edge pair the two possible permutations differ by the adjacent interchange at the missing size and cancel. This argument also handles the first or last middle rank, where the endpoint edge pair must be fixed **after** inclusion into the face. The chain maps to the fundamental cycle by the subdivision calculation.

Let $C_+$ use the full subcategory of positive-dimensional cubes. Its chains are a subcomplex. Modulo $C_+$ the chain group splits according to the final vertex. Write
$$
            C/C_+=\bigoplus_v C_v .
$$
In $C_v$ retain just flags ending at $v$, and omit the differential deleting $v$ from a nontrivial flag. The complex is independent of $v$ under the identification by subset labels. The image of $u$ is the alternating sum $((-1)^{|v|}u_*)_v$ of a single cycle $u_*$ given by (7) at the zero vertex.

## 5. Evaluating a single corner

On $C$ the system $E$ gives an evaluation into $K(F)$ by §4, followed by the map to $D_2(F)$. On $C_+$ it has the nullhomotopy of §3. To be precise, at a cube evaluate on the restriction to $U_\sigma$ at its centre. Along a flag the maps, after restricting larger endpoint rectangles to the smallest one in the flag, are joined by transport over the barycentric simplex. These isomorphisms compose by flatness on its triangles. The resulting coherent map on the diagram induces the displayed evaluation on the simplicial replacement. Equivalently, on each flag the map uses evaluation on the initial rectangle times the parameter simplex of its transported systems. On $C_+$ the factorization to $P(F)$ in §3 is compatible with exactly these inclusions and isomorphisms. Composing with the cofiber homotopy gives the assertion.

Together the evaluation and nullhomotopy give a map out of the cofiber, represented by $C/C_+$. On $C_v$ it depends just on $E_v$. Indeed restrict to all cubes containing $v$. Pull back $E_v$ to each endpoint subcomplex there and identify with the system at the centre by transport from $v$ inside the cube. For nested faces these identifications agree over the barycentric simplex, since all the paths from $v$ are homotopic in the initial cube. The same holds for the nullhomotopy on the positive-dimensional part by its naturality. The quotient for this restricted category is precisely $C_v$. Thus one can compute the map on $C_v$ by composing **all** the endpoint inclusions with $U_v=W_N$ and using $E_v$ there.

This last description makes sense with any system $V$ on $W_N$. Apply it to $u_*$ and project by (4). This defines $B_F(V)$. Restriction of exact categories and the natural maps of §3 give the construction on $R_F(W_N)$ with an extra suspension by $n$ after inserting $u_*$. In particular the value on $\pi_0$ is additive on exact sequences. Naturality under algebraically closed extensions follows since the equivalence used in (5) is the exterior product itself. Evaluation on the image of $u$ in $C/C_+$ now gives (2). There is no need to choose compatible extensions of a single $V$ to any full middle cube.

## 6. Changing an entire direction

We verify invariance when the $d$ arrows are fixed. Interpolate the $a$ arrows linearly with parameter $x$. All equations (1) persist. Work over the field $F(x)$ and over the local rings of the affine line at the two ends. Denote any of these rings or the residue field by $A$. We will carry out §5 over these rings with the second direction constant. There is no assumption that the first direction splits over the parameter field.

For a nonempty $T$ use the two fixed $G_T$ systems, one at each first bit. Let $R_T$ be the image of the group algebra over $F$ of $\pi_1(G_T,0)$ on the direct sum of their fibres at zero. It is finite-dimensional, and for $T'\subset T$ there is an inclusion $R_{T'}\subset R_T$ on these same spaces. A system on the rectangle in our family is a finite projective $A$-module with commuting actions of $\pi_1(G_S,0)$ and $A\otimes_F R_T$, in the description by the fibre at $(0,0)$. Write $\mathcal H_A(S,T)$ for this exact category. All restrictions in our rectangular diagram exist in these categories.

There is an exterior product equivalence
$$
 K(\mathcal R_A(G_S))\otimes_{K(F)}K(R_T\text{-}\mathrm{mod}_{\mathrm{fin}})
              \ \xrightarrow{\sim}\ K(\mathcal H_A(S,T)).           \tag{8}
$$
In the second factor take all finite-dimensional left $R_T$-modules, not just projectives. To prove (8) temporarily allow all finite $A$-modules in the first factor and the target, with their indicated actions. This gives abelian categories. Filter by powers of the radical of $R_T$. Dévissage reduces the target to modules for its semisimple quotient with the remaining actions. That quotient is a product of matrix algebras over $F$. Thus the answer is one copy of the first factor for each simple $R_T$-module, with equivalences given by tensoring with those simples. This is exactly (8) with finite $A$-modules.

**Resolution over the DVR.** Here is why the finite projective version gives the same answer. The assertion is immediate for fields. For a DVR write $R=A\otimes_F R_T$. Any finite $R$-module $M$ with the commuting free group action admits a surjection from $R^b$ for some finite $b$. Each automorphism of $M$ lifts through this surjection to an automorphism of $R^b$. Indeed the radical of $R$ is the sum of the maximal ideal times $R$ and the scalar extension of the radical of $R_T$. The first ideal is contained in the radical by Nakayama applied to finite modules over the local base, the second is nilpotent, and the quotient is semisimple. On reduction modulo the radical lift the automorphism by choosing a complement to the kernel and acting by the identity on the kernel. First lift the prescribed map to $M$ by projectivity. Adjust that lift to have the prescribed reduction by adding a map to the kernel. This is possible because the kernel of the original surjection maps onto the kernel of the reduced one by right exactness. The adjusted endomorphism is surjective by Nakayama and invertible since $R^b$ is finite free over $A$.

The group of the graph is free, so its generators lift independently. The kernel is finite free over $A$ as a submodule of a finite free module. This is a resolution of length at most one by objects of the stated exact category. The category is closed under extensions and kernels of surjections between its objects. Apply [the resolution theorem, Weibel V.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf#page=19). The first factor is handled by taking $R_T=F$. This proves (8).

Use the first positive evaluation over $A$ and the second over $F$. By extension of scalars and balancing they land together in
$$
                       I(A)\otimes_{K(A)} I(A).
$$
Precomposition by (8) identifies their product with evaluation on the rectangle, compatibly with all restriction maps. Both sides of (8) as **originally stated** admit the exact functors of base change, including reduction to the residue field. The temporary enlargement to finite modules is only used to prove an equivalence. There is no assertion of exact reduction on the enlarged category. After base change to an algebraically closed field the homotopy obtained here agrees with §3. To check this, precompose by (8) and use the same exterior product and the same positive evaluation on both sides. This also proves agreement on the diagrams.

Now §5 and (4) give classes over the two local rings restricting to one generic class. The generic class is constant by one-variable localization under (L), and restriction to the fraction field is injective for both local rings. Reduction at the two ends gives equality. This proves invariance under the replacement. For the other direction change the roles of the constant and varying factors, retaining the order of the two cycles in the multiplication. The proof of the theorem is complete.

## 7. A difference of lists

In the second direction keep the two lists $D=(d_j)$ and $D'=(d'_j)$ of invertible maps between a pair of vector spaces. A system on $W_N$ is exactly two such lists together with an isomorphism between them after each deletion, chosen separately. By §6 the value does not depend on these choices.

If $D$ and $D'$ are isomorphic even before deletion, use the same isomorphism at every position. After choosing bases all $a$ arrows are identities. Change both second-direction lists to identities by §6. The trivial system has value zero. For instance its evaluation factors through the constant systems from the algebraic closure of the prime field and that target is zero. This also shows that $B_F$ changes sign on interchanging the lists. Indeed take the direct sum of the two pairs in opposite orders.

Let $V_N$ be the rational **split** Grothendieck group of $N$-arrow lists. The operation is direct sum and the equivalences are isomorphisms of lists. Its basis consists of the indecomposable isomorphism classes by Krull–Schmidt. Put
$$
               H_N=\bigcap_{i=1}^{N}\ker(\partial_i:V_N\to V_{N-1}),
$$
where $\partial_i$ deletes the $i$th arrow. Then
$$
                      B_F(E)=b_F([D]-[D'])
                                                                    \tag{9}
$$
for a linear map $b_F:H_N\to K_n^{(q)}(F)$. Indeed clear denominators and collect the positive and negative lists by direct sum. Equality after each deletion is actual isomorphism by cancellation of finite-dimensional modules, since the total image algebra on any two representations and stabilizing summands is finite-dimensional. Conversely any relation among such differences gives, after reversing pairs for negative signs, a pair with globally isomorphic lists. Its value vanishes as just proved. The analogous description works in the other direction.

In (9) no object in $V_N$ has to carry actions of two commuting groups. After identifying the source and target by one arrow the objects are arbitrary systems for a free group of rank $N-1$. There is still a simultaneous kernel over all $N$ deletions, including the one used for this identification.

## 8. Alternating boundaries, symmetry and tensoring

Permuting the ground set acts by the sign on $B_F$, by (7). Indeed sorting either extreme pair multiplies its edge difference by the same sign as the change of order in the permutation. Denote the signed averaging operator on $V_m$ by $\mathrm{Alt}_m$ and put $V_m^-=\mathrm{Alt}_m V_m$ here. On these groups take the usual alternating deletion $\partial$ starting with positive sign. For an alternating vector all the signed deletions are equal, so $\ker\partial=V_m^-\cap H_m$. The identity
$$
          \partial\,\mathrm{Alt}_{m+1}=\mathrm{Alt}_m\,\partial
$$
follows by counting the possible positions of the omitted letter.

**Boundary calculation.** We have
$$
       b_F\big(\partial V_{N+1}^-\big)=0,\qquad
       b_F(z)=b_F(\mathrm{Alt}_N z)\quad(z\in H_N).                 \tag{10}
$$
Only the first assertion requires work. Take an arbitrary $(N+1)$-list and all its permutations, then drop the last slot each time. Form $D$ by direct sum for even permutations and $D'$ for odd. The difference is a nonzero scalar multiple of the alternating boundary as an operator, including the case of zero output. To match after deletion of position $i$ swap that position with the dropped slot. The isomorphisms are the same block permutations at the source and target of the arrows, since every retained matrix is literally the same. Hence the first-direction lists agree globally. We may replace all second-direction arrows by identities by §6, giving zero as in §7. This proves (10).

Thus the single-corner question is vanishing of the specific map
$$
 \overline b_F:
    H_n\big(V_{\bullet+1}^-,\partial\big)\longrightarrow K_n^{(q)}(F).
                                                                    \tag{11}
$$
In fact (11) is onto. Stable rational primitives give the whole $K$-group and [the Tomei realization and pushdown](LINEAR-LAYERS.md#3-a-fixed-source-for-the-rank-question) span the required projection by closed evaluations. Equations (2), (9) and (10) place every such evaluation in its image. This proves equivalence under (L), including the universal single-corner version of the test. The complex on the left has no $q$ parameter. Vanishing of its whole homology is not asserted.

There are two additional identities. Let $A,A'$ denote the first-direction lists on the $d$-bit sides zero and one. Then
$$
                 b_F([A]-[A'])=(-1)^n b_F([D]-[D']).               \tag{12}
$$
Exchanging the endpoints in $W_N$ exchanges factors of rectangles and complements the labels in the middle flags, reversing their ranks. This switches the two positive factors of (3) by its symmetry over $K$. Since multiplication is commutative the induced operation on the weight in (4) is the identity. More explicitly the map of cofibers uses the symmetry and the multiplicative homotopy, and is the identity on the incoming $K$ term. On (7) the changes of sign are reversal of all $N$ letters, reversal of the $t$ middle ranks as a permutation of the deletion indices, and transposition of the two one-cycles. Re-sorting the two end pairs contributes two more reversals, hence no change. The sign is
$$
              (-1)^{N(N-1)/2+t(t-1)/2+1}=(-1)^n .
$$
This gives (12). The two choices of orientation for the links have not been identified by dropping the minus sign from swapping degree-one chains.

For any $N$-list $L$ of rank $r$ form the pointwise tensor operation $z\mapsto L\otimes z$ on $V_N$. It preserves $H_N$, and
$$
                       b_F(L\otimes z)=r\, b_F(z).                  \tag{13}
$$
For $z=[D]-[D']$ tensor both second-direction lists with $L$ and take $r$ copies of the first-direction one. The arrows still satisfy (1). Replace the matrices of $L$ by identities using §6. This gives exactly the asserted multiple. The proof does not impose any relations among the matrices of $L$.

Equations (10)–(13) concern split classes. In particular (13) kills multiplication of a deletion cycle by a rank-zero virtual list. It does not show that all cycles, including those from representations with dense image, are such products.

## 9. There is only one corner homology class

We compute $H_*(C_v)$ for every $N\ge5$. There is one copy of $\mathbb Q$ in degree $N-1=n$ and zero otherwise.

Work first with the chains of positive cubes incident to $v$, omitting the internal shift by two. They are the simplicial replacement over nonempty flags of subset labels of sizes $2,\ldots,N-2$, ordered by deleting labels. Send a flag to the pair $(S,T)$ consisting of its least label and the complement of its greatest. The pairs are ordered by inclusion in both components. The map is final for homotopy colimits onto the poset of disjoint pairs of sizes at least two. Indeed the overcategory for $(S,T)$ is the poset of nonempty flags in the interval $[S,T^c]$, with arrows deleting entries. Its nerve is the subdivision of an order complex with a least element, hence contractible. Equivalently, to check this change of index resolve a diagram by sums of the free diagrams on single objects. On such a free diagram the comparison of simplicial replacements just augments the chains of this overcategory. We may enlarge the target poset to all disjoint nonempty pairs, since the coefficient $L_S\otimes L_T$ is zero when either size is one, and a chain of inclusions beginning at two sizes at least two stays there.

On the enlarged poset resolve the coefficient by the pointwise exact sequence
$$
 0\longrightarrow L_S\otimes L_T\longrightarrow \mathbb Q[S\times T]
    \longrightarrow \mathbb Q[S]\oplus\mathbb Q[T]
    \longrightarrow\mathbb Q\longrightarrow0 .
$$
Use the two row and column sums and then the difference of the two totals. After simplicial replacement, the middle two terms have homology only in degree zero, with the respective bases the $N(N-1)$ off-diagonal pairs and the $2N$ vertex labels. This follows by splitting by basis elements. For a pair its support poset has an initial object. For a single letter in $S$ shrink $S$ to that letter and then enlarge $T$ to its complement. The two comparisons contract the support, and the other side is identical.

The replacement of the final constant term has the homology of $S^{N-2}$. The poset is the nonempty cell poset of pairs of probability vectors of disjoint support, with cells products of simplices. Taking their difference is a homeomorphism onto the norm-two sphere for the $\ell^1$ norm in the hyperplane of coordinate sum zero. Its inverse takes positive and negative parts. In degree zero the map of the two vertex spaces to the constants is the difference of totals. The image of the pair space is its kernel since the bipartite graph on off-diagonal pairs is connected. The kernel on that pair space is $Z_2(W_N)$, the matrices with all row and column sums zero. Its dimension is $N(N-1)-2N+1$.

Two long exact sequences now give the homology of the initial coefficient system. It is $Z_2(W_N)$ in degree zero and $\mathbb Q$ in degree $N-4$. The degree-zero identification is induced by the actual inclusions of square cycles. The relative chains $C_v$ are the cone of this augmentation, with the internal shift by two restored. Indeed append the terminal vertex of the flag, with the sign of the deleted last entry. This proves the assertion. The nonzero cycle (7) spans the top since no higher chains occur.

## 10. A finite check with both full lists distinct

Run the following checks after [building alpha.11](ALPHA11.md). The second command takes a fresh destination.

```sh
python -X utf8 -IB roadmap/corners.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/corners.py --engine ../RE2-alpha11 --out ../alpha11-corners --solver PATH_TO_SOLVER --lean PATH_TO_LEAN_4_37_1
(cd lean && lake build BeilinsonSoule.CornerPanels)
```

The [script](corners.py) checks (7) at every corner for $N=5,6$. It builds the relative chains using the actual square coordinates of each target. RE2 gives the following ranks in order from degree two upwards. The last column counts the nonzero coordinates after flipping one coefficient in the top cycle.

| $N$ | Chain dimensions | Ranks into preceding degrees | Corrupt boundary |
|---:|---|---|---:|
| 5 | 11, 70, 60 | 11, 59 | 8 |
| 6 | 19, 680, 1740, 1080 | 19, 661, 1079 | 12 |

For the example use $N=5$ with bit indices $0,\ldots,4$. At vertex $(u,v)$ of $W_5$ use basis $(x,y)$ of pairs of five-bit strings of parities $u,v$. The first arrow $i$ flips bit $i$ of $x$ and has multiplier $q_i^{y_i}$. The second arrow $j$ flips bit $j$ of $y$ and has multiplier $p_j^{x_j}$. Use
$$
         p=(2,3,5,7,11),\qquad q=(13,17,19,23,29).
$$
All off-diagonal squares commute, whereas all excluded diagonal ones fail on each basis vector. The script tests the two orders from every parity, giving $20480$ equalities and $5120$ excluded failures. The full lists differ in both directions. For example on the second-direction graph the product of $(D_4^{-1}D_i)^2$ for $0\le i<4$ has eigenvalue
$$
                \lambda_x=p_4^{-8x_4}\prod_{i<4}p_i^{2x_i}
$$
on the entire 16-dimensional block indexed by $x$. These 32 numbers are distinct over the two lists. The trace difference is $16(1-p_4^{-8})\prod_{i<4}(1-p_i^2)\ne0$. The calculation for the other direction uses $q$. Thus equality fails even on composition factors. Yet the value is zero. Change all first-direction multipliers to one, then all the second ones to one, and use (1) and §6. The remaining system is over constants.

For the W69 check, group the blocks on each side by the first two bits of the indexing string. Each group has dimension 64. Use two binary levels of direct sums to express the two totals. The traces of powers zero through seven of the displayed word on these eight groups have rank eight, verified separately for $p$ and $q$. The full named presentation keeps all eight groups. At deletion $i$ the block isomorphism flips bit $i$ of its index, hence the four groups on the other side are identified by the induced permutation. There are three different induced permutations for the five deletions. The formal comparisons reject equality in the full presentation, accept it for dimensions alone and accept it in all three reduced presentations. Changing the left coefficient on a total makes each replay fail. The [Lean file](../lean/BeilinsonSoule/CornerPanels.lean) contains these five finite decisions from the solver. The identification of the groups uses the explicit matrices above. None of the five decisions computes higher $K$-theory.
