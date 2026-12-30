# Detection by semisimple lists and a single trace equation

29 December 2026 · Research proof for review · [Square complex](TWO-DIRECTIONS.md) · [Bar formulation](LINEAR-LAYERS.md#5-a-support-bound-equivalent-to-the-full-target)

There is a direct test on a bar input which does not use a manifold, a cover or a rank for stabilization. The intermediate group uses **all short exact sequences** of finite-dimensional representations. In characteristic zero even the coefficient comparison is just equality of two functions on words. The missing assertion is the existence of a finite primitive in that class of functions.

## 1. The test

Write $F$ for an algebraically closed field, $P_s$ for the free group on $x_1,\ldots,x_s$ and
$$
          V_s(F)=K_0(\mathrm{Rep}_{F,\mathrm{fin}}(P_s))_{\mathbb Q}.
$$
The exact category is abelian. Thus $V_s$ has basis the isomorphism classes of simple representations. A tuple of $s$ invertible matrices of common size specifies a class. A block triangular tuple has the class of its diagonal blocks, even when it does not split. The maps of the simplicial vector space $V_\bullet$ are those of the inhomogeneous group bar construction. The faces drop the first or the last matrix or multiply two consecutive ones in the indicated order. Degeneracies insert the identity. Use the alternating sum of faces starting at sign $+$. Equivalently use $s+1$ parallel invertible arrows up to change of basis at their two vertices, taking successive ratios. The distinction between split and exact classes is material.

On these groups $\psi^k$ denotes the Adams operation of the representation ring, given by the Newton polynomial in exterior powers. It is additive and commutes with the faces and degeneracies. For $n\ge 2q\ge4$ let $c_1,\ldots,c_n$ be the unique rational numbers such that
$$
             \sum_{k=1}^n c_k k^j=[j=q]\qquad (1\le j\le n).
$$
For a rational $n$-cycle $z=\sum_\alpha t_\alpha [g_{\alpha1}|\cdots|g_{\alpha n}]$ in any $\mathrm{GL}_r(F)$ put
$$
   Z_q(z)=\sum_{\alpha,k} t_\alpha c_k\,
                  \psi^k[(g_{\alpha1},\ldots,g_{\alpha n})]\in V_n. \tag{1}
$$
Work modulo degeneracies on both sides. One can instead start with ordinary unnormalized cycles and use unnormalized chains throughout.

**Theorem.** Assume (L) of [TWO-DIRECTIONS](TWO-DIRECTIONS.md#1-the-square-complex), the strong vanishing in lower positive weights over fields of this characteristic. Then
$$
    v(z)=0\ \ \Longleftrightarrow\ \
                  Z_q(z)\in\partial V_{n+1},                         \tag{2}
$$
where $v(z)$ is the weight-$q$ part of the stabilized primitive projection of $z$. In the normalized convention the right side is equality in the normalized quotient. In particular for $q=2$ the test is unconditional. The test on every input in rank $n$ over every algebraically closed field suffices at the first weight of failure. Indeed use [stability and injection along field extensions](LINEAR-LAYERS.md#5-a-support-bound-equivalent-to-the-full-target).

The direction from right to left is the main point. Forgetting extensions and retaining only the composition factors of a tuple could a priori kill the class being sought.

## 2. A comparison from the free groups

Let $\mathcal G$ be the small category of the groups $P_s$, including $P_0$, and **all** homomorphisms between them. The category of finite-dimensional representations gives a contravariant diagram of rational connective spectra
$$
                  R(P)=K(\mathrm{Rep}_{F,\mathrm{fin}}(P)).
$$
The diagram is linear over $K=K(F)_{\mathbb Q}$ via tensor with constant vector spaces. Write $I$ for the fibre of the rank augmentation $K\to\mathbb Q$, where $\mathbb Q$ denotes the Eilenberg–Mac Lane spectrum. By the same dévissage as in [the rectangle calculation](TWO-DIRECTIONS.md#3-evaluation-on-rectangular-pieces),
$$
              R(P)\otimes_K\mathbb Q \simeq H V(P).                 \tag{3}
$$
Here $V(P)=\pi_0 R(P)$. Objectwise $R(P)$ is free over $K$ on the simples. After base change only degree zero survives. The equivalence (3) is natural by degree-zero truncation, even for restrictions that do not send simples to simples.

Let $B(P)$ be reduced rational chains of the classifying space of $P$. The evaluation by the forgetful functor with its tautological $P$-action gives a $K$-linear pairing
$$
                    R(P)\otimes_{\mathbb Q} B(P)\longrightarrow I .
$$
Indeed the classifying map uses each automorphism of the fibre functor supplied by a group element, multiplicatively along paths. Reduce at the base point of the classifying space. The lift to $I$ is canonical since the source is 1-connective. Restriction along any group homomorphism on the first input agrees with its induced map on the second. These compatibilities are coherent by functoriality of the forgetful functors and their actions. Equivalently this is evaluation (5) of [CIRCLE-CUT §3](CIRCLE-CUT.md#3-closing-a-circle) on the one-object groupoids.

Extend scalars along $K\to\mathbb Q$. This yields a map
$$
              V\otimes^{\mathbb L}_{\mathcal G}B
                   \longrightarrow J:=I\otimes_K\mathbb Q.           \tag{4}
$$
The left side is a derived coend, the homotopy version of tensoring a right and a left module over the category. It can be formed by the two-sided bar over composable strings of homomorphisms. On such strings use the composite on the group variable and evaluation above. In particular the construction does not choose bases of simples on the arrows of $\mathcal G$.

Here is an explicit computation of the source. In degree $s\ge1$ reduced unnormalized bar chains of a group $P$ use
$$
              \mathbb Q[P^s]=\mathbb Q[\mathrm{Hom}(P_s,P)].
$$
This is a projective left module by evaluation at $P_s$. Its differential is the bar differential, with zero map out of degree one. The resulting bounded-below complex computes $B$ naturally, so it computes the derived tensor by ordinary tensoring. In each degree the evaluation isomorphism gives $V(P_s)$. The differential is exactly the one of §1. The same description holds after removing the degenerate summand. In positive degrees the unreduced simplicial complex agrees on homology, since the two faces to degree zero coincide. We obtain maps
$$
                         H_n(V_\bullet)\longrightarrow\pi_n J
                         \qquad(n>0).                               \tag{5}
$$

## 3. Evaluation on a representation of an arbitrary group

For a discrete group $G$ use the right module
$$
                 Y_G(P)=\mathbb Q[\mathrm{Hom}(P,G)].
$$
Tensoring against the projective complex just described yields the reduced bar complex of $G$. A representation $\rho:G\to\mathrm{GL}_r(F)$ induces a natural map $Y_G\to V$ by restricting $\rho$ to each test group. It has a specified lift before base change. Send the generator for $f:P\to G$ to the actual object $\rho f$ in the $K$-theory space of representations. More precisely this specifies a map $K\otimes_{\mathbb Q}Y_G(P)\to R(P)$ of $K$-modules. It is natural since the fibre space is fixed and only its action is precomposed. Its reduction by (3) is the stated map to $V$.

The composite of this right-module map with (4), evaluated on reduced chains of $G$, is
$$
           \widetilde C_*(BG)\xrightarrow{\mathrm{ev}_\rho} I
                              \longrightarrow J .                   \tag{6}
$$
In fact before scalar extension the evaluation for $f$ is the classifying map of $\rho$ composed with $Bf$. Thus the map on the two-sided bar first evaluates the test simplices in $G$. This comparison with the reduced bar complex of $G$ is its ordinary evaluation isomorphism in the projective calculation of §2. Explicitly a tuple in $P$ paired with $f$ becomes the tuple of its $f$ images. This verifies (6) on the derived tensor, not just on the homology in one free group. The distinction matters since a free group itself has no higher rational homology.

The fibre sequence
$$
             I\otimes_K I\longrightarrow I\longrightarrow J
$$
comes from tensoring the rank sequence by $I$. By [the degree estimate](TWO-DIRECTIONS.md#2-a-quotient-for-products), under (L) the weight-$q$ part of $K_n(F)$ injects into $\pi_n J$. In fact it maps isomorphically to the corresponding generalized eigenspace. The only possible contributions of weight $q$ to the first term have at least two positive factors. With $s$ interior bar factors the degree bound is $s+2q-(s+2)=2q-2$.

## 4. A stable injection, and proof of (2)

The rule on tuples in the standard representation gives maps
$$
             j_r:H_n(\mathrm{GL}_r(F);\mathbb Q)\to H_n(V_\bullet).
$$
They agree under stabilization in positive degree. A trivial summand contributes a constant simplicial map. Moreover $j$ on stable homology kills all positive direct-sum products. For the block sum of two representations the map of chain complexes to $V_\bullet$ is the sum of the maps through the two projections. Both projections kill a cross product of positive-degree classes.

By the rational Hurewicz description in [EXTERIOR-MAPS §1](EXTERIOR-MAPS.md#1-removing-products-before-testing-a-weight) this gives a map $j:K_n(F)_{\mathbb Q}\to H_n(V_\bullet)$ applied to the primitive projection. Its composite with (5) is precisely $K_n(F)_{\mathbb Q}\to\pi_n J$ by (6). In particular $j$ is injective on the required weight under (L).

On this stable primitive input $j$ commutes with the Adams operations. To see the point concerning fixed rank, use on $\mathrm{GL}_r$ the finite virtual representation given by the $k$th Newton polynomial of the exterior powers of the standard representation. Applying $j$ to its signed homology maps gives exactly $\psi^k$ applied to $j_r$ at chain level. The stable primitive projection of those maps is the action of $\psi^k$ on the primitive. Indeed these virtual representations restrict the operation on the plus construction, up to a constant rank term, by [Weibel IV §5, pp. 48–49](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.IV.pdf#page=48). A based map acts on a Hurewicz primitive by the induced map on homotopy. One can first remove all products by block-sum interpolation as in [EXTERIOR-MAPS §1](EXTERIOR-MAPS.md#1-removing-products-before-testing-a-weight), since $j$ already kills them. Positive $K_n$ of a field has weights only in the range $1,\ldots,n$.

It follows that the class of (1) is $j(v(z))$. This proves both implications of (2). In particular the left side of (2) is tested without any block-sum multiplier in the list complex. The weight projection remains.

## 5. Characteristic zero

For an algebraically closed characteristic-zero field let $\mathscr X_s$ be the space of **finite** $F$-linear combinations of traces of finite-dimensional representations of $P_s$. This is $F\otimes_{\mathbb Q}V_s$. Indeed traces are additive on extensions. To see linear independence for finitely many distinct simple representations take the image of the group algebra on their direct sum. This is a finite-dimensional algebra acting faithfully and semisimply. Its simple blocks are the full matrix algebras for the distinct simples. Evaluating a linear combination of traces on a matrix unit with a single diagonal entry proves independence, since the algebra is spanned by the group images.

Define $d_i:P_n\to P_{n+1}$ for $0\le i\le n+1$ by the tuple of words obtained from $(x_1,\ldots,x_{n+1})$ by dropping the first entry, multiplying positions $i,i+1$ for an interior face, or dropping the last entry. For an **unnormalized** bar cycle the resulting test is one equation on all $w\in P_n$,
$$
  \sum_{i=0}^{n+1}(-1)^i h(d_i w)
      =\sum_{\alpha,k}t_\alpha c_k
        \operatorname{tr}\big(w(g_{\alpha1},\ldots,g_{\alpha n})^k\big),
                   \qquad h\in\mathscr X_{n+1}.                     \tag{7}
$$
Use the Newton identity on eigenvalues. The test allows coefficients in $F$ on the left because field extension on rational vector spaces reflects membership in the image. For normalized cycles first choose an unnormalized cycle lift by simplicial normalization, or impose the identity modulo degenerate characters. A lift is needed when the given representative has degenerate terms in its boundary.

In degree four and weight two the coefficients in order are
$$
                  -13/3,\quad 19/4,\quad -7/3,\quad 11/24 .
$$
They can be checked by the four moment equations of §1. A proposed $h$ in (7) can be checked on finitely many words. Take the block sum of all representations on the two sides, expanding the Newton polynomials by tensor and exterior powers, and pull the proposed representations back along the $d_i$. For total size $b$ the increasing spans of word matrices of lengths at most $l$ stabilize by $l=b^2-1$. They start in dimension one and equality at consecutive lengths implies closure under multiplication by every letter and inverse. Test the linear functional given by the signed combination of block traces on a basis of that span. The bound depends on the proposed primitive. The search for $h$ itself remains unbounded.

This criterion uses traces of arbitrary words and simultaneous composition factors. Scalar traces of the letters separately would lose data. Ordinary traces over fields of positive characteristic do not provide the rational linear independence used here. Equation (2) still uses rational representation classes there.
