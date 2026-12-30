# Cutting the Tomei source at a circle factor

29 December 2026 · Research proof for review · [Fixed source](LINEAR-LAYERS.md#3-a-fixed-source-for-the-rank-question) · [Selector](EXTERIOR-MAPS.md)

Fix a characteristic. Let $n\ge 2q\ge4$. For fields in this characteristic assume
$$
      K_d^{(q-1)}(L)_{\mathbb Q}=0\quad(d\ge n-2).                    \tag{L}
$$
This is available at a first failing weight and is unconditional for $q=2$. All spectra, homology and Grothendieck groups below are rational. Write $K$ for connective algebraic $K$-theory. The value of a closed flat system on an $n$-cycle is evaluation in $K_n$, followed by projection to weight $q$. On the stable group homology description this first takes the primitive for direct sum.

## 1. Statement

Use the dual cubes of the Tomei manifold $M_n$. Its vertices are the bit strings of length $n$. An edge labelled by a proper nonempty subset of $[n+1]$ changes the bit in the position given by the size of that subset. Chains of nested labels give the cubes, one cube for fixed remaining bits. Attach all cubes of the indicated kinds, including parallel edges. A local system means a flat labelling by invertible matrices of common finite size. It is enough to impose the square relations. In this note the coefficient field $F$ for systems is algebraically closed.

Delete the whole direction of size two and take just one of the resulting copies, denoted by $X$. For each two-set $J$ in the ground set, let $Y_J$ use the labels strictly comparable to $J$ in $X$. It contains every vertex. There is a specified product
$$
              Y_J=M_1\times M_{n-2}=S^1\times M_{n-2}.
$$
The first factor has the two singleton edges in $J$. Above $J$ use the labels with $J$ removed. Orient the product cycle $b_J$ by the sign of the permutation formed by listing first the two elements of $J$ in increasing order and then the complement in increasing order, times the usual flag signs in each factor. Use bit axes in increasing order. The sum of the $b_J$ in $X$ is zero as a cellular chain. Indeed for any maximal chain in $X$ there are just two completions, with opposite signs.

**Theorem.** There is an additive function $A_F$ on **all** finite flat systems on $X$ with values in $K_n^{(q)}(F)$. It is invariant under isomorphism, additive in short exact sequences, natural for extensions of algebraically closed fields, and constant along rational families defined at the two points in question. In particular any allowed replacement of one direction in $X$ preserves it, with no extension problem in the deleted direction.

For a flat system $E$ on $M_n$ let $E_0,E_1$ be the two restrictions to $X$. Then
$$
                v(E,[M_n])=A_F(E_0)-A_F(E_1).                      \tag{1}
$$
We order the circle axis before the size-two interval in the orientation of $M_n$. This fixes the displayed sign.

Here is the resulting test, still open. Take any $E_0,E_1$ on $X$ with
$$
                     E_0|_{Y_J}\simeq E_1|_{Y_J}\quad\text{for all }J.
                                                                    \tag{2}
$$
Prove equality of the two values. The isomorphisms in (2) need not agree on the intersections. A choice for each $J$ gives exactly a system on the full cubes. By [universal realization](LINEAR-LAYERS.md#3-a-fixed-source-for-the-rank-question), this test in all ranks over all algebraically closed fields is **equivalent** to vanishing in this degree and weight, under (L). A sufficient stronger test is to prove $A_F=0$. One may also work with the kernel of restriction on Grothendieck groups. There a zero difference of restrictions need only match composition factors, a weaker hypothesis than (2).

The proof must assign a value to a single side. Independence of the choice of the isomorphisms between **two** sides only gives a function of admissible pairs. It would not allow varying one side through systems which no longer satisfy (2). The key point is the way we close a circle factor, including when its eigenvalues coalesce.

## 2. A natural quotient with the same weight

For a field or a regular local ring used below form the rational spectrum
$$
    D(A)=\operatorname{cofib}\left(
     \bigoplus_{\lambda\in A^\times}\Sigma K(A)
       \xrightarrow{\ \mu\ } K(A)\right),\qquad
          \mu_\lambda(v)=[\lambda]\,v.                              \tag{3}
$$
The summands are separately labelled even when the unit has finite order. They are sent along the map of units under change of rings, adding when their images coincide. Use the actual loop of the automorphism $\lambda$ of the free rank-one module to represent the shifted multiplication. Equivalently evaluate the class of the universal Laurent variable at each unit. By the definition of the cofiber there is a specified contraction of the composite of $\mu$ with the quotient map.

Give $D$ an operation $T$ using $\psi^2$ on the target of (3) and $2\psi^2$ on every source summand. We give details of the naturality needed here. On regular noetherian affine rings the equivalence with homotopy $K$-theory and the multiplicative Adams operation on it give a natural multiplicative operation, inducing the ordinary Adams operation on groups. See [Elmanto–Morrow, Appendix B.1, through (B.1)](https://arxiv.org/pdf/2309.08463#page=77), including the comparison there, and [Cisinski–Déglise, 14.1.1 and 14.2.19](https://cisinski.app.uni-regensburg.de/DM.pdf#page=386). Take connective covers. The natural homotopy needed to commute the square defining $T$ can be chosen once. At the Laurent ring of the prime field the two loops $\psi^2[t]$ and $2[t]$ have the same $K_1$ class, so choose a path between them in the loop space. Restrict it by $t\mapsto\lambda$ and use multiplicativity. This gives a map of cofibers natural in all the rings in the fixed characteristic. Fix this choice throughout.

There is a natural retraction in degree $n$
$$
            p_A:\ \pi_n D(A)\longrightarrow K_n^{(q)}(A),             \tag{4}
$$
whose composite with $K_n(A)\to\pi_nD(A)$ is the weight projector. Indeed the adjacent terms in the exact sequence are
$$
 \bigoplus_{\lambda}K_{n-1}(A)\longrightarrow K_n(A)
 \longrightarrow\pi_n D(A)
 \longrightarrow\bigoplus_{\lambda}K_{n-2}(A)
 \longrightarrow K_{n-1}(A).
$$
The two direct sums have no eigenvalue $2^q$ under the indicated operation, by (L). For the local rings here this follows by injection into their fraction fields. Indeed they are local rings at closed points of smooth curves over algebraically closed fields. Write $F$ for the coefficient and residue field. In [localization](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf#page=42) the pushforward from $K(F)$ is zero. Every residue vector space lifts by tensoring with the local ring and multiplication by a uniformizer gives a functorial two-term resolution by two copies of that lift. Apply additivity. For fields the rational weight decomposition is finite in each fixed degree. Thus $\pi_nD$ is killed by a split polynomial, allowing repeated factors, by the exact sequence. Its generalized $2^q$ part comes isomorphically from $K_n^{(q)}(A)$ and projection to this part gives (4). In particular we need neither vanishing in weight $q$ nor semisimplicity of $T$ on the other parts of $\pi_nD$. Naturality holds also for the specialization maps of these local rings.

## 3. Closing a circle

Here is a version that works for an arbitrary finite complex $Z$ and an $(n-2)$-cycle $z$ on it. Let $\mathcal R_A(Z)$ be the exact category of locally constant systems of finite projective $A$-modules, with fibrewise exact sequences. There is a natural evaluation
$$
     K(\mathcal R_A(Z))\otimes C_*(Z;\mathbb Q)\longrightarrow K(A). \tag{5}
$$
In rational spectra we identify chains with the rationalized suspension spectrum with disjoint base point. To construct (5), take the fibre exact functor for each point and the natural isomorphism of fibre functors for each path in the fundamental groupoid. The functorial map from $Z$ to the classifying space of that groupoid gives (5) by adjunction. Evaluation at an individual system gives its classifying map followed by group completion. Substituting a cycle of degree $d$ gives a map with source suspended $d$ times. The construction respects exterior tensor products by functoriality of the $K$-theory pairing on biexact functors. One can use the spaces of the connective spectra throughout and then rationalize. We keep the paths of maps, since a nullhomotopy of a boundary will be part of the construction.

For a field let $\mathcal B$ be the full category of systems on $S^1\times Z$ whose circle operator $g$ splits over the field, allowing repeated roots and Jordan blocks. This is abelian, closed under subquotients and extensions. The exact functor
$$
      \bigoplus_{\lambda\in F^\times}\mathcal R_F(Z)
          \longrightarrow \mathcal B
$$
takes the direct sum with $g$ equal to the respective scalar on each summand. It induces a $K$-equivalence by [dévissage, Weibel V.4.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf#page=32). Its image is the full subcategory with diagonalizable $g$, closed under subobjects and quotients. The filtration is given by generalized eigenspaces and the kernels of successive powers of $g-\lambda$ on them. All are invariant for the other factor.

On the $\lambda$ summand the evaluation on $[S^1]\times z$ is evaluation on $z$ followed by multiplication by $[\lambda]$. Indeed the system is the exterior product of the rank-one circle system with the $Z$ system, and the reduced oriented circle evaluates to the automorphism class. Include the suspension sign by putting the circle first. After passage to $D(F)$ this map has the specified contraction from (3).

We therefore have a nullhomotopy on **the whole category** $\mathcal B$ for evaluation in $D(F)$ on $[S^1]\times z$. More precisely, require its restriction to the displayed direct sum to be the indicated one with the tensor product identification. Precomposition by an equivalence is an equivalence of mapping spaces, hence also of path spaces with fixed endpoints. The extension with this identification is unique up to contractible choice. In particular it respects isomorphisms, paths in $K$-theory and changes of splitting field. We use this nullhomotopy for each circle with a fixed oriented parametrization. The sign of a negative multiple of a product cycle multiplies the homotopy as well.

**Specialization through collisions.** Let $A$ be one of the local rings of §2. Suppose a system over $A$ has split circle polynomial over its fraction field. The eigenvalues belong to $A^\times$ by integrality for $g$ and $g^{-1}$. A filtration with scalar circle action on each quotient over the fraction field extends by intersecting with the lattice. The quotients are torsion-free finite modules over a DVR, hence free, and scalar action holds on them by injection into the generic fibre.

We can close this system in $D(A)$ by additivity along the filtration and use of (3) on the successive quotients. The construction induces the nullhomotopies just specified on the generic and special fibres. Here are details ensuring that a change in the Jordan form causes no error. Fix a finite list of unit labels on the successive quotients. The exact category of these filtered systems maps to the product of the categories on $Z$ by taking successive quotients. The section by the split flag is a $K$-equivalence. In fact the identity functor on filtered systems has a functorial filtration by its truncations, with graded pieces the single-step flags of the respective quotients. [Additivity, Weibel V.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf#page=2) identifies the composite of the two functors on $K$-theory with the identity. Thus we can specify the contraction on this category by restriction to the split section. There it is just the sum of the scalar contractions. After base change to either field the nullhomotopy on $\mathcal B$ pulled back by forgetting the filtration agrees on the split section, including when several labels have become equal. The summands with a common label then use direct sum on $Z$ and the same multiplication map in (3). By the mapping-space argument the contractions agree on the filtered category. Exactness under reduction uses the freeness of the quotients. This proves compatibility without a claim that the separate generic eigenspaces specialize to the separate special eigenspaces.

## 4. The value on one side

The same argument works for maps $i_j:S^1\times Z_j\to X$ and chains with
$$
                 \partial c=\sum_j (i_j)_*([S^1]\times z_j).
$$
Use a fixed choice of the chain equality, with the specified cross products. Evaluate $c$ using (5), pass to $D$, and subtract the sum of the specified fillings of its boundary in §3. Apply (4) to the resulting cycle. More intrinsically $c$ supplies a homotopy of the total boundary evaluation to zero. The sum of the other nullhomotopies, after restriction of the systems to the products, supplies another. Their difference gives a map out of $\Sigma^n K(\mathcal R_F(X))$ to $D(F)$ when the circle operators split. Over any field restrict to the exact subcategory on which they all split. Take $\pi_n$ and (4). This proves additivity on short exact sequences, independently of any choice of intertwiners. If all we have is a specified filtered lift on the products over a DVR we make this construction for the individual system and use §3 on each product. The resulting class over the local ring specializes to the assigned classes at both fields.

For $X$ in §1 take $c=0$ and use the exact cellular equality $\sum_J b_J=0$. One may use the ordered cubical chain complex or its natural triangulation on each cube. The subdivisions of a common face are identical. In the full $M_n$ each $J$ supplies its cylinder on $b_J$. With the interval put first, the oriented sum of the cylinders is the **negative** of the fundamental cycle. A flat system on such a cylinder identifies its two restrictions, giving a path between the classifying maps. Its evaluation is the difference of the assigned fillings at ends one and zero. Indeed under a path of objects in $\mathcal B$ the chosen nullhomotopy gives a square whose sides are the two fillings, the evaluated path and the constant path at zero. This also follows by the prism formula for the local system isomorphism. Use the sign for the reversed interval convention and take $A_F$ to be the sum of the assigned fillings of $b_J$ on a side. Their sum is a cycle. This proves (1).

In particular, at no stage is a chosen filling of an arbitrary zero class in $K_{n-1}$ assumed natural. The quotient (3) supplies actual nullhomotopies before projection. Keeping the separate unit labels permits their use over the local ring.

## 5. Rational change

Let $E(t)$ on $X$ be defined by rational functions over $F$, regular with invertible arrows at two specified $F$-points of the affine line. Split all the circle operators over one finite normal extension $L/F(t)$. The value of §4 over $L$ descends to $K_n^{(q)}(F(t))$.

To check this, for a separable normal extension the value is invariant by the field naturality of the construction. The transfer and restriction formula identifies the invariants with the image after rationalization. One may project a descended class to weight $q$ because restriction preserves weights and is injective. For a finite purely inseparable extension restriction is a rational isomorphism. The composite in one order is the degree. In the other order filter the tensor square by powers of the diagonal ideal. It is an Artinian local algebra with the extension as residue field. On the successive quotients the two actions coincide, giving by additivity as many copies of the input as the degree. This argument also treats the purely inseparable part of a finite normal extension by descending it first.

By [one-variable localization](LINEAR-LAYERS.md#1-a-linear-change-preserves-the-selected-class) and (L), the descended value is constant. At a place above either parameter value take the local ring of the normalization. Its residue field is $F$ and §3 applies even when the change of parameter ramifies. By §4 we obtain a class over that ring and its generic value is the given constant. Injectivity from §2 implies equality over the ring, hence also at the special point. This proves constancy. The same proof applies to an open subset of a rational parameter space by successive specialization at the parameters of a point in a chart, or to a line through two points of the open.

For example, the systems on $X$ are unrestricted in the following replacement. Choose any antichain of the remaining labels. Freeze all other arrows. The square equations for the chosen arrows are linear because a square involves at most one label of the antichain and the two edges with this label are opposite. Interpolate linearly between any two solutions with invertible arrows at the ends. Their values agree. This can be done **independently on the two sides** of (1). Condition (2) is needed only on the input. It need not survive the first replacement or hold again at the end. In particular if on each side the retained field after a sequence of replacements is rational over the algebraic closure of the prime field then the original value is zero. Indeed the construction descends through a splitting field as above and the target of that rational field is zero by (L), localization and the constant-field calculation in [SWAP §1](SWAP.md#1-two-facts-about-the-coefficients).

The remaining issue is to compare the values for arbitrary pairs in (2), allowing both sides to have genuinely nonrational moduli.
