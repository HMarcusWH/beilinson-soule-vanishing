# Two strings and the homology of semisimple lists

29 December 2026 · Research proof for review · [Free-group comparison](FREE-GROUPS.md) · [Single simplex](ONE-SIMPLEX.md)

The extension-forgetting step of the earlier comparison admits a calculation of the **entire** list complex in positive degrees. We give an independent proof at the first weight of failure. It uses a single delooping of the Adams operation, avoiding any assumption about a spectrum-valued Adams operation on an exact category of representations.

## 1. Statement

Let $F$ be algebraically closed, of any characteristic, and $P_s$ the free group on $s$ letters. Put
$$
 A_s=K_0(\mathrm{Rep}_{F,\mathrm{fin}}(P_s))_{\mathbb Q}.
$$
The category consists of finite-dimensional representations with all short exact sequences, as in [FREE-GROUPS §1](FREE-GROUPS.md#1-the-test). Use the bar faces on tuples, including multiplication of adjacent entries, and degeneracies inserting identities. Then $A$ is a simplicial augmented rational algebra, with tensor product, rank and Adams operations. Write $H_s(A)$ for homology of its underlying simplicial vector space. Use the operator $\psi^2$ and let $[q]$ indicate the generalized eigenspace for $2^q$. On ordinary field $K$-groups this is the usual Adams weight $q$. Write $K_t=K_t(F)_{\mathbb Q}$.

**Theorem.** For $s>0$ only weights $1,\ldots,s$ occur in $H_s(A)$, with bounded generalized exponents in each fixed degree. Suppose for this field and $0<i<q$ we have $K_t^{(i)}=0$ for $t\ge2i$. Then for $n\ge2q$, with $q>0$, the map of [FREE-GROUPS §4](FREE-GROUPS.md#4-a-stable-injection-and-proof-of-2) is an isomorphism
$$
                       j: K_n^{(q)} \xrightarrow{\ \sim\ } H_n(A)[q].       \tag{1}
$$
In this range the generalized eigenspace is an eigenspace. In particular (1) is unconditional for $q=2$ since weight one is concentrated in degree one.

This statement includes surjectivity even for list cycles formed using unrelated changes of basis and filtrations on their faces. The conclusion that the common group is zero remains open in general.

## 2. A calculation before taking the Grothendieck group

Let $\mathcal R_s$ denote the exact category of the representations in §1. Consider the simplicial system of pointed connected spaces
$$
                 Y_s = |N\operatorname{iso} S_\bullet\mathcal R_s|.
$$
Here $S$ denotes the exact-category $S$-construction with quotient data, so $\pi_{t+1} Y_s=K_t(\mathcal R_s)$ before rationalization. We use the [standard exact-category models](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.IV.pdf) throughout. Let $\mathcal E$ be the full exact subcategory of pairs of finite-dimensional $F$-spaces having equal dimension. All its exact sequences split componentwise.

There is an equivalence
$$
                        |Y_\bullet| \simeq
                   |N\operatorname{iso} S_\bullet\mathcal E| .               \tag{2}
$$
In fact, fix a flag length $k$. Objects of $S_k\mathcal R_s$ are objects $T$ of $S_k\mathrm{Vect}_F$ with $s$ automorphisms preserving the diagram. Write isomorphisms in order of application. Take the diagonal between the simplicial index $s$ and the nerve of isomorphisms, keeping $k$ fixed. Its $s$-simplices have the following description on $I=\{0,\ldots,s\}$.

* There is a flag $T_v$ for each vertex and a string of transitions $a_{vw}:T_v\to T_w$ with $a_{vv}=1$ and $a_{vw}a_{wu}=a_{vu}$.
* There are automorphisms $x_{ij}(v)$ of $T_v$ with $x_{ii}(v)=1$, $x_{ij}(v)x_{jk}(v)=x_{ik}(v)$. The free generators at $v$ give $x_{i-1,i}(v)$, with all other transitions determined by products or inverses.
* The compatibility is $a_{vw}x_{ij}(w)=x_{ij}(v)a_{vw}$.

Taking a face deletes the same vertex in both indices. A degeneracy repeats it. These data are exactly two strings on the same objects. The forward and inverse formulas, keeping $a$, are
$$
          b_{ij}=x_{ij}(i)a_{ij},\qquad
          x_{ij}(v)=a_{vi} b_{ij} a_{jv}.                               \tag{3}
$$
The compatibility proves $b_{ij}b_{jk}=b_{ik}$. In the inverse formula the middle transitions cancel in products, and the same composition rule gives compatibility. Substitution recovers each side. The formulas commute with any map of the vertex indices and any functor on the category of flags.

This pair of strings is the nerve of the groupoid with flags $T$ as objects and pairs of parallel isomorphisms as arrows. Map it to $\operatorname{iso} S_k\mathcal E$ by $T\mapsto(T,T)$. This is fully faithful and essentially surjective. A pair of flags there has matching dimensions at every position. Splitting each flag, choosing graded isomorphisms and inducing the maps on quotients gives an isomorphism of the two flags. This use of splitting occurs **after** the free actions have been absorbed by (3). The original sequences of representations need not split. The functor to paired flags is natural in $k$ without choosing any splitting. Realization of the equivalences in $k$, and the equality up to equivalence of diagonal and iterated realization, prove (2).

The subcategory $\mathcal E$ is extension closed and cofinal in $\mathrm{Vect}_F^2$. Any pair can be completed to equal dimensions by adding a pair. By [cofinality for exact categories](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.IV.pdf) its positive $K$-groups are the two copies of the field groups. Its $K_0$ maps to the diagonal in $\mathbb Z^2$. Thus
$$
              \pi_{n+1}|Y_\bullet|\otimes\mathbb Q=K_n\oplus K_n
                         \qquad(n>0).                               \tag{4}
$$
The constant representations give the diagonal by (3). Forgetting the automorphisms is the first projection.

## 3. The edge map

Let $\mathcal A_s=K_0(\mathcal R_s)$ integrally. First Postnikov truncation of the connected $Y_s$ gives a natural map to $B\mathcal A_s$. Realization and looping give a homomorphism
$$
                 K_n\oplus K_n \longrightarrow H_n(A).
$$
It is zero on the constant diagonal in positive degrees. On the second copy it is exactly $j$.

To check the latter assertion, use the bar construction of $\mathrm{GL}_r(F)$. In degree $s$ send $(g_1,\ldots,g_s)$ to the object on $F^r$ with these actions, viewed as the loop given by a length-one $S$-flag. This is simplicial in $s$. After first truncation the loop represents the class of this very object. Thus the realized map on bar homology is the tuple map. Equivalently, on the ordinary $S$ model the map to $B\mathcal A_s$ records the classes of successive quotients of a flag and is constant on isomorphisms. Realization of $B\mathcal A_\bullet$ is a delooping of the realization of $\mathcal A_\bullet$. A map from a simplicial set to that simplicial abelian group induces on the linearized chains exactly the linear extension of the simplex assignment.

Under (3) the same bar construction uses identity transitions $a$ in the first factor and the given $g_i$ in the second. Its loop map to the second $K$-space is the ordinary classifying map, with the fixed rank component harmless by translation. Rational Hurewicz on the stable primitive subgroup therefore gives $j$ on the second summand of (4). The image of this edge homomorphism is exactly the image of $j$.

We recall two facts about $j$ which can be seen directly. On positive degrees the tuple map stabilizes and kills terms decomposable for block sum since a block sum is an addition of classes on the nose. On a rational Hurewicz primitive the Newton combination of the exterior and tensor power representations induces the field Adams operation, by the description on classifying spaces in [Weibel IV §5](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.IV.pdf#page=48). The same combination applied to tuples is the representation ring Adams operation. Thus $j$ commutes with the operations on the two sides. No contractibility of the change-of-basis groups is being used.

## 4. A first quadrant spectral sequence

The [homotopy spectral sequence for a simplicial space with connected levels, formula (4.14)](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Goerss-Jardine2.pdf#page=248), shifted down by one in the internal direction, now takes the form
$$
 E^2_{s,t}=H_s(A)\otimes_{\mathbb Q}K_t
       \quad\Longrightarrow\quad
     \pi_{s+t+1}|Y_\bullet|\otimes\mathbb Q,\qquad
 d_r:(s,t)\longmapsto(s-r,t+r-1).                                  \tag{5}
$$
The spaces are simple since they are deloopings of connective $K$-theory. One may first make the pointed levels fibrant. The construction uses the objectwise Postnikov tower, with a simplicial Eilenberg–Mac Lane object as each layer. The tower in total degree $m$ stabilizes at a finite stage, and rationalization of the resulting groups is exact. Its edge in bidegree $(n,0)$ is the map of §3. There are no incoming differentials there.

For the expression on page two use [dévissage](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf) on the length category $\mathcal R_s$. The endomorphisms of a simple are $F$ by algebraic closedness. Thus the product
$$
              A_s\otimes_{\mathbb Q} K_t
              \xrightarrow{\sim} K_t(\mathcal R_s)_{\mathbb Q}
$$
is an isomorphism. It is induced for a fixed representation by tensoring it with the varying vector space. A short exact sequence of such fixed representations gives a sum by additivity. Consequently this isomorphism is natural for all restrictions, even when the image of a simple is not semisimple.

The column $s=0$ splits by constant representations and forgetting the actions, since $P_0$ is trivial. We work henceforth in the complementary summand, with $s,t$ as in (5) but $s>0$. It abuts in positive total degree $n$ to the second copy of $K_n$. In particular the last page subspace at $(n,0)$ equals $\operatorname{im} j$ and the kernel of $j$ has a finite filtration with subquotients the other last page terms of total degree $n$.

## 5. Adams operations on (5)

Here are details on the operation needed to keep this a weight calculation. Use [Grayson's single delooping of the Adams operation, §§5–6](https://www.graysonfamily.org/dan/Papers/adamsops.pdf#page=11) for $k=2$. The input exact categories are finite-dimensional vector spaces with actions, tensor product, symmetric and exterior powers, and the standard filtrations on sequences. All required exactness and filtration identities can be checked on the underlying vector spaces. Their constructions are equivariant. Restriction, including forgetting and adding the trivial action, preserves this data. The construction is a natural map out of the subdivided $S$-construction, with a natural equivalence from $S$ to the target. In this application categories can all use the same underlying vector spaces and power constructions. We may use the $S$ model without the isomorphism nerve for this operation. Its natural comparison to the model in §2 is an equivalence by the exact-category comparison of $S$ models. In particular we have an operation on the Postnikov spectral sequence, which needs only a map on connected spaces.

Here is a direct check on vector spaces. It needs the agreement on $K_0$ proved after (6.1) in Grayson's paper, and does not assume any general comparison theorem for higher operations on exact categories. For a discrete group $B$, simultaneously evaluate a representation on each simplex of its classifying space. In degree $s$ the evaluation at a string in $B$ is an exact functor
$
     \mathrm{Rep}(B)\longrightarrow
                   \operatorname{Fun}^{\rm iso}([s],\mathrm{Vect}_F).
$
It takes the representation to its string of isomorphisms. These functors preserve all the power constructions and commute with index maps. The $S$-sets of the target as $s$ varies are exactly the isomorphism nerves of the $S$-categories of vector spaces, by transposition of the two diagram indices. Their realization is the delooping for vector spaces. Since constant strings give level equivalences, the operation on the realization is the original operation for vector spaces. Evaluating a loop in $S\mathrm{Rep}(B)$ in this family therefore intertwines the operation on $K_0(\mathrm{Rep}(B))$ with the loop operation on maps $BB\to K(F)$. In detail a homotopy of the source loop evaluates to a homotopy of the family. The loop associated to an actual representation evaluates to its usual classifying map, because its one-step flag gives precisely the nerve of its automorphisms. Sums of loops give sums of maps.

Take $B=\mathrm{GL}_r(F)$ and the defining representation. The operation on this map is consequently the virtual representation given by the second Newton polynomial. Thus the field operation is the usual Adams operation on rational positive homotopy, by the classifying description in §3 and the fact that stable Hurewicz primitives are represented on finite-rank homology. Translation of a rank component is harmless since the map is a loop map. The same calculation gives rank in degree zero.

On (5) the operation is
$$
                         \psi^2_A\otimes\psi^2_K.                    \tag{6}
$$
We record a verification that avoids a general assertion about products of higher Adams operations. Restrict along each word $\mathbb Z\to P_s$. These restrictions jointly detect $A_s\otimes K_t$. Indeed the corresponding maps on $A_s$ give the formal eigenvalue sums in $\mathbb Q[F^\times]$ and are jointly injective by [the matrix-unit argument](FINITE-FACES.md#2-finite-tuples). For tensors apply a linear functional to $K_t$, or use a basis of the finite span of the coefficients. This detection uses formal eigenvalues also in positive characteristic.

On $\mathcal R(\mathbb Z)$, dévissage gives the copy of the $K$-groups of vector spaces for each eigenvalue $\lambda$. Its inclusion uses the action by the scalar $\lambda$. On such an input Grayson's formula (6.1) for the second operation uses a total of two factors in each term. The action on every entry of the resulting complexes is therefore by $\lambda^2$. The comparison equivalence of §5 of that paper is natural for the exact functor inserting the scalar $\lambda^2$. After forgetting the scalar the operation is the field operation, by the preceding check on vector spaces. Hence the operation sends the $\lambda$ summand by $\psi^2_K$ to the $\lambda^2$ summand. This proves (6), including degree zero, since word restriction is compatible with ordinary Adams operations on representation classes.

For completeness the action on the abutment of the complementary summand is also the field operation. The first projection is forgetting, and the constant part is fixed as a summand by naturality. The second projection in (3) admits the description by a family of forgetful functors joined by natural isomorphisms. At level $s$ use the same forgetful functor at each vertex, the $s$ tautological automorphisms along the successive edges and the composites $x_{ij}$ on longer edges. Evaluation on the nerve diagonal uses $x_{ij}(i)a_{ij}$ as in (3). These natural isomorphisms preserve tensor products, exterior and symmetric powers and the filtrations. Applying the construction of the operation to the family therefore gives the same family on the target of the operation. Explicitly one may work with the exact category of strings of isomorphisms of underlying vector spaces. The functor into it is exact and preserves the power constructions objectwise. Restriction along maps of the indexing ordinals is exact as well. Evaluation at the vertices and the intervening isomorphisms give the second projection after realization. This gives the claimed compatibility.

## 6. The weight argument

First prove by induction on $m>0$ that $H_m(A)$ is killed by a polynomial in $\psi^2$ whose roots are among $2^1,\ldots,2^m$. At $(m,0)$ the last page is the image of $j$, hence has the assertion by the field weight range. Each successive quotient lost in proceeding from the second page to the last embeds in a subquotient of
$$
                           H_{m-r}(A)\otimes K_{r-1},
                          \qquad 2\le r<m.
$$
This has the assertion by the induction hypothesis and (6). Tensoring two operators having bounded generalized exponents adds their weight indices, and passing through a finite filtration multiplies annihilating polynomials. This proves the assertion, including $m=1$. Thus taking a fixed generalized weight is exact in (5).

Now suppose the lower-weight hypothesis of §1 holds. Simultaneously for $1\le i\le q$ prove (1) in weight $i$, starting with $i=1$. In the terms with $s,t>0$ the two weight indices $a,b$ are positive. If $a+b=i$, the induction and the field hypothesis force
$$
                    s\le 2a-1,\qquad t\le 2b-1,
                    \qquad s+t\le 2i-2.                              \tag{7}
$$
For $i=1$ the mixed terms are absent. When $n\ge2i$, (7) excludes both the other terms of total degree $n$ and all targets of differentials out of $(n,0)$ of total degree $n-1$. Hence the edge is an isomorphism in that weight, as asserted.

This gives an exact reformulation for a fixed field. Vanishing in every required weight and degree is equivalent to $H_n(A)[q]=0$ for all $q>0$ and $n\ge2q$. For either implication run the argument in increasing weight. An equality on a particular list is tested in the ordinary simplicial vector space. Generalized eigenvectors were used on homology, with no hypothesis of local finiteness of the power operations on the chain groups.

## 7. Formal scope

The [Lean comparison](../lean/BeilinsonSoule/FreeDiagonal.lean) treats (3) with dependent arrows on an arbitrary family of objects in a category. It includes both inverses, naturality in every index map, functoriality in the category, the diagonal on constants and the horizontal string representing the second factor. The axioms of a group are not required on the whole category. The reverse transition in the string is already the inverse. The argument using exact categories, realization, the operations and convergence is on paper.

```sh
(cd lean && lake build BeilinsonSoule.FreeDiagonal)
```
