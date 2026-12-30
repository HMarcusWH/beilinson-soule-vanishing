# A test over rational function fields one weight higher

29 December 2026 · Research proof for review · [Two strings](TWO-STRINGS.md) · [Moments](POLYNOMIAL-TEST.md) · [Derived groups](VIRTUAL-CHARACTERS.md)

This note gives an application of retaining the entire list homology in the previous comparison. In particular it relates the weight-two problem for **all** one-variable function fields over $\overline{\mathbb Q}$ to a single cubic test over $\overline{\mathbb Q}(t)$. The proof uses the idea of [Kupers–Rudenko–Sierra, Proposition 10.15](https://arxiv.org/pdf/2606.23863#page=105) of looking for a tensor in the kernel of multiplication by units. We will need regular representations of arbitrarily high multiplicity and use orders at smooth points to construct them.

## 1. Statement over a rational base

Work in one characteristic, put $k$ equal to the algebraic closure of the prime field and write
$$
     F_r=k(t_1,\ldots,t_r),\qquad \Omega_r=\overline{F_r},
                 \qquad \Gamma_r=\operatorname{Aut}(\Omega_r/F_r).
$$
All $K$-groups below have rational coefficients. For a field $L$ write $U(L)=L^\times\otimes\mathbb Q$.

Define $D^j(L)$ by the [derived-torus rule](VIRTUAL-CHARACTERS.md#1-statements) on lists of matrices **over $L$**, allowing arbitrary common size within each list. Use the algebraic closure to form the joint group. Equivalently, take the image of the span of these lists in $D^j(\overline L)$. As there, grade by number of arrows $N$, with alternating deletion and the negative projection for vertex exchange. In particular $N$ is one more than the bar degree. For each fixed finite input the zero test is an equality between polynomials. Matrix sizes, numbers of terms and the degrees of the rational functions may all vary.

**Theorem.** Fix $q\ge2$ and assume strong vanishing in weights $1,\ldots,q-1$ in this characteristic. The following conditions are equivalent.

1. For all fields $L$ of this characteristic, $K_n^{(q)}(L)=0$ whenever $n\ge 2q$.
2. For all $r\ge1$ and $n\ge2q$, one has $H_{n+3}(D^{q+1}(F_r))=0$.
3. For each $r\ge1$ and $n\ge2q$, the vector space $H_{n+3}(D^{q+1}(F_r))$ has finite dimension. No uniform bound on these dimensions is needed.

In (2) and (3) one can use only $1\le r\le d$ if (1) is restricted to fields of transcendence degree at most $d$. For a test with just one degree $n$ use the quotient by the image of matrix **group cycles** in (2) and (3), as explained in §5. In particular the unqualified quantifier over fields of all transcendence degrees can be replaced by a countable series of tests on rational matrix entries.

**Example.** Without assuming any lower-weight conjecture, the following are equivalent for $k=\overline{\mathbb Q}$.
* $K_4^{(2)}(k(X))=0$ for every smooth projective integral curve $X/k$.
* $H_7(D^3(k(t)))$ has finite dimension.
* $H_7(D^3(k(t)))=0$.

For cubic moments one evaluates the third power sum divided by six on the tori of the connected derived groups. For the middle condition it would suffice to find *some* finite set of homology generators. A finite-dimensional calculation for lists in a prescribed sample does not imply it.

## 2. Two possible mixed terms

Let $\Omega$ be algebraically closed, assume strong vanishing below $q$ there and take $n\ge2q$. For brevity set $U=U(\Omega)$ and suppress $\Omega$ on $K$-groups. Let $m$ denote multiplication in the order $U\otimes K_n^{(q)}$. We first obtain the natural short exact sequence
$$
 0\longrightarrow
     \frac{K_{n+2}^{(q+1)}}{U K_{n+1}^{(q)}}
   \xrightarrow{\ j_D\ } H_{n+3}(D^{q+1}(\Omega))
   \xrightarrow{\ \Delta\ }
     \ker\big(U\otimes K_n^{(q)}
                          \xrightarrow{\ m\ } K_{n+1}^{(q+1)}\big)
   \longrightarrow0 .                                                     \tag{1}
$$
This is used even when $K_n^{(q)}$ is nonzero. We spell out the filtration argument since the shift in the left term and the product in the right term are important.

Use the complementary part of the spectral sequence of [TWO-STRINGS §4](TWO-STRINGS.md#4-a-first-quadrant-spectral-sequence), indexed by *bar degree* $s\ge1$. With $A$ the list algebra,
$$
      E^2_{s,t}=H_s(A)\otimes K_t \Longrightarrow K_{s+t},\qquad
                  d_i:(s,t)\longmapsto (s-i,t+i-1).
$$
It is a spectral sequence of modules over $K_*(\Omega)$ with its elements in filtration zero. Indeed use the simplicial connective $K$-theory spectra of the categories of representations, acted on by tensoring with constant vector spaces. The realization filtration yields the same spectral sequence of homotopy groups. One can equivalently use the Postnikov tower as in the two-string argument, with the module action shifting internal degree. On the first page the action is tensor product by dévissage. On the complementary abutment the action is the ordinary product, since tensoring by a constant is compatible with both strings in the diagonal description. In particular multiplying a permanent edge lift by a field class gives a lift in the same or lower filtration. Its leading term is a cycle on every page on which it is defined, though it may be hit.

Work throughout in weight $q+1$. Suppose $s,t>0$ and $s+t\ge n+1$. Let the separate weights be $a,b$. If both are below $q$ then $s\le2a-1$ and $t\le2b-1$ by [the preceding edge comparison](TWO-STRINGS.md#6-the-weight-argument) and the hypothesis. Thus $s+t\le2q$, impossible. The other possibilities are $(q,1)$ and $(1,q)$, with the weight-one index necessarily of homological degree one. The other degree is at least $n$, hence the weight-$q$ edge is an isomorphism there. In total degree $m'\ge n+1$ the only possible mixed terms therefore occur at
$$
                    (m'-1,1),\qquad (1,m'-1).                              \tag{2}
$$
The first is a product of an edge class and a field unit, and the second is a product of an edge unit and a field class. Both have zero outgoing differentials, by the lifting observation above.

In total degree $n+1$, filtration one in the abutment is exactly $U K_n^{(q)}$. There is no positive contribution in filtration zero, and every element in the second term of (2) is a sum of the indicated products. The map from that term to filtration one is $m$, up to the conventional sign of the external action. The term in filtration $n$ already maps into filtration one by commutativity with signs, hence has zero last page. For the same reasons in total degree $n+2$ the kernel of the edge map is exactly $U K_{n+1}^{(q)}$.

In the top row $E^2_{n+2,0}=H_{n+2}(A)[q+1]$ in this weight there are no incoming differentials. By (2) only $d_2$ and $d_{n+1}$ can leave it. The former lands at $(n,1)$ and the latter at $(1,n)$. No other differential can have nonzero image into either target. Indeed any other possible source is mixed in total degree $n+2$, and the product argument applies. Thus the last differential gives
$$
      \ker d_2\ \longrightarrow\ U\otimes K_n^{(q)},\qquad
         \operatorname{im}=\ker m,\qquad
         \ker=\operatorname{im}j.                                         \tag{3}
$$
Here $j$ is the edge, with the kernel just computed. This alone gives a variant of (1) before taking the derived-torus quotient.

## 3. Removing the first differential

Use $\mathcal H_N^i=H_N(C^i)$ from [the virtual character calculation](VIRTUAL-CHARACTERS.md), so $\mathcal H_N^i=H_{N-1}(A)[i]$ at positive weight. Its degree-two unit operator is denoted by $z(u)$. The differential $d_2$ out of row zero, with the sign convention of [the derivative](VIRTUAL-CHARACTERS.md#5-multiplication-and-a-derivative), satisfies
$$
       \nabla(z(u)b)=b\otimes u+z(u)\nabla b .
$$
For the bidegrees in question this is the same $d_2$ as above. Indeed the augmented graph realization has the empty term in label degree zero. Passing to the quotient by this term gives the suspension of the unaugmented realization, and the negative summand agrees in positive bar homology. Both source and target of the differential from label degree $n+3$ under discussion are in these degrees. For $b\in\mathcal H_{n+1}^q$, the target of $\nabla b$ is $\mathcal H_{n-1}^{q-1}\otimes U=0$, since $n-2\ge 2(q-1)$. Consequently $\nabla$ identifies the subspace $z(U)\mathcal H_{n+1}^q$ isomorphically with the whole target of the **first** differential, namely $K_n^{(q)}\otimes U$. More explicitly the map $b\otimes u\mapsto z(u)b$ is a right inverse and is injective.

By [the quotient formula](VIRTUAL-CHARACTERS.md#6-the-koszul-differential-after-the-shift) projection thus identifies $\ker d_2$ with $H_{n+3}(D^{q+1}(\Omega))$. Under this description $j_D$ is the moment of the ordinary group-cycle map followed by projection to the derived tori, and $\Delta$ is the remaining $d_{n+1}$ after using this unique representative. This proves (1).

In weight two and degree four the two candidate differentials are $d_2$ and $d_5$. Dropping a scalar term from an arbitrary chain is not a construction of $\Delta$. The first differential is eliminated on homology.

## 4. Invariants and rational entries

For any field $L$ with algebraic closure $\Omega$ put $\Gamma=\operatorname{Aut}(\Omega/L)$. The rational representations used here are discrete with each element fixed by an open subgroup. Invariants are exact by finite averaging on the span of each finite orbit. In particular
$$
          D^j(L)=D^j(\Omega)^\Gamma,\qquad
          H_N(D^j(L))=H_N(D^j(\Omega))^\Gamma.                             \tag{4}
$$
To justify the first equality, each list over $\Omega$ is defined over a finite extension $E$ of $L$. Restrict scalars on its spaces and arrows. On extending back to $\Omega$ the resulting representation has class the sum over the embeddings of $E$, each repeated with the inseparable multiplicity. Indeed $E\otimes_L\Omega$ is a product of local Artin algebras and their composition series give a filtration with precisely these constituents. The moment is additive on this filtration. Dividing by $[E:L]$ therefore gives the average. This argument also commutes with vertex exchange and proves (4) by linearity.

Similarly $K_i(\Omega)^\Gamma=K_i(L)$ rationally, also for every Adams weight. To see the ungraded assertion use restriction of scalars on finite-dimensional spaces for the transfer, and scalar extension in the other direction. Transfer after extension is multiplication by the degree on $K_i(L)$, by the choice of a vector-space basis. Extension to $\Omega$ after transfer from $E$ is the sum with multiplicities just computed, now by additivity for a filtration of exact functors. Pass to the direct limit over $E$. Scalar extension respects Adams operations, so the isomorphism restricts to weights. The exact functors and the additivity and transfer used here are discussed in [Weibel IV](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.IV.pdf) and [V](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf).

Taking invariants of (1) gives a natural isomorphism
$$
 \frac{H_{n+3}(D^{q+1}(L))}{\operatorname{im} j_D(L)}
       \ \simeq\
 \ker\bigg(
   (U(\Omega)\otimes K_n^{(q)}(\Omega))^\Gamma
                 \xrightarrow{\ m\ } K_{n+1}^{(q+1)}(L)\bigg).              \tag{5}
$$
Here the denominator is the span of moments of actual degree $n+2$ group cycles in the general linear groups over $L$. Indeed $K_{n+2}^{(q+1)}(L)$ surjects onto the invariants of the left term of (1) by exactness. On the other hand the tuple map on stable rational homology factors through primitives, and the moment keeps just weight $q+1$, by [the edge description](TWO-STRINGS.md#3-the-edge-map). Each representing matrix chain involves only finite rank. In general the invariant subspace of the tensor product in (5) can be **larger** than the tensor product of the invariant spaces. Using the latter would lose the test below.

## 5. The first transcendence degree

First fix one $n\ge2q$. Suppose $K_n^{(q)}$ fails to vanish somewhere in this characteristic. Choose $r$ minimal among transcendence degrees of failures. It is finite by filtered colimits and is positive by [vanishing over number fields](https://arxiv.org/pdf/math/0302267#page=11), [Quillen's finite field calculation](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.IV.pdf#page=10) and filtered colimits. Embedding a finitely generated example in $\Omega_r$ preserves a nonzero class. Algebraic extensions are injective by transfer, and for this embedding the extension is algebraic. One can first enlarge the constants to $k$.

We have
$$
                 K_{n+1}^{(q+1)}(F_r)=K_{n+1}^{(q+1)}(k).                  \tag{6}
$$
Indeed at each step of adjoining $t_i$, the residue terms for the [rational function localization sequence](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf#page=43) are $K_n^{(q)}$ of finite extensions of $F_{i-1}$, hence zero. We use here that the residue lowers the Adams index by one. This follows as well by lifting a residue $b$ at a closed point to the transfer from its residue extension in the variable $t_i$ of the product of $b$ with $[t_i-\alpha]$, where $\alpha$ denotes the coordinate of the point. In this description finite field transfers respect rational weights by (4) and its $K$-theory proof after extending to an algebraic closure. Residues of these lifts at other finite points are zero by the localization product and transfer formulas. The summand from the base field splits by specialization.

In (5) for $L=F_r$ the whole invariant tensor space maps to zero. Indeed express an invariant tensor over a common finite extension $E/F_r$. Its product equals a constant after extension to $\Omega_r$, by (6). The equality holds already over $E$ by injectivity. Realize the finitely many factors on a common nonempty open of an integral finite-type $k$-model of $E$, shrinking to make the product equality hold there and the factors in degree $n$ satisfy their Adams eigenvalue equations. This is possible by continuity, or by spreading the finite data of the $K$-classes and equalities over affine subalgebras. Evaluate at a closed point. Its residue field is $k$. All the degree-$n$ factors become zero since $K_n^{(q)}(k)=0$. Hence the constant is zero. This argument avoids any assumption that the higher group of constants in (6) vanishes.

**Infinitely many invariant tensors.** Take $x\ne0$ in $K_n^{(q)}(E)$, where $E$ can be taken finite Galois over $F_r$. Indeed a purely inseparable part can be removed by transfer and additivity on the local Artin tensor product as in §4. Enlarge the separable part to a Galois extension. Put $G=\operatorname{Gal}(E/F_r)$. On a smooth affine integral $k$-model of $E$ with free $G$-action choose successively distinct free orbits of closed points $G p_i$. Such a model is obtained, for example, by restricting the normalization of affine $r$-space to a nonempty open on which the cover is finite étale Galois. Since $r>0$ the supply of orbits is infinite. At a smooth point $p$ use the order in its regular local ring. The associated graded is a polynomial ring over $k$, so orders add on products and extend to an additive map on $E^\times$, hence to $U(E)$.

Choose $f_i$ of order one at $p_i$ and order zero at every other point of its orbit and at all earlier orbits. This uses the Chinese remainder theorem with the square of the maximal ideal at $p_i$ and the maximal ideals at the other finitely many points. Use a nonzero cotangent vector at $p_i$ and value one elsewhere. Form
$$
                    w_i=\sum_{g\in G} [g f_i]\otimes g x .                 \tag{7}
$$
These are invariant, and the inclusion into the tensor over $\Omega_r$ is injective on the entire tensor product of the two spaces over $E$. Evaluation by order at $p_i$ on the first factor of $w_i$ gives $x$, and on $w_j$ for $j>i$ it gives zero. Taking the least index of a relation proves independence. The valuation is applied before passing to $\Omega_r$. This constructs infinitely many independent invariant tensors in (5).

It follows that in this first transcendence degree the quotient on the left of (5) has infinite dimension. Conversely, if $K_n^{(q)}$ vanishes for all fields under consideration, then the right side is zero for every allowed $r$. This proves the fixed-degree test with the quotient by group cycles. The same proof works with only $r\le d$.

## 6. Removing the denominator and the elliptic test

If all $K_i^{(q)}$ vanish for $i\ge2q$ in the indicated range of transcendence degrees, then $K_{n+2}^{(q+1)}(F_r)=0$. Indeed the residue terms now have degree $n+1$ and weight $q$, and the constants have $n+2\ge 2(q+1)$. Apply (5). In the other direction finite dimension before taking the quotient implies finite dimension of the quotient. This proves §1.

When $r=1$ the same vanishing of the denominator holds unconditionally for every $n\ge2q$, since the residue fields are $k$. Also the argument after (6) applies without a failure hypothesis. Consequently, assuming only the lower-weight condition, we have
$$
 H_{n+3}(D^{q+1}(k(t)))
      \simeq
   \big(U(\Omega_1)\otimes K_n^{(q)}(\Omega_1)\big)^{\Gamma_1}.              \tag{8}
$$
Taking $q=2,n=4$ and using smooth projective models of one-variable fields proves the stated example.

For a concrete consequence let $X/k$ be an elliptic curve in characteristic zero with origin chosen, $t$ a coordinate on its quotient by $[-1]$, and $E=k(X)$. Write $\sigma=[-1]$. Then $K_4^{(2)}(E)^\sigma=K_4^{(2)}(k(t))=0$ by transfer and localization. For any nonzero $u\in U(E)^-$ the map
$$
       K_4^{(2)}(E)\longrightarrow H_7(D^3(k(t))),
                   \qquad x\longmapsto u\otimes x                         \tag{9}
$$
under (8) is injective. For example $u=[f/\sigma f]$ with a simple zero of $f$ at an ordinary two-point orbit's first point and no zero or pole at the second works by its order. It even gives a split injection of rational vector spaces. A canonical retraction on the invariant tensor space for a prescribed unramified point can be obtained by first averaging a finite tensor over $\operatorname{Aut}(\Omega_1/E)$ on **each factor separately**, then evaluating the order in the first factor, normalized to give one on $u$. The separate averages are well defined by finite orbits, the results descend by §4, and the composite fixes $x$.

This construction does not supply a cubic filling for (9). In particular nonvanishing of the matrix expression as a chain cannot distinguish it from a boundary. The open task is to bound the dimension of this unrestricted rational-function homology, or to annihilate the indicated tensors in it.

## 7. Formal and numerical scope

[LastPage](../lean/BeilinsonSoule/LastPage.lean) checks the exclusions of possible bidegrees in §2 and the three exactness statements of (1) from the page data, including construction of the unique corrected representative. [OrbitTensor](../lean/BeilinsonSoule/OrbitTensor.lean) proves invariance of (7), linear independence under the order conditions and failure of finite dimension for a space lifting the invariant tensors. The formal hypotheses do not construct the $K$-theory spectral sequence or the smooth points and orders.

Use [alpha.11](ALPHA11.md) and a fresh output directory for the optional second run.

~~~sh
python -X utf8 -IB roadmap/rational_fields.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/rational_fields.py --engine ../RE2-alpha11 --solver PATH_TO_SOLVER --out ../alpha11-rational
(cd lean && lake build BeilinsonSoule.LastPage BeilinsonSoule.OrbitTensor)
~~~

The [script](rational_fields.py) checks free six-point orbits of the anharmonic group and the rank of the tensors obtained from an augmentation representation, 80 independent columns at 96 points. It checks 32 anti-invariant units on the curve $y^2=x^3-x+1$ by their orders at 64 points. These are checks on units and actions. They do not presuppose any nonzero $K_4^{(2)}$ classes.

For the filtered check take $a,b,c$ in bidegree $(n+2,0)$ and $w,v$ at $(n,1),(1,n)$ with $da=w+v$, $db=2w-v$ and $dc=0$. Project away $a$ and impose $w=-v$. The induced differential on $b$ is $-3v$. The native filtered map and separate checker compare both pages and all transition matrices for $n=4$ on pages one through six and the last differential for $n=7,14$. For $n=4$ the dimensions are $5,5,3,3,3,1$ and the ranks are $0,1,0,0,1,0$. The projection induces isomorphisms from page three. The checker rejects the altered sign $w=v$. These finite diagrams test the filtration conventions.
