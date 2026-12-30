# Regular rational patches and a finite linear test

29 December 2026 · Research proof for review · [Čech comparison](RATIONAL-COVER.md) · [Graph representatives](FIVE-REGULAR.md) · [Three variables](VARIABLES.md)

Fix $k=\overline{\mathbb Q}\subset F$. Work in $\Omega=F(t_i\mid i\in\mathbb N)$ with algebraically independent $t_i$. A patch $P$ will be **regular in the ambient field** if $P$ is relatively algebraically closed in $\Omega$. This use of regular refers to the extension $\Omega/P$. It does not impose a choice of nonsingular model. Let $\mathcal R$ be the family of regular patches that are purely transcendental of degree exactly three over $k$.

Write $V(L)=(L^\times/k^\times)\otimes\mathbb Q$, $A(L)=\bigwedge^2_{\mathbb Q}V(L)$ and
$$
 S(L)=\langle \delta x=[x]\wedge[1-x]\rangle\subset A(L).
$$
Use the alternating chains with coefficients at the intersection of the patches in each face. Denote by $H_j(\mathcal F,B)$ the resulting homology for a subfamily $\mathcal F$ with coefficients $B$. All sums are finite. The group in degree one is the space of balanced skew arrays on pairs, modulo sums of triangles.

**Theorem.** Under the [projective comparison](../campaign6/Comparison.md) there is a natural identification and an injection
$$
 K_4^{(2)}(F)_{\mathbb Q}
       \simeq H_1(\mathcal R,S)
       \lhook\joinrel\longrightarrow H_1(\mathcal R,A).                 \tag{1}
$$
In fact the injection holds for **every** subfamily. If an $S$-array is filled by arbitrary exterior squares then the filling can be made in $S$ on a subset of the very same triangles.

For any fixed finite subfamily $\mathcal F$ there are two finiteness conclusions.

1. For a prescribed finite input one can restrict the search for an exterior filling to a finite-dimensional system. A simultaneous projection preserves each patch and fixes the input. Section 3 gives an upper bound on the number of required prime coordinates in terms of a chosen model.
2. The whole space $H_1(\mathcal F,S)$ has finite dimension. There is one finite prime set such that both representatives and all relations between them can be taken on this set. Enlargement of the family may change the prime set. Section 4 proves this assertion, which is stronger than the assertion for one input.

These are results on paper. [CoverDimension](../lean/BeilinsonSoule/CoverDimension.lean) verifies the same-triangle correction and the composite projection argument from their subspace hypotheses. The geometric comparison, the construction of the prime sets and global vanishing are distinct questions.

The criterion in (1) permits the use of plain **multiplicative** identities as certificates. In a proposed filling each triangle coefficient can be a sum of arbitrary $[x]\wedge[y]$. One checks membership of both entries in the three patches and equality of the resulting pair sums in exterior squares. No Steinberg presentation of those coefficients is needed.

## 1. Restricting the comparison

Two properties of regular extensions in characteristic zero will be used. Any intersection of relatively algebraically closed subfields is relatively algebraically closed. If $\Omega/P$ is regular, then $P(z)$ is relatively algebraically closed in $\Omega(z)$ for an independent variable $z$. This follows by regular base change, or by specializing an algebraic rational function at sufficiently many elements of $k$ and using rational interpolation. If $P\subset F(t_i:i\in J)$ for finite $J$ and $z$ is one of the unused variables, $P(z)$ is therefore relatively algebraically closed in the ambient $\Omega$ whenever $P$ is. The same holds for any fractional linear transform of $z$ with coefficients in the field of the other variables, since it is still an independent coordinate over that field.

Every regular rational patch of degree at most three can consequently be enlarged to one in $\mathcal R$. Every proper intersection of distinct members has degree at most two, by relative algebraic closure, and is rational. Indeed it is a subfield of a rational function field in three variables. It is finitely generated, by taking a finite transcendence basis and the relative algebraic closure of its span in a finitely generated field. Its model is unirational. Use Lüroth for curves and [Castelnuovo for surfaces](https://websites.umich.edu/mmustata/lecture5_rationality.pdf#page=3). One can restrict a dominant rational map from affine space to a general linear subspace of the target dimension by the differential criterion in characteristic zero.

In the proof with [alternating projective lists](RATIONAL-COVER.md#4-why-three-variables-suffice-in-degree-four) the local exact sequence of four-, five- and six-lists thus holds at every nonempty intersection. The horizontal complex of each surviving oriented orbit is a simplex on the patches in which it can be normalized. It remains to check coning in the restricted family.

An eligible list of length at most five, after normalization of a triple, has at most two parameters in a member $P$ of $\mathcal R$. Their relative algebraic closure in $\Omega$ is contained in $P$. It is a regular rational patch of degree at most two by the preceding argument. For a finite chain use a single unused variable as the cone vertex, avoiding all variables in the finitely many original coordinates and chosen witnesses. In each normalized chart this variable undergoes a fractional linear change over the old field of definition. Adjoining the resulting parameter to the smaller regular patch preserves regularity and uses at most three variables. The shorter lists obey this test as well. This gives exactness through length five before coinvariants. The projective comparison of the two resolutions starting in length three and the two filtrations in the cited proof now apply verbatim. This identifies $H_1(\mathcal R,S)$ with $D(\Omega)$ and hence with $K_4^{(2)}(F)_{\mathbb Q}$ by pure extension invariance.

Likewise each two-dimensional field in the [five-regular representative](FIVE-REGULAR.md) is regular. Its two normalized variables form part of a transcendence basis giving a rational coordinate system over $F$. One may enlarge every vertex with its own separate unused variable. Its old pair intersections are unchanged. Thus the original five-regular representatives can be used as inputs to (1).

There is a limitation on specialization to other representatives. Suppose $F=k(E)$ for an elliptic curve over $k$. No regular rational patch contains even one nonconstant element $c$ of $F$. It would then contain $F$ by relative algebraic closure, since $[F:k(c)]$ is finite. A dominant map from a rational variety to $E$ is impossible in characteristic zero by restriction to a suitable line. In particular the mixed field $k(c,u)$ used in [the one-variable reduction](UNPAIRED.md) is admissible in the full rational family, and is contained in **no** member of $\mathcal R$. The finite procedure below applies to the original graph patches. It does not apply directly after that reduction.

## 2. A correction on the same triangles

For a finite family write $L_J=\bigcap_{i\in J}P_i$ and put $A_J=A(L_J)$. The exterior square of a finite intersection is the intersection of the exterior squares, by choosing adapted bases two at a time. The equality $V(L_J)=\bigcap_{i\in J} V(P_i)$ follows on clearing denominators and taking a common positive power. In the rest of the proof all $A_J$ can be read in $A(\Omega)$. Let
$$
                 f:A(\Omega)\longrightarrow \Omega^2_{\Omega/k}
$$
be exterior logarithmic differentiation. By [the logarithmic kernel calculation](RATIONAL-COVER.md#3-the-logarithmic-test-on-the-intersections), $S(L_J)=A_J\cap\ker f$.

For distinct $i,j,l$ there are precisely two possibilities of interest. Either $L_{ijl}$ has degree at most one, in which case $f(A_{ijl})=0$, or it has degree two. In the latter case
$$
                 L_{ij}=L_{jl}=L_{li}=L_{ijl}.                     \tag{2}
$$
The pair fields have degree at most two, and any algebraic extension of the triple inside $\Omega$ is trivial. This is the step for which relative algebraic closure is essential.

For **each subspace** $B$ appearing as $A_{ij}$ or $A_{ijl}$ choose a linear projection $p_B:B\to B\cap\ker f$ that is the identity on the kernel. Use the same projection at equal subspaces. Suppose $b_{ij}=\sum_l c_{ijl}$ with $c$ alternating in $A$ and $fb_{ij}=0$. Replace $c_{ijl}$ by $p_{A_{ijl}}c_{ijl}$. Each new entry is also $p_{A_{ij}}c_{ijl}$ by (2) or because both operations fix the entry. Consequently the sum is still $b_{ij}$. Zero triangles remain zero. This proves the claimed injection. The same proof works after intersecting all spaces with **one** further subspace of $A(\Omega)$.

This argument also gives $H_j(\mathcal F,A/S)=0$ for $j\ge2$. Indeed in degrees at least one the nonzero groups split over the distinct surfaces $M=L_{ij}$. Each part is the positive-degree simplex complex on the vertices containing $M$, with constant coefficient $A(M)/S(M)$. The degree-zero terms need not split this way.

## 3. Simultaneous restriction of divisor coordinates

The following argument also works for a finite collection of relatively algebraically closed rational subfields of arbitrary finite degrees. Choose a finitely generated field $P$ containing the patches and contained in $\Omega$. Fix a normal projective model $X$ of $P/k$. Valuations along the prime divisors $\mathcal D$ give an injection
$$
          V(P)\hookrightarrow D=\bigoplus_{p\in\mathcal D}\mathbb Q[p].
$$
The only functions with zero divisor are constants. The model $X$ need not be rational. A prime is vertical for $L$ if its order is nonzero on some member of $L^\times$. Let $D_L$ be the coordinate span of these primes.

**Lemma.** For $L$ a regular rational patch, $V(L)$ has finite codimension in $D_L$. In fact there is a finite set $B$ of primes such that for every vertical prime $p\notin B$, there is an $f_p\in L^\times$ with
$$
                        \mathrm{div}(f_p)=[p]+b_p,\qquad
                                 b_p\in\mathbb Q^B.                  \tag{3}
$$

To prove this choose coordinates on $L$, giving a dominant rational map from $X$ to affine space. On an open subset this is a morphism with geometrically integral generic fibre because $P/L$ is regular. Restrict base and total space so that the morphism is flat, surjective and has geometrically integral fibres. The required shrinking follows from [generic flatness](https://stacks.math.columbia.edu/tag/0529), [geometric reducedness](https://stacks.math.columbia.edu/tag/0578) and [geometric irreducibility, Lemma 37.27.5](https://stacks.math.columbia.edu/tag/0553). A flat morphism of finite presentation is open, so the nonempty image restriction is allowed. Take for $B$ the finitely many prime components removed from $X$. By flatness a remaining vertical prime lies over a divisor on the base, as the contraction of a height-one prime has height at most one. Conversely the pullback of a base prime has just one generic component with multiplicity one, by the fibre property. Its closure in the original affine space is defined by a single irreducible polynomial. Pull back this polynomial to obtain (3). Degree zero is immediate.

An important restriction is visible here. For $k(t^2)\subset k(t)$ the primes at $a$ and $-a$ impose equal orders for every $a\ne0$. Thus the assertion for arbitrary rational subfields would fail.

We now choose a common finite set $B$ containing these exceptional sets for $m$ patches, together with the supports of all factors of the prescribed input. Put $b=|B|$. For $p\notin B$ write $\sigma(p)=\{i:p\text{ is vertical for }P_i\}$. For a fixed nonempty support $\sigma$ set
$$
       E_i=V(P_i)\cap\mathbb Q^B,\quad
       D_\sigma=\operatorname{coker}\left(
         \mathbb Q^B\longrightarrow\bigoplus_{i\in\sigma}\mathbb Q^B/E_i\right)
$$
using the diagonal map. For each such $p$ take lifts $[p]+b_{i,p}$ from (3). The tuple of $b_{i,p}$ determines a class $d_p\in D_\sigma$ independent of these choices. Its dimension bound is
$\dim D_\sigma\le(|\sigma|-1)b$, since one may subtract the first entry from all entries.

For each $\sigma$ choose a basis among the $d_p$ of the subspace that they span, retaining the corresponding primes in a set $B'$ together with $B$. Then
$$
          |B'|\ \le\ b\big(2+(m-2)2^{m-1}\big)\quad (m\ge1).       \tag{4}
$$
This follows by summing $(s-1)\binom ms$ over $s\ge1$. For any $p\notin B'$ express $d_p$ in the chosen basis. Subtract the same combination of the chosen lifts from each $[p]+b_{i,p}$. The resulting $B$-parts have a common representative modulo the $E_i$. Hence there is a vector
$$
       e_p\in[p]+\mathbb Q^{B'},\qquad
       e_p\in \bigcap_{i\in\sigma(p)} V(P_i)=V(L_{\sigma(p)}).      \tag{5}
$$
If the support is empty take $e_p=[p]$. In particular, away from $B'$, being vertical for each of several patches implies being vertical for their intersection.

Now subtract from any vector $v\in D$ the sum of its outside coordinates $v_p e_p$. This gives a linear retraction $r:D\to\mathbb Q^{B'}$. It preserves every $V(P_i)$, since the nonzero outside coordinates of an element of $V(P_i)$ have $i\in\sigma(p)$. It is immaterial that $D$ may contain nonprincipal divisors. We have the simultaneous direct sums
$$
 V(L_J)=\big(V(L_J)\cap\mathbb Q^{B'}\big)\ \oplus\
                   \bigoplus_{p\notin B',\ J\subseteq\sigma(p)}\mathbb Q e_p.
                                                                    \tag{6}
$$
In particular this decomposition holds at every nonempty intersection with exactly the same outside vectors. Extra primes can be included in $B'$ after the construction. Merely apply the formula with the enlarged inside set, retaining the old $e_p$ on its complement.

Applying $\bigwedge^2 r$ to a proposed filling preserves the pair sums because the input lies inside. With $U_J=V(L_J)\cap\mathbb Q^{B'}$ we obtain the finite test
$$
      c_{ijl}\in\bigwedge^2 U_{ijl},\qquad
                     \sum_l c_{ijl}=b_{ij}.                         \tag{7}
$$
The variables are alternating. This is equivalent to the original filling question for the fixed family. If desired, apply Section 2 inside $\bigwedge^2\mathbb Q^{B'}$ to recover Steinberg-valued triangle entries. In this application use the common subspace $\bigwedge^2(V(P)\cap\mathbb Q^{B'})$ in the ambient exterior square. The projection need not preserve arbitrary Steinberg tensors before this last step.

Formula (4) bounds the number of primes. It does not bound their degrees. Choosing the bases of all the $d_p$ from an infinite supply is a statement of existence. For any proposed solution it suffices to do the basis selection among its finitely many primes, giving the same size bound. Exhaustiveness of a *specified* prime list for nonexistence requires the simultaneous retraction or a separate proof.

## 4. Finiteness for the whole family

Here we use the degree bound three. A curve field means a field of degree one over $k$ in the sense of transcendence degree, and a surface field has degree two.

**Specialization lemma.** Let $C\subset M$ be regular curve and surface fields as above. If $E\subset V(M)$ has finite dimension, then for all but finitely many base points of $C$ the restriction of $E$ to the vertical divisor over that point has kernel $E\cap V(C)$. Here we use a model on which the generic fibre of $M/C$ is spread out and consider only its unique prime over a good point. We may check the assertion after a further dominant pullback by a regular extension.

Choose finitely many functions representing a basis of $E$. On a smooth projective model of the generic curve over $C$, their divisor matrix has kernel precisely the combinations in $V(C)$, since the constant field of the generic fibre is $C$. Its nonzero rows occur at a finite set of closed points. On spreading out, after deleting finitely many base points the curve is smooth proper with geometrically integral fibres. The marked closed points extend to disjoint finite étale multisections, and the functions have just the prescribed horizontal divisor there. Indeed any additional vertical prime in the finitely many divisors lies over one of finitely many excluded points. Consequently the order rows specialize with repetitions and without loss, so the kernel stays fixed. The same computation can be made on any model by passing to common dense opens. The generic point of a good fibre lies in the open and residue-field inclusion is injective on units modulo constants. These statements also justify the pullback assertion. One may use the simultaneous open sets of (3) for the corresponding dominant maps. In particular all elements of $E$ then have order zero at the vertical divisor in question.

**A local relation.** Fix one rational threefold patch and a finite list of distinct regular surface and curve fields $U$ in it. Include the nonconstant intersections of its distinct surfaces. Consider relations
$$
                a_U\in S(U),\qquad \sum_U a_U=0.                   \tag{8}
$$
For each surface $M$ the image of its possible entries in
$$
                S(M)\ \big/\!
                    \sum_{C\subset M} \bigwedge^2 V(C)             \tag{9}
$$
has finite dimension. Only curve fields on the finite list are in the sum.

Use (6) on this family, writing $E_U$ for the inside summand. A vector $e_p$ supported on just one member cannot occur in that member's entry, by contracting (8) with its outside coordinate. Any other $e_p$ with nonempty support belongs to a unique curve field $C_p$ on the list. Indeed two distinct surfaces sharing the prime have a nonconstant intersection by (5), which is a curve. Its inclusion gives the same order. Distinct curve fields have constant intersection by regularity. If a curve and a surface share the prime then the former is contained in the latter for the same reason. Two outside directions with $C_p\ne C_q$ can occur together in at most one field of the list, since two distinct surfaces cannot contain both curves. Their wedge coefficient in (8) is therefore zero.

It follows that, modulo the denominator in (9), $a_M$ has the form
$$
               a_0+\sum_{p} e_p\wedge b_p,\qquad
       a_0\in\bigwedge^2 E_M,\quad b_p\in E_M,\quad C_p\subset M.   \tag{10}
$$
All discarded terms have zero logarithmic two-form. At the prime $p$, the logarithmic residue of (10) is the logarithmic differential of the reduction of $b_p$, up to sign. Indeed all other outside vectors are units there and the $E_M$ terms have order zero. The residue vanishes because $a_M\in S(M)$. In characteristic zero, vanishing of the logarithmic differential means the residue class in units modulo constants is zero. Apply the specialization lemma for $C_p\subset M$ with this fixed $E_M$. Up to a finite set independent of the relation, the prime $p$ in the model lies over a good point of $C_p$ with a dominant residue extension to the corresponding fibre in $M$. This follows by flatness and geometric integrality on common dense opens, or by applying (3) also to $M$ and $C_p$. There are finitely many $C_p$. Thus $b_p\in V(C_p)$ outside one finite set. Every such term in (10) can be discarded in (9). The remaining expression belongs to a fixed finite-dimensional space, as asserted.

**From rows to arrays.** For a finite family take all distinct nonconstant intersection fields of at least two vertices. They form such lists at each vertex. Write $J_U$ for the vertices containing $U$. An array modulo triangles can be specified by one vector
$$
     (a_i^U)_{i\in J_U}\ \text{in }S(U),\qquad \sum_{i\in J_U} a_i^U=0
                                                                    \tag{11}
$$
for each $U$. To obtain these vectors, group the edge entries according to their exact pair fields and take their signed row sums within each group. Conversely each vector of sum zero is routed along a star in the simplex on $J_U$. Different routings give the same answer modulo triangles by the simplex identity. Indeed each triangle on those vertices accepts every coefficient from $S(U)$. A cycle is precisely the condition $\sum_{U:\,i\in J_U} a_i^U=0$ at every vertex.

For each surface $M$ choose a single section of (9), independent of $i$. Apply it to the images of every $a_i^M$, keeping representatives in a finite-dimensional subspace by the local result and the finite number of vertices. Their sum over $i$ is still zero by linearity. Decompose the discarded tuple into curve contributions by a fixed linear right inverse of the sum map onto its image in the denominator of (9). Each curve tuple separately sums to zero over $J_M$. Extend it by zero to $J_C$ and transfer it there. This preserves the represented class because one can first use exactly the same routing on $J_M\subseteq J_C$. This is a joint correction across the vertices. Independent pointwise decompositions would not justify (11).

Now at any vertex the sum of the curve contributions lies in a fixed finite-dimensional space. The sum map on the direct sum of the corresponding $\bigwedge^2 V(C)$ has finite-dimensional kernel. In fact (6) on these distinct curves alone makes every outside direction private, so every relation is supported on the inside summands. Hence the inverse image of the specified finite-dimensional space is finite-dimensional too. This proves the asserted finiteness for all remaining entries in (11). Use fixed stars to return to edge arrays. Take the union of the supports of a basis of the resulting space of cycles. Enlarge it by Section 3 once, for the entire family.

More explicitly there is a finite-dimensional $U_0\subseteq V(P)$ such that with
$$
             S_0(L)=S(L)\cap\bigwedge^2 U_0
$$
the map $H_1(\mathcal F,S_0)\to H_1(\mathcal F,S)$ is an isomorphism. The preceding paragraph gives surjectivity. Injectivity follows from (7) for every input supported on the final inside space, since the retraction fixes all of it. One may require $U_0$ to contain any additional prescribed finite-dimensional space. This last result is not the assertion that a single choice works for all finite families.

## 5. What can be tested globally

Combine (1) with the five-regular representatives. For every finite graph array arising there, pad its vertices as in Section 1. The degree-four, weight-two equality for $F$ is equivalent to the following requirement for every such input. There is a finite family of extra regular rational three-variable patches and a finite solution of (7). The given array is extended by zero to all new pairs. An equivalent condition for the full group is that every finite family maps to zero on $H_1(S)$ in some larger finite family. Indeed the full complex is a filtered union. If its homology is zero, fill the finitely many basis classes from Section 4 in one common larger family. The converse follows by taking the union. Neither implication supplies a bound for the larger family.

As a check, on an initial separated five-regular graph every nonconstant pair field is a curve and all triple fields are constant. Consequently the nonzero array cannot already be a boundary. Some extra patches are essential. Even enlarging by all [independently labelled projective configurations](PROJECTIVE-PATCHES.md) would give an inadequate general method, as the diagonal test there demonstrates. The restriction to regular fields does not invalidate that example since the projective patches there are regular.

The proof of finite support uses coordination of quotients as in [zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81/research/NativeTensorStep4), the use of intersections before transferring a correspondence in [the surface argument](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Blochs-Conjecture-for-Surfaces-with-pg-equals-q-equals-0-September-24-2026), and comparison with [logarithmic localization in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/Resolution/Derivations/LogDerivativeIdealLocalization.lean). One can also view the vertical-prime assertion in light of [Bell, Moosa and Topaz](https://arxiv.org/abs/1812.08346) and [Freitag and Moosa](https://www.math.uwaterloo.ca/~rmoosa/p-Jouanolou-arxiv.pdf). The direct proof of (5) uses generic fibres and linear algebra.

## 6. Reproduction

~~~sh
cd lean
lake build BeilinsonSoule.CoverDimension
~~~

The Lean statement uses equality of triple and pair subspaces whenever the common linear map is nonzero on a triple. It proves preservation of the actual boundary equation and of zeros on every triangle, then handles the operation of first applying one common linear map into a smaller coefficient space. It assumes the linear projection data in that last step. No assertion about a universal bound on the enlargement is built into the formalization.
