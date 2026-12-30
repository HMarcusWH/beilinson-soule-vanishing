# A homogeneous polynomial test in every weight

29 December 2026 · Research proof for review · [Two strings](TWO-STRINGS.md) · [Finite-face lists](FINITE-FACES.md)

Let $F$ be algebraically closed, of arbitrary characteristic. All coefficients in this note are rational. Write $A_s$ for the exact representation ring of the free group $P_s$ on $s$ letters as in [TWO-STRINGS §1](TWO-STRINGS.md#1-statement). The grading on the new complex below is actual polynomial degree. The variables are characters of **one common algebraic torus**, taken only after all the terms of a proposed relation have been specified.

## 1. The test on matrix tuples

A finite set of $s$-tuples of invertible matrices of arbitrary sizes gives a homomorphism
$$
                     P_s \longrightarrow \prod_\alpha\mathrm{GL}_{r_\alpha}(F).
$$
Take the reduced Zariski closure $G$ of the image and a maximal torus $T$ of $G^\circ$. For each tuple take the weights $\lambda_{\alpha j}\in X^*(T)$, with multiplicity, of its coordinate representation restricted to $T$. For $q>0$ put
$$
             M_q(\alpha)=\frac{1}{q!}\sum_{j=1}^{r_\alpha}
                     \lambda_{\alpha j}^{\,q}
             \quad\text{in}\quad
                     \operatorname{Sym}^q(X^*(T)\otimes\mathbb Q).            \tag{1}
$$
This operation uses the character lattice, also in positive characteristic. No exponent in (1) is reduced modulo the characteristic. The notation $M_0$ means rank.

A combination of tuples has zero moment if its signed sum in (1) is zero. We may enlarge the finite set of tuples without changing this decision. Indeed the new joint group surjects onto the old one. The image of a maximal torus under such a map is a maximal torus, so the induced inclusion on rational character spaces is injective, up to conjugacy of tori. More generally a homomorphism of groups takes a torus into a maximal torus after conjugation. Thus the zero relations are preserved by any restriction on the free groups, in particular by every simplicial map. The prescription gives a simplicial vector space $L^q$, spanned by tuples modulo these zero relations. In degree zero of the polynomial grading $L^0$ is constant $\mathbb Q$.

**Theorem.** For all $n,q\ge1$ the moment map induces an isomorphism
$$
                   H_n(A)[q]\ \xrightarrow{\ \sim\ }\ H_n(L^q).              \tag{2}
$$
In particular $\psi^2$ acts semisimply on list homology. For this isomorphism no vanishing of field $K$-groups is assumed.

**Consequence.** Under the lower-weight hypothesis of [TWO-STRINGS](TWO-STRINGS.md#1-statement), for $n\ge2q$ the map $M_q j$ induces an isomorphism
$$
                        K_n(F)_{\mathbb Q}^{(q)}
                           \xrightarrow{\ \sim\ } H_n(L^q).                 \tag{3}
$$
Consequently the strong rational vanishing assertion is equivalent to exactness of these homogeneous polynomial complexes in degrees $n\ge2q$ for every algebraically closed field and $q>0$. Use induction in $q$ and [injection along field extensions](LINEAR-LAYERS.md#5-a-support-bound-equivalent-to-the-full-target). The weight-two comparison needs no conjectural input. Exactness in the required degrees is not proved here.

In particular let $z$ be an unnormalized degree $n$ group cycle in matrices. The selected primitive is zero exactly when there exists a finite signed rational sum $h$ of $(n+1)$-tuples such that
$$
                       M_q(\partial h-z)=0.                                  \tag{4}
$$
Indeed $j$ first replaces each bar term by its representation. On homology the moment map retains only the $q$th weight, since $\psi^2$ acts in degree $q$ by $2^q$. Apply (2), and use (3) or just the stable injection. For a normalized cycle use [the separate-deletion lift](ONE-SIMPLEX.md#6-sheet-count-and-the-normalized-version-in-lean) before testing. In (4) the joint group is formed from all the faces of the unknowns and all terms of the target. Individual tori on separate columns would not define this test.

## 2. A finite stage of the representation ring

Take a finite collection of representations as above. Write $R(G)$ for the rational Grothendieck ring of finite-dimensional algebraic representations of the joint group. Restriction to $P_s$ is injective on this ring. In fact stable subspaces and intertwining equations are Zariski closed conditions, so it preserves simplicity and distinguishes simples. Enlarging the collection gives the usual pullbacks. These rings form a directed union equal to $A_s$.

We may restrict to the cofinal calculation using finite families of **simple** representations of $P_s$. This means cofinal for finite sets of elements of $A_s$, since each element has a finite expansion into simples. If a family of nonsimple tuples is used in (1), add its simple constituents. The character of each tuple on a torus is the sum of those of the constituents, by restriction of its composition series. Hence both calculations give the same criterion. For the closure defined by simple representations $G^\circ$ is reductive. Its unipotent radical is normal in $G$, has a nonzero fixed space on any nonzero representation, and thus acts trivially on each of the given simples. Their sum is faithful.

Put $\Phi=G/G^\circ$ and $e=|\Phi|^{-1}[F_{\rm reg}]$, where the notation in brackets means the regular representation of the finite group $\Phi$ **over $F$**, inflated to $G$. Scalars outside the brackets are in the rational representation ring. Then $e$ is an idempotent of rank one. Restriction gives
$$
             eR(G)\xrightarrow{\ \sim\ } R(G^\circ)^\Phi
                            = \mathbb Q[X^*(T)]^{\Pi}.                      \tag{5}
$$
For the first equality inverse to restriction is induction divided by $|\Phi|$. Indeed induction from a subgroup of finite index is exact, restriction after it is the sum of conjugates, and induction of a restriction is tensoring with the regular representation. For the second equality use [the highest weight theorem and formal characters, Milne 20.27–20.28](https://www.jmilne.org/math/CourseNotes/RG.pdf#page=107). The finite group $\Pi$ acting on the lattice is the image of $N_G(T)$, with the Weyl group included. Every component has an element normalizing $T$ by conjugacy of maximal tori in $G^\circ$. The calculation does not require the group of components to have order invertible in $F$.

Write $\mathfrak m$ for the rank ideal. The factor $(1-e)R(G)$ disappears on localizing at $\mathfrak m$. Although the idempotent need not be fixed by all the Adams operations, those operations preserve $\mathfrak m$ and its complement in the ring as a multiplicative set. Thus the local ring and completion inherit the operations. On the right of (5) they multiply lattice characters by $k$ for $\psi^k$, by the Newton identities.

Put $X=X^*(T)\otimes\mathbb Q$ and $D_j=(\operatorname{Sym}^j X)^\Pi$. Rank completion is
$$
                \widehat{R(G)}_{\mathfrak m}
                   \simeq \left(\prod_{j\ge0}\operatorname{Sym}^j X\right)^\Pi
                   =\prod_{j\ge0}D_j.                                     \tag{6}
$$
Here a group algebra basis element $[\lambda]$ maps to $\exp(\lambda)$. To see this, the group algebra of the lattice is a Laurent polynomial algebra, finite over its finite-group invariants. The fibre above the identity orbit consists of the identity alone. In fact over an algebraic closure two distinct finite orbits are separated by a function on their union, extended to the affine torus and averaged. Thus powers of the extended maximal ideal and of the torus augmentation ideal are cofinal. Averaging over $\Pi$ is a linear retraction over the invariant ring, so invariants commute with this completion. In a lattice basis the exponential in each coordinate has inverse formal logarithm. This change of coordinates is equivariant. Equivalently (6) is the degree completion of the positively graded invariant polynomial ring
$$
                             D=\bigoplus_{j\ge0}D_j.
$$
This ring is finitely generated, hence its degree and augmentation filtrations are cofinal. For instance take finite homogeneous generators and bound their degrees. In these coordinates $\psi^k$ multiplies $D_j$ by $k^j$.

The truncated map $R(G)\to D_{\le d}=D/\bigoplus_{j>d}D_j$ is onto for every $d$. This follows by completion, or by writing each linear coordinate as a truncated logarithm and averaging products. Degree $j$ of this map is (1). In particular $L^j_s$ is the filtered union of these $D_j$ on the joint groups of finite collections of simples. Multiplication of (truncated) moments uses the identity $\exp(x+y)=\exp(x)\exp(y)$. Thus for every $d$ there is a simplicial homomorphism of augmented commutative algebras
$$
                     A\longrightarrow L^{\le d}
                      =\bigoplus_{j=0}^d L^j                                \tag{7}
$$
with products of larger degree set to zero.

## 3. Why truncating the moments retains low weights

The distinction between cutting off polynomial degree and imposing a finite search bound is important. The sizes and the number of the tuples remain unrestricted. We give the homological argument for (2).

**Step one, one simplicial degree at a time.** Use the rational reduced algebra bar construction with its length-zero unit. In length $p$ it is the tensor power of the augmentation ideal, and it computes $\operatorname{Tor}_p(\mathbb Q,\mathbb Q)$ over the indicated algebra. On a single group stage $R(G)$ this homology is unchanged on passing to the completion in (6). Indeed first localize, which removes the other idempotent and is flat. The invariant ring in (5) is Noetherian, and [completion is flat](https://stacks.math.columbia.edu/tag/00MB). In each step a free resolution of the residue field stays a resolution of the same field after base change. The induced map on Tor is the usual natural one, as seen also by comparing with the free bar resolutions. The same applies from $D$ to its completion (6). In particular there is a diagram on Tor
$$
     \operatorname{Tor}^{R(G)}
      \xrightarrow{\sim}\operatorname{Tor}^{\widehat{R(G)}}
      \xleftarrow{\sim}\operatorname{Tor}^{D},
$$
commuting with the maps to $\operatorname{Tor}^{D_{\le d}}$ and with the Adams action. Here both arguments of every Tor are the rank residue field.

In the graded ring $D$ the rational bar complex splits by polynomial degree. Its summand of degree $j$ has operation $\psi^2=2^j$. Length $p$ uses $p$ positive-degree factors and hence has $j\ge p$. The quotient $D\to D_{\le d}$ keeps the entire complexes in degrees $j\le d$. It follows that (7) induces an isomorphism on Tor in each such weight, with both sides sums of ordinary weight spaces. This continues to hold on taking the filtered union in §2. Indeed the reduced bar complex and its homology commute with filtered colimits. Each vector in the colimit comes from a finite sum of homogeneous pieces, and the maps commute with the operation. In particular these Tor groups have locally finite action even though $A_s$ itself need not have that property.

**Step two, realize the bars.** Take the bicomplex of bar length and simplicial degree, with the usual sign in totalization. The map (7) on total bars is an isomorphism in weights $0\le j\le d$. Filter by simplicial degree so the first calculation is the objectwise Tor of step one. Taking a weight is exact on locally finite modules with eigenvalues powers of two, using generalized eigenspaces. For example every relation among finitely many vectors lies inside a finite-dimensional stable space, on which the ordinary primary decomposition applies. The two spectral sequences are first quadrant, so the final filtrations in a fixed degree are finite. These extensions remain locally finite and the page comparison proves the assertion. Equivalently the total mapping cone has no homology of those weights.

**Step three, remove the bars.** Let $U,U'$ be the simplicial augmentation ideals on the two sides of (7). Both have zero degree-zero homology. We show by induction on $1\le j\le d$ that $U\to U'$ induces isomorphisms on homology in generalized weight $j$ in every degree. Return to the same mapping cone and filter now by bar length. The length-zero column is a cone on the identity. In each positive length $p$, first compute the simplicial homology of the cone on
$$
                             U^{\otimes p}\longrightarrow (U')^{\otimes p}.
$$
By the simplicial Eilenberg–Zilber equivalence and Künneth over a field the two homologies before taking the cone are the tensor powers of $H(U)$ and $H(U')$. All their factors have strictly positive weight. For $H(U)$ this follows from [TWO-STRINGS §6](TWO-STRINGS.md#6-the-weight-argument) and for $H(U')$ it is the grading. Thus if $p\ge2$ every tensor contributing to weight $j$ uses only weights strictly smaller than $j$. By induction the indicated map induces an isomorphism on that weight. The first page in weight $j$ is consequently confined to length one. Its abutment is zero by step two. Thus the length-one cone has zero homology in weight $j$, as required.

In fact the positivity input for $H(U)$ can also be recovered from step one alone. Here are details giving independence from the operations on higher $K$-theory for (2). The reduced total bar homology is locally finite with positive weights by step one and the first filtration. In the length filtration its column one, simplicial degree $n$, on the first page is $H_n(U)$ and has no outgoing differential. An incoming differential on page $r$ starts in length $1+r$, simplicial degree $n-r+1$. Every tensor factor has positive homological degree, so each has degree strictly smaller than $n$. By induction these sources have locally finite positive weights. Column one on the last page is locally finite with positive weights by the abutment. Passing back through the finitely many quotients by incoming images proves the same for $H_n(U)$. Extensions preserve the property because a polynomial killing a vector in the quotient sends it to a vector killed by another polynomial in the submodule. The induction begins with no incoming source at $n=1$.

Since $d$ was arbitrary, step three proves (2). On the target $\psi^k$ is exactly $k^j$ in the $j$th degree, so the same is true simultaneously for all the operations on the corresponding homology of $A$.

## 4. A single polynomial on one relative simplex

Use [the transfer theorem](ONE-SIMPLEX.md) with $G=\mathrm{GL}_r(F)$. In the block representation of its wreath product write $Y$ for the resulting homogeneous list, converting to the tuple of successive ratios for (1). All proper faces are finite. Every polynomial of positive degree attached to a finite group is zero since its identity component has trivial torus. Thus $M_q(Y)$ is a cycle with all separate faces zero. The finite correction in the transfer theorem contributes zero as well.

Applying the block comparison in [ONE-SIMPLEX §5](ONE-SIMPLEX.md#5-consequence-for-selected-classes) gives
$$
                      [M_q(Y)]=(-1)^{n+1}c\,[M_q(z)].                    \tag{8}
$$
This uses only that $M_q$ on group cycles factors through the stabilized primitive projection by the tuple map. For (8) one can first use the ordinary cycle lift of a normalized $z$. No interpolation or exponent of a finite group is needed in this polynomial model. The first vertex can have matrix labels. By the bit matching in the accompanying transfer paper the remaining vertices can be taken to be the identity and $n-1$ commuting involutions acting as translations on copies of the regular $\mathbb F_2^{n-1}$-set. To see the matching directly, expand $[x_0]\prod_{i=1}^n([x_i]-[x_{i-1}])$ before collecting. On deleting position $i>0$ the two values of bit $i$ become identical. Identify the two parity slices by flipping bit one. Each other flip becomes the corresponding translation on the remaining bits.

At $q=2$, let $\gamma$ be a cocharacter of the joint torus in (4), and let $w_{\alpha j}(\gamma)$ be the resulting integer weights of the $\alpha$th tuple. The entire test is
$$
               \sum_\alpha t_\alpha\sum_j w_{\alpha j}(\gamma)^2=0
                       \quad\text{for every }\gamma,                      \tag{9}
$$
where $t_\alpha$ are the signed coefficients of $\partial h-Y$. It suffices to evaluate on a lattice basis and its pairwise sums by polarization. In any weight the identity can be checked on the grid $\{0,\ldots,q\}^a$ for a chosen basis of cocharacters of rank $a$, by interpolation in one variable at a time. These finite tests presuppose a candidate $h$ and the correct joint torus.

For example, on a connected simple group the span of the invariant quadratic forms is one-dimensional. On a product, distinct simple factors contribute independently and the centre contributes its whole quadratic space, with the remaining component action imposed. This explains why face coincidences matter. Even two one-dimensional representations with non-torsion values on a cyclic group may have the same individual one-dimensional form while their signed difference on the joint two-dimensional torus is nonzero. Take the generators to act by $2$ and $3$ in characteristic zero. The joint torus has dimension two by multiplicative independence.

The remaining problem is to supply a finite $h$ in (4) for all the indicated lists. An argument using ordinary scalar traces of generators or the sizes of the separate weight sets would not give (9).
