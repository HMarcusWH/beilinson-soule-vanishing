# Detection on one simplex with finite proper faces

29 December 2026 · Research proof for review · [Free groups](FREE-GROUPS.md) · [Path product](FREE-PATHS.md#8-a-product-and-an-explicit-formula-for-the-two-shifts) · [Rectangles](TWO-DIRECTIONS.md)

For every characteristic, the stable image of a bar cycle in the exact representation complex can be represented up to rational scaling by **a single matrix tuple all of whose proper faces generate finite groups**, working relative to finite-image tuples. No power projection is used in this replacement. The class of this one simplex comes from actual group homology. We give both directions below.

The proof of replacement takes place in ordinary linear algebra and chain complexes. It does not use a realization theorem for manifolds. The passage to the Beilinson–Soulé problem in §7 uses the comparison of [FREE-GROUPS](FREE-GROUPS.md).

## 1. Statement

Use an algebraically closed field $F$, and write $V_N$ in this note for the rational exact Grothendieck group of representations of the graph $G_N$ with $N$ parallel directed edges $0\to1$, all maps invertible. This shifts the index of [the inhomogeneous notation](FREE-GROUPS.md#1-the-test) by one. For $N>0$ its bar degree is $n=N-1$. A homogeneous tuple $(D_i)$ with maps written on row vectors has inhomogeneous coordinates $D_{i-1}D_i^{-1}$. In particular simultaneous right multiplication of the entries does not change those coordinates. A simultaneous left multiplication conjugates them.

Call a tuple **finite** when its group of loop matrices is finite. Let $V_N^{\rm f}\subset V_N$ be spanned by finite tuples. It is the union of the rational representation rings of the finite quotients of the loop group, ordered by refinement. Each is a subring because inflation preserves and distinguishes simples. A tuple is **finite on its faces** if deleting any one entry makes it finite. This includes all further proper restrictions.

Use alternating deletion with first sign positive, in unnormalized simplicial chains. Write $\mathrm{cl}$ for the absolute homology class corresponding to a relative cycle in $V/V^{\rm f}$ in positive bar degree. The existence of this canonical notation follows in §2. Let $j_r$ be the map from group homology obtained by viewing tuples in $\mathrm{GL}_r(F)$ as classes of representations.

**Theorem.** For $N=n+1$, $n\ge1$ and any rational bar cycle $z$ in $\mathrm{GL}_r(F)$ there is a positive integer $c$ and one $N$-tuple $Y$ such that
$$
                     c\,j_r([z])=(-1)^N\mathrm{cl}([Y]).             \tag{1}
$$
After a choice of bases, all but one of the arrows of $Y$ are block permutations with identity blocks of size $r$. The exceptional one is a block permutation with arbitrary invertible $r$-blocks. Every proper restriction is isomorphic to an ordinary permutation system, with the **same** block permutations as on the original indices. In particular it is finite. Zero can be represented by a one-block trivial list.

Conversely, for any $Y$ finite on its faces, $\mathrm{cl}([Y])$ is the image under $j$ of a group homology class represented by its single bar simplex relative to finite subgroups. The rank on the right of (1) can grow with the number and multiplicities of the input words.

## 2. Finite tuples

We first record an all-characteristic replacement for ordinary traces. For a representation of a group $\Pi$ and $w\in\Pi$ take the sum of its eigenvalues **as basis vectors** in $\mathbb Q[F^\times]$, with algebraic multiplicity. These formal characters respect short exact sequences, tensor products and restriction. They give an injective map
$$
 K_0(\mathrm{Rep}_{F,\mathrm{fin}}(\Pi))_{\mathbb Q}
                    \longrightarrow \prod_{w\in\Pi}\mathbb Q[F^\times].
                                                                    \tag{2}
$$
Indeed clear denominators in a putative dependence of distinct simples and divide by the greatest common divisor. Mapping the basis vectors to the actual eigenvalues gives, on the **integral** relation, an ordinary trace relation over $F$ with some coefficient nonzero. The image of the group algebra on the sum of the distinct simples is a product of full matrix algebras. This follows by the radical criterion and the structure of finite-dimensional semisimple algebras over an algebraically closed field. Evaluate on one diagonal matrix unit in a block with nonzero coefficient. Since the group elements span their image algebra this is a contradiction.

For a finite quotient the ring on the left of (2) is finite dimensional and reduced. In fact (2) then uses only a finite group of roots of unity and its rational group algebra is a product of fields. Consequently each $f$ in the rational representation ring of a finite group satisfies $f=f^2 g$ for some $g$ in that same ring. For instance the minimal polynomial of $f$ has distinct factors, so inversion on the nonzero factors and zero on the zero factor gives $g$.

Here is a useful filling rule in any $V_N$, $N\ge2$. If $u,v$ vanish on **every** deletion, append a new first arrow. Pull back $u$ by sending it to the first old label and $v$ by sending it to a different old label, fixing all old labels. Multiply these pullbacks pointwise. The face omitting the new label is $uv$. Any other deletion leaves at least one factor omitting that old label, hence zero. If both input systems are finite their pullbacks and product are finite. The same proof allows either factor to vanish just on all but its chosen label.

A Moore cycle $f$ in $V^{\rm f}$ thus bounds there by taking $u=f$, $v=fg$. The normalization theorem replaces any positive-degree cycle by a Moore cycle, including within this subcomplex. In degree zero the inclusion is an isomorphism on homology, both sides being the rank line. This proves
$$
 H_n(V)\ \xrightarrow{\sim}\ H_n(V/V^{\rm f}) \qquad(n>0).           \tag{3}
$$

There is a parallel assertion for the group bar complex, using the subcomplex spanned by tuples generating a finite subgroup. It is the union of the bar complexes of finite subgroups. Each intersection is again the bar complex of a finite group, rationally acyclic after removing degree zero by finite averaging. Any finite union has the same reduced acyclicity, by induction with the exact sequence of chains for the union of two subcomplexes spanned by subsets of the bar basis. Each cycle has finite support. Thus this subcomplex has zero positive rational homology and the same $H_0$ as the full complex. Since the tuple map takes this subcomplex into $V^{\rm f}$, the converse assertion follows by taking the one relative simplex for $Y$.

In (2) the operation $\psi^k$ takes a basis value $[\lambda]$ to $[\lambda^k]$ by the Newton identities in the eigenvalue variables. No choice of a lift into characteristic zero is needed.

## 3. Changing the vertex and multiplying lists

Let $\iota$ interchange the vertices, replacing each arrow by its inverse. Put $C_N=V_N^-$ for its minus eigenspace and $f_D=[D]-[\iota D]$. Set $C_0=\mathbb Q$ with zero differential to and from it. For the empty graph the convention is $f_{(U_0,U_1)}=\dim U_0-\dim U_1$. Also $C_1=0$. We now grade by $N$ itself. Write $C^{\rm f}$ for the finite subcomplex with the same empty term.

The positive bar homology of $V$ is all in $C$. Here is a proof independent of ordinary traces. To each $D$ attach the involutions on $U_0\oplus U_1$ using the arrow in one direction and its inverse in the other. Add a new first edge acting by the identity on this direct sum, with each old edge acting by its involution. This gives a map of exact classes from degree $N$ to $N+1$ which commutes with the old deletions. The new deletion gives $[D]+[\iota D]$ by the two summands. On a Moore cycle the other deletions vanish, proving the assertion. This argument also preserves finite tuples. Thus for $N\ge2$,
$$
                     H_N(C)=H_{N-1}(V),\qquad H_N(C^{\rm f})=0,      \tag{4}
$$
using the bar grading on the right. The operation $D\mapsto f_D$ doubles the class in positive bar homology.

There is an associative chain product
$$
                 C_p\otimes C_q\longrightarrow C_{p+q}.              \tag{5}
$$
For a pair of graphs take the external tensor product on their grid. Collect the spaces at $00,11$ as the even vertex and those at $10,01$ as the odd vertex. For each label use the corresponding involution from the even vertex to the odd vertex. If this list is $Z$, define $f_D*f_L=f_Z$. It is exact in each input. Interchanging either pair of vertices exchanges even and odd, hence changes the sign, proving well-definedness on the indicated eigenspaces. The empty convention gives the unit and handles a factor with a single label as well. Total parity proves associativity. Ordering the first alphabet before the second gives the signed product rule. This is the product of [FREE-PATHS §8](FREE-PATHS.md#8-a-product-and-an-explicit-formula-for-the-two-shifts) in characteristic zero.

We use the alternating projector $\mathrm{Alt}_N$ on the $N$ labels. It commutes with the differential, by grouping permutations by the deleted label and its position. It acts by the identity on homology. For the latter, use Moore cycles. To compare adjacent positions $i,j$, pull back by the relabeling using $i,j,i$ instead. Only the two deletions of $i$ contribute to its boundary, with the same sign, proving that the exchange acts by minus one. Any permutation preserves the Moore condition. This proof works also on the homogeneous group bar complex with simultaneous right multiplication divided out.

## 4. A transpose calculation with one finite direction

On the [four-vertex square complex](TWO-DIRECTIONS.md#1-the-square-complex) use the row-vector convention,
$$
                   a_i d'_j=d_j a'_i\qquad(i\ne j).                  \tag{6}
$$
Here $A,A'$ are the horizontal lists on the two levels, $D,D'$ the vertical lists. Suppose $A$ is finite. Then in $H_N(C)$, for $N\ge2$,
$$
                  [f_A-f_{A'}]=(-1)^{N-1}[f_D-f_{D'}].              \tag{7}
$$
Both differences are Moore cycles, since the omitted opposite arrow gives an isomorphism. The proof explains why the remaining corners cancel.

For a subset $S$ of the ordered alphabet $I$ and $T=I\setminus S$ restrict the square system to $G_S\times G_T$. This is a genuine representation of the product groupoid by (6). Its exact class is a sum of external tensors. Indeed reduce connected components to the two groups. Each simple of their product factors as a tensor, by choosing a simple submodule of the first factor and taking the sum of its translates under the second. That sum is isotypic, is the whole module by simplicity, and the multiplicity space is simple for the second factor. The converse follows by the full matrix image of a simple. This proves the claimed isomorphism of exact class groups, natural under all restrictions. Disconnected empty factors just give separate copies.

Apply the two maps $D\mapsto f_D$ to get
$$
                      \xi_{S,T}\in C_{|S|}\otimes C_{|T|}.
$$
The extreme terms are $(f_A-f_{A'})\otimes1$ and $1\otimes(f_D-f_{D'})$. All proper nonempty $S,T$ have $\xi_{S,T}\in C_{|S|}^{\rm f}\otimes C_{|T|}$. In fact the horizontal list restricted to $S$ is finite at both second vertices, by transport along any arrow of $T$, and finiteness passes to subquotients.

Let $\epsilon(S,T)$ be the sign of listing $S$ first and $T$ next, each in increasing order. In the total tensor complex the following is a cycle,
$$
            \sum_{S\sqcup T=I}(-1)^{|T|}\epsilon(S,T)\,\xi_{S,T}.     \tag{8}
$$
For each missing letter, the two contributions put it back on the left or on the right. Naturality makes the tensors equal after deletion. The tensor differential, including its sign for the second factor, with the shuffle sign gives the same deletion sign in the original order in each case, times the shuffle sign of the survivors. The factor $(-1)^{|T|}$ then makes the two signs opposite.

Subtract the two extreme terms, themselves cycles. The remaining cycle is in the positive parts of $C^{\rm f}\otimes C$, meaning both factors have a nonempty alphabet. These are subcomplexes since $C_1=0$. By (4) and the tensor product formula over a field this cycle is a boundary. Therefore the product (5) of (8) on homology is
$$
                  [f_A-f_{A'}]+(-1)^N[f_D-f_{D'}].                 \tag{9}
$$

It is also zero. For each label independently choose the horizontal involution on all four spaces if in $S$, the vertical one if in $T$, and restrict from total even to total odd as above. Write $Z_{S,T}$ for this list **in the original order**. Its signed class is the product of $\xi_{S,T}$ with the entries returned to that order. This follows by the external tensor decomposition because the operation of collecting the even and odd spaces is exact.

Consequently applying $\mathrm{Alt}_N$ after the product of (8) gives
$$
          \mathrm{Alt}_N\sum_{S\sqcup T=I}(-1)^{|T|}f_{Z_{S,T}}.
$$
The shuffle sign has occurred twice. Now add a single fixed first arrow from the even to the odd space, **the same for every choice**. The all-choices sum with this arrow inserted has that unprojected sum as boundary. Any other deletion pairs two literally identical lists with opposite signs. The spaces have equal dimension by the original invertible arrows. Apply the alternating projector, which acts by the identity on homology. This proves the vanishing of (9) and hence (7). No commutation of $a_i$ with $d_i$ was used.

## 5. Converting a cycle

Work first in homogeneous bar chains, using actual $N$-lists of group elements modulo simultaneous right multiplication. Replace $z$ by $\mathrm{Alt}_N z$ and clear denominators by a positive integer $c$. Alternation gives zero on every separate deletion since each signed face is the same after the surviving positions are ordered. Use the resulting integral representative. Expand it into positive and negative copies. There are equally many, say $l$ each, by any one deletion. Put the positive lists in the blocks of $D$ and the negative ones in the blocks of $D'$.

For each $i$ pair the copies after deleting $i$. They are equal as bar tuples of length $N-1$, so for each matched pair $u,v$ there is **one** matrix $g$ with
$$
                          D'_{j,v}=D_{j,u}g\qquad (j\ne i).
$$
Take $a_i$ to be the matching block permutation with identity blocks, and $a'_i$ the same block permutation with blocks $g$. This proves (6). The list $A$ is finite and omitting any label $j$ identifies the remaining list of $A'$ with that of $A$ by $D_j,D'_j$. Normalize the two block sums separately by simultaneous right multiplication so that $D_0=D'_0=1$, choosing the matching blocks after this normalization. Then $a'_i=a_i$ for all $i\ne0$.

Apply (7) and use (4) to divide the two differences by two. The class of $D-D'$ is $c\,j_r([z])$. The relative class of $A-A'$ is the negative of that of $Y=A'$, and (3) identifies the absolute classes. This proves (1).

## 6. The representation ring tested by a finite-face simplex

Fix a group $\Gamma$ with a list of $n$ generators and let $P_n\to\Gamma$ be the resulting quotient of the free group. Require the images of all the proper face groups to be finite. For instance take the group generated by the inhomogeneous tuple in (1). By applying (3) to all representations we get an additive map
$$
       \beta:K_0(\mathrm{Rep}_{F,\mathrm{fin}}(\Gamma))_{\mathbb Q}
                    \to H_n(V).
$$
It commutes with the Adams operations and is zero on finite representations. It satisfies
$$
             \beta(uv)=\dim(u)\beta(v)+\dim(v)\beta(u).               \tag{10}
$$
In particular this test factors through the quotient of the augmentation ideal by its square. The augmentation is dimension.

Here is a proof including the correction needed before multiplying cycles. Given finitely many representations of $\Gamma$, let $\Gamma_0$ be their joint matrix image. Choose a finite quotient $Q$ of $\Gamma_0$ injective on each of the finitely many face subgroups. To do so take the ring generated by all generator entries and inverse entries over the prime ring. For each nonidentity element of those finite subgroups invert a nonzero entry of its difference from the identity. A maximal ideal of the resulting nonzero finitely generated ring has finite residue field. This follows from the field form of the Nullstellensatz in positive characteristic. In characteristic zero a residue field of characteristic zero would be a finite extension of $\mathbb Q$ by the same theorem after adjoining $\mathbb Q$. Finitely many algebraic generators and their specified inverses are integral away from finitely many primes, so cannot generate that field as a ring.

Let $e$ be the regular representation of $Q$ divided by $|Q|$. It satisfies $e^2=e$ and has dimension one. On each face, $e u=\dim(u)e$ by the tensor identity for the regular representation. This works over $F$ even if its characteristic divides $|Q|$, since the scalar division is on rational classes. Hence
$$
                            C(u)=e(u-\dim u)
$$
is a Moore cycle when evaluated on our tuple. Also $\beta(eu)=\beta(u)$. Indeed in the relative complex $V/V^{\rm f}$ the simplicial ring $V^{\rm f}$ acts by multiplication. The action on homology by an element in the same simplicial degree on a Moore cycle depends just on its class at a vertex. To verify directly, let $a$ be a relative Moore cycle and $v$ a finite list on the same labels. For each $i$ and $l$ put two adjacent copies of position $i$ in $a$. In $v$ insert a new position **before** $i$ with value the $l$th original arrow. Multiply these lists. All faces of this product except the two repeated positions are zero in the relative complex. The two faces give $va$ and the product with the value at position $i$ changed to that at $l$, with opposite signs. Extend linearly. Repeating with a single fixed $l$ shows $[va]=\dim(v)[a]$. The relative product is well-defined because finite lists form a subring. This proves the claim for $e$.

By §2 the pointwise product $C(u)C(v)$ bounds. Expanding it and using $e^2=e$ proves (10). The same proof shows that for different choices of finite quotient the homology class of $C(u)$ is always $\beta(u)$.

## 7. A single exponent test

At the first weight of failure assume the lower-weight hypothesis of [FREE-GROUPS](FREE-GROUPS.md#1-the-test), and $n\ge 2q\ge4$. For each tuple $Y$ supplied by §5 let $L$ be a common multiple of the orders of all the elements of its face groups. One can take $L=\operatorname{lcm}(1,\ldots,l)$ from the block permutations there. Form
$$
               W_q(Y)=\sum_{k=1}^n c_k\,
                   \big(\psi^{Lk}[Y]-\dim Y\big)\in V_N,             \tag{11}
$$
with $c_k$ as in [FREE-GROUPS §1](FREE-GROUPS.md#1-the-test), interpreting a scalar dimension as a trivial representation. Every separate deletion is **zero** by (2). The absolute class is
$$
                       [W_q(Y)]=(-1)^N c L^q\,j(v(z)).              \tag{12}
$$
Indeed use (1) in the relative complex, apply the Adams operations there and return by (3). On the stable image the only eigenvalues of $\psi^k$ have exponents between one and $n$. Thus the moment equations give exactly (12). For an arbitrary finite-face list the converse of §1 gives the same comparison with the class of its one relative bar simplex, without the factor $(-1)^Nc$.

It is therefore sufficient and necessary to prove that (11) bounds on the indicated block lists in all ranks. One can equivalently use every finite-face list. One can also require the test on each of the $\beta$ of §6 in weight $q$. Over characteristic zero (11) gives the function
$$
             \sum_{k=1}^n c_k
                   \left(\operatorname{tr} (Y(w)^{Lk})-\dim Y\right) .
$$
All its proper restrictions vanish before any further correction. The single equation of [FREE-GROUPS §5](FREE-GROUPS.md#5-characteristic-zero) applies directly. There is still no proof that every such function has a finite trace primitive. Passing from finite images on faces to a finite image on the entire list is in general false.
