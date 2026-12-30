# Beilinson–Soulé | The six-label obstruction and Adams projectors

**Research handoff · 30 December 2026**

## Where to start

**For the degree-four search, drop the nine cross-label constraints from the solve.** Only require that the correction have zero ordered endpoint and the right full fifteen-label vector. Section 2 gives a way to restore the nine afterwards. Section 3 describes the entire allowed correction space by changes of a single pentad coordinate. Each such change can be repaired separately with at most 36 reordering terms. This avoids having to match all occurrences with one common path.

**A test to avoid repeating.** Section 3a checks all 108,000 sextuple frames of a specific two-permutation boundary. Affine interpolation in those frames is insufficient even with rational signed mixing. The accompanying code hits a private row with a new nonlinear move while keeping all other contributions off the original 990 forbidden endpoint values. The new contributions still need to cancel.

**For all Adams weights, start from ordinary cycles.** At rank $r$ in degree $d>0$, a rational combination of $d$ block-copy maps gives a primitive class at rank $dr$. A second, independent linear combination of exterior powers selects a prescribed Adams weight. This gives a specific chain to fill with no primitive or eigenvalue test on the input. See Sections 6–7.

These are paper arguments using the models in *Six entries and fifteen symbols in rational weight two* (Six-tuples, §§1–4) and *Adams weights on stable primitive homology* (Stable-weights, §§1, 6–8). I use the screenshot's nine-label grid as the nine edges of a fixed $3+3$ cut. Section 2 also covers the other cubic nine-edge pattern, the triangular prism. The arguments below specify the convention explicitly and derive the relevant lifting statement independently. I have not seen a later source text for the screenshots. The comparison with ordinary rational K-theory is taken as in the supplied papers. The replay tests the formulas and examples. I did not compile a Lean proof of these arguments, establish priority or prove general vanishing.

## 1. The constraints that must survive

Use an infinite field $E$ and rational coefficients, including in positive characteristic. Put

$$
 R_n=E[t_0,\ldots,t_n]_{(t_0,\ldots,t_n)},\quad
 S_n=R_n[T]/(T^2-T-\textstyle\sum_i t_i),\quad
 L_n=\{w\in S_n^\times:w\bar w=1\},\quad \bar T=1-T .
$$

Faces set $t_i=0$. In degree $-1$ use $S_{-1}=E\times E$, with the two factors exchanged, and identify $L_{-1}$ with $E^\times$ via the second residue. In degree zero we have rational functions regular at $0,1$. Write $e$ for the endpoint map, including the induced maps on symbols and configurations. A label is allowed if its residue at $1$ differs from $1$.

Let $A$ be the rational space on allowed labels modulo $[w^{-1}]=-[w]$. Its logarithm $\ell$ takes values in $L\otimes\mathbb Q$ and sends multiplication to addition. Use the free rational space $B$ on ordered projective configurations

$$
 \prod_i x_i=K^3,\qquad \sum_i x_i=K\sum_i x_i^{-1},\qquad
 p_{ij}=x_ix_j/K\text{ allowed},\qquad (x,K)\sim(hx,h^2K)
$$

with all entries and $K$ in $L$. There is **no** permutation relation in $B$. Fix the cut $123\mid456$. Let $N$ be the nine crossing symbols, $U$ the six within-part symbols, and $\Gamma=N+U$ their sum. Each vertex occurs three times in $N$ and twice in $U$, so $\ell N=\ell U=0$. In particular these equations alone do not guarantee any symbol cancellation.

For an endpoint $z$ with $\Gamma z=0$, a lift $b$ with $Nb=0$ requires $Nz=0$. To handle a completely arbitrary $z$, let $J$ average over the ten unordered cuts, using the part containing vertex 1 first, with both parts sorted. Then $NJ=3\Gamma/5$ and $\Gamma J=\Gamma$. Solve the split problem for $Jz$. Lift $z-Jz$ separately by applying $1-J$ to any lift of $z$. Its full sum is zero. Adding back this last term recovers the prescribed ordered endpoint for the original problem, which needs only full cancellation.

## 2. Relative repair of the nine labels

**Claim.** If $b\in B_0$, $Nb=0$ and $\Gamma e b=0$, put $y=Ub$. Then

$$
 y\in\Gamma(\ker e_B)
 \quad\Longleftrightarrow\quad
 y\in U(\ker e_B\cap\ker N).
$$

More generally $\Gamma(\ker e_B)=U(\ker e_B\cap\ker N)$ as subspaces, independently of $b$. The useful part is an explicit conversion of witnesses. It does not show that an arbitrary $y$ with zero endpoint lies in this subspace.

### The relative four cuts

Write $F_h(a)=[ha]-[a]$. Suppose $a,b,ha,hb$ are allowed. First suppose $hab$ is allowed too. Define

$$
 A'=1+h-a^{-1}-b^{-1},\quad B'=1-hab,\quad
 C'=1+h^{-1}-a-b,\quad D'=1-(hab)^{-1},
$$
$$
 K=s\frac{A'+B's}{C's+D'},\qquad
 x=(h,1,aK,bK,s,K/(habs)).
$$

Here $s\in L$ is auxiliary. Multiplication gives $K^3$ and the trace equation is $A'+B's=K(C'+D'/s)$. The involution exchanges $A',C'$ and $B',D'$, so $\bar K=1/K$. Direct expansion gives

$$
 B'D'-A'C'=-\frac{(a-1)(b-1)(ah-1)(bh-1)}{abh}.
$$

This is a unit. At the second residue the quotient $K/s$ is nonconstant as a function of $s$ by this determinant, and $K$ is nonconstant because $B'$ is a unit. The fifteen values are

$$
 h/K,ha,hb,hs/K,1/(abs),a,b,s/K,1/(habs),
 abK,as,K/(hbs),bs,K/(has),1/(hab).
$$

Apart from the labels already allowed, each constraint excludes only finitely many values of the residue of $s$. Also exclude zeros of the numerator and denominator of $K$. Their conjugacy up to a unit takes care of both residues. Every nonzero residue $c$ is realized by $s=\epsilon(1-T+cT)$, where $\epsilon v=v/\bar v$. Thus all choices are valid over an infinite field. If $hab$ fails the residue test, telescope through an auxiliary $b'$ with $b',hb',hab',hb'b$ allowed. This avoids dividing by a vanishing special value.

Use $X_{ijk}$ for the indicated first triple followed by the complementary triple in increasing order. In the following four terms the orders are $135246,235146,145236,245136$. Put

$$
 R(h;a,b)=-\tfrac12\big(X_{135}-X_{235}-X_{145}+X_{245}\big).
$$

All terms have identical $\Gamma$. In the signed cut sum only edges $13,23,14,24$ survive, with coefficients $-2,2,2,-2$ before multiplication by $-1/2$. Consequently

$$
 \Gamma R=0,\qquad NR=F_h(a)-F_h(b).
$$

**Relative feature.** On every face where $h=1$, the ordered terms agree in pairs, so $R$ itself vanishes in $B$ on that face. In particular $eR=0$ whenever $e(h)=1$. All divisions by two in the chain are in $\mathbb Q$. This applies also over fields of characteristic two.

### Both possible regular nine-edge patterns

The nine selected positions in the screenshots need not be identified with the nine marked positions in the older Height-obstruction paper. The conversion works for **either** simple cubic graph on the six vertices. Its complement is 2-regular, hence is either two triangles or a six-cycle. The nine edges are therefore a complete bipartite graph or a triangular prism. This also covers a nine-edge complement of two disjoint perfect matchings.

Here is the rule for an arbitrary relabeling. Let $w_{ij}$ be the indicator of the chosen nine edges. Place entries $1,2,3,4$ of the auxiliary sextuple in positions $i,j,k,l$ respectively, with the last two in the remaining positions. Apply the two swap differences, exchanging the first two entries and exchanging the next two. The result under $N$ is

$$
 (w_{ik}-w_{jk}-w_{il}+w_{jl})\big(F_h(a)-F_h(b)\big).
$$

Divide by this signed integer. For $K_{3,3}$ in Section 1 take positions $(1,4,2,5)$, giving $-2$. For the prism with triangles $123,456$ and bridges $14,25,36$, take $(1,2,4,5)$, giving $2$. The full sum and endpoint arguments are unchanged. Cubicity gives the same product-one identity. In the prism case use the full permutation average in place of the ten cuts when preparing an arbitrary endpoint. The box and repair arguments below apply to either fixed pattern. The coordinates in Section 5 are specifically for $K_{3,3}$.

### Convert any correction one pair at a time

The kernel of the free map $e_B$ is generated by differences $C'-C$ with identical ordered projective endpoints. This follows by choosing one reference lift in each fiber and subtracting it. Compare the nine labels in corresponding positions, say $w_i'$ and $w_i$. Set $h_i=w_i'/w_i$. Then $e(h_i)=1$ and $\prod_i h_i=1$ since the product of crossing labels on either configuration is exactly 1.

Choose a single $\beta\in L_0$ with residue different from $1$ and all $e(w_i)^{-1}$. Set $b_i=\beta\prod_{j<i}h_j$. Then $b_i,h_i b_i,h_i w_i b_i$ are allowed. Put

$$
 p=\sum_i R(h_i;w_i,b_i).
$$

The reference terms telescope since $h_i b_i=b_{i+1}$ and $b_{10}=b_1$. Therefore

$$
 ep=0,\quad\Gamma p=0,\quad Np=N(C'-C).
$$

Skip any unchanged position. At most nine blocks of four reorderings suffice for each difference. The bound concerns the number of ordered terms per move, with no height bound on the auxiliary rational functions.

By linearity, for any $c\in\ker e_B$ there is $p$ with these properties and $Np=Nc$. Hence $c-p$ has zero endpoint, zero nine-label sum and six-label sum $\Gamma c$. Given $\Gamma c=Ub$, the answer is **$b-c+p$**. The reverse inclusion is immediate. The proof compares positions only inside one same-endpoint difference. It places no common-path requirement on labels shared across several configurations.

### What the remaining obstruction actually measures

Let $M=\operatorname{im}\Gamma$. The quotient

$$
 \frac{M_0\cap\ker e_A}{\Gamma(\ker e_B)}
$$

is exactly the endpoint obstruction in the supplied presentation. Indeed, lift an endpoint relation arbitrarily and apply $\Gamma$. Two lifts differ by $\ker e_B$. A zero class means the lift can be corrected to lie in $\ker\Gamma$. Conversely, any numerator vector has a preimage whose endpoint is a relation. This gives the isomorphism with $Z_E/e Z_0$ for $Z=\ker\Gamma$. Every pure reordering is invisible to $\Gamma$, so enlarging only by permutations can never remove a nonzero full residual.

## 3. A complete family of moves in degree four

By Six-tuples, Proposition 2.1, the generating set of $B$ identifies with good normalized pentads $(\infty,0,1,u,v)$. Goodness depends only on the two residues. In the notation $X(u,v)$ the six slopes are $a=\epsilon u,c=\epsilon(1-v),b=\epsilon(1-u),d=\epsilon v,f=1,g=\epsilon(u-v)$. Use

$$
 x=(a,c,acb/g,acd/g,bd/g,bd),\qquad K=acbd/g.
$$

Exchanging $u,v$ exchanges the two slope pairs $(a,c),(b,d)$ up to within-pair swaps. It fixes the third pair. The twelve ratios and three product ratios in the paper go to their inverses as a multiset, giving $\Gamma X(v,u)=-\Gamma X(u,v)$.

An equal-endpoint difference of generators splits through $(u',v)$, which is still good. Thus $\Gamma(\ker e_B)$ is spanned by

$$
 \Gamma X(u',v)-\Gamma X(u,v),\qquad u'-u\in T(T-1)S_0 .
$$

One common three-symbol triangle cancels in the five-term expansion, leaving at most 24 signed occurrences. This bound counts the full difference before the auxiliary repair.

**Over an algebraically closed field there is a smaller parameterization of the change.** Put

$$
 l_a=1-T+aT,\qquad
 g_{a,b}=\frac{l_a l_b}{l_{ab}}
 =1+\frac{(a-1)(b-1)T(T-1)}{l_{ab}},\qquad a,b\in E^\times.
$$

Only columns of the form

$$
 C(u,v;a,b)=\Gamma X(g_{a,b}u,v)-\Gamma X(u,v)
$$

are needed. Indeed $u'/u$ is a unit with both residues 1. Factor the numerator and denominator into linear factors normalized at 0. None vanishes at 1. All the factors are $l_a$ and the products of their parameters agree on the two sides. Repeatedly replace $l_a l_b$ by $g_{a,b}l_{ab}$. The final $l$ factors cancel. Telescope through the resulting multiplicative steps, reversing a difference for inverse steps. Intermediate pentads have exactly the original residues. The multiplier acts on a pentad coordinate in $S^\times$, **without** an extra norm-one requirement. The labels themselves still satisfy that requirement.

This reduction bounds the shape of the multiplier only. The base functions $u,v$ may be complicated. Over nonsplit fields retain the additive move above, or work on algebraic closures when using the rational K-theory reduction in Cubic-bound, Corollary 1.2. Descent of K-classes does not give a descent algorithm for a chosen list of pentad moves.

**Exact finite search.** Form one row per reduced rational function modulo inversion. Fix signs, drop self-inverse symbols, preserve repetitions and include all new rows. Let $C$ be the chosen move matrix and $Y$ the old residual columns. The dimension still visible from the old space is

$$
 \operatorname{rank}[C\mid Y]-\operatorname{rank}C .
$$

For a target $y$ return either $Cx=y$ or a rational row $f$ with $fC=0$, $fy=1$. In the latter case seek a new column pairing nontrivially with $f$, setting its values on fresh rows initially to zero. A different separator may appear at the next stage. The finite-dimensional old space dies in the union iff it dies in some one finite enlargement, by taking a finite basis and uniting its witnesses. This gives no stopping bound.

**Dual version of the open lemma.** Let $f$ be any rational-valued odd function on the allowed rational-function labels. Suppose $f\Gamma X(g_{a,b}u,v)=f\Gamma X(u,v)$ for every good base and elementary multiplier over an algebraically closed field. The argument above gives a well-defined scalar function of the ordered endpoint configuration. What would close degree four is that every such function has the form $\sum_{i<j}F(p_{ij}(1))$ for some odd $F$ on endpoint labels. Indeed this says precisely that the descended functional kills $\ker\Gamma_E$. Extend a functional from the image to the whole endpoint symbol space. Conversely, if the obstruction quotient is nonzero, a nonzero linear functional on it extends to an $f$ as above that fails this conclusion. This is a universal functional equation, with no regularity assumption on $f$. A proof only for algebraic or continuous $f$ would need a further separation theorem.

## 3a. A finite obstruction for both archived permutation families

**On the following rational example, even all sextuple reorderings followed by affine interpolation fail.** This is a restriction on a specified lift family. It gives a concrete test case for enlarging the column dictionary.

Take the alternating boundary of $(\infty,0,1,17,59,137)$. For every deletion $j$ and all $120$ reorderings $h$ of the remaining five entries, use the two pairs in Paired-configurations, Theorem 1.1. In zero-based image notation the permutations are $(0,2,3,4,1)$ and $(1,2,0,4,3)$. Normalize the two pentads separately. The coefficients are $(-1)^j\operatorname{sgn}(h)$ times $1,-2$ respectively, omitting a common rational normalization. This is a deliberately constructed boundary test. It is not a new nonzero K-class or the unprovided live three-copy chain.

The replay checks 1,440 ordered terms with 21,600 label occurrences. At the endpoint each separate family has 360 nonzero signed rows. Together they have zero. Affine interpolation of both coordinates on each pair leaves **5,400 nonzero rational-function rows** after all signed cancellations.

### A larger search with an exact negative certificate

The test then permits arbitrary signed rational mixing in the following larger family.

1. Collect the ordered endpoint sextuples up to projective scaling, permutation and global inversion, recording a minus sign for global inversion. The 150 orbits have 90 total coefficients of absolute value 8 and 60 of absolute value 24. In particular every orbit is needed. This relaxation keeps only one signed total per orbit in place of a prescribed ordered vector.
2. Within each orbit choose **any of the 720 orders** of a representative. Recover the good pair via Six-tuples, Proposition 2.1, interpolate its two coordinates affinely, then compute the full $\Gamma$. Reordering the lifted sextuple afterwards has no effect on $\Gamma$. Inverting the representative gives the negative column, since the recovered two residues exchange and the affine interpolants are conjugated.
3. Identify identical full columns with consistent orientation. In 108,000 choices there are 13,500 distinct columns, 90 per orbit. Each has a row appearing in no other distinct column. In fact 1,440 columns have two such private rows and 12,060 have three, a total of 39,060 private rows.

**Conclusion.** In any zero linear combination of the distinct columns, a private row forces its column coefficient to vanish. Consequently every coefficient must vanish. This contradicts every one of the prescribed nonzero orbit totals. At least one column per orbit must carry nonzero weight before any further moves, so every such mixture leaves at least $2\cdot150=300$ distinct nonzero rows. If the repair starts with such a mixture and then uses only Section 3 single-coordinate differences, each contributing at most 24 rows, at least $\lceil300/24\rceil=13$ nonzero differences are needed. This is a lower bound for that decomposition. It does not bound arbitrary lifts or eliminate nonlinear interpolation, extra configurations with canceling endpoints, or auxiliary frames outside those tested.

**How the equality test works.** For affine interpolation from $u_0$ to $u_1$, its slope is $\epsilon l_{u_1/u_0}$. The function $\epsilon l_c$ has zero $1/(1-c)$ and the conjugate pole, except that $c=1$ gives 1 and $c=-1$ gives the constant $-1$. Reciprocal parameters give inverse functions. Thus a sign bit and signed multiplicities of these free zero/pole pairs determine the rational function exactly. The generator works with the ratios $a/f,c/f,b/f,d/f,g/f$ of the inverse slope map. A second checker recovers the pentad coordinates, visits all 720 orders for every orbit and compares the resulting root divisors and signs. It checks every private row directly from the CSV certificate.

**Practical use.** The next added columns should touch the private rows. Mixing more copies from this affine family alone cannot work. For a fixed old mixture, feed a surviving row to a search over $g_{a,b}$ changes or extra good pairs. Matching one such row is only a necessary filter. The new rows must close as well.

### An explicit way to hit any chosen old row

There is a stronger constructive alternative to guessing a multiplier. Fix a finite forbidden set of endpoint labels, closed under inversion, containing the current support. Given distinct allowed $w,w'\in L_0$ with the same residue $a$ at 1, set

$$
 \theta(w)=T+(1-T)w,\qquad
 u=c\theta(w),\qquad u'=c\theta(w'),\quad c\in E^\times .
$$

Then $\epsilon u=w,\epsilon u'=w'$ and $u,u'$ have identical pairs of residues $(c/a,c)$. Use the same $v$ in $X(u,v)$ and $X(u',v)$. For generic choices the difference $\Gamma X(u',v)-\Gamma X(u,v)$ is

$$
 [w]-[w']+\text{at most 22 other signed occurrences},
$$

where **every other occurrence has endpoint outside the forbidden set**. This follows directly from the five triangles in Six-tuples §2. In the first triangle the other labels have residues $b=(1-c)/(1-c/a)$ and $b/a$. Both vary nontrivially with $c$ since $a\ne1$. Choose $c$ to avoid the finitely many forbidden values and unit failures. The $v$ triangle cancels. Set $d=v_1/v_0$, $c'=(1-v_1)/(1-v_0)$ and $g=(c-v_1)/(c/a-v_0)$. In the other three triangles the variable factors, up to constants and inverses, are among $d,g,g/d,d/c',g/c',c'$. Each is nonconstant in the two free residues $v_0,v_1$ because $0,1,c$ and $0,1,c/a$ are distinct within each triple. Avoiding finitely many polynomial zero sets is possible over an infinite field. Lift $v$ by affine interpolation. Goodness holds on both sides by the residue tests.

Consequently any finite endpoint-zero residual can be moved completely off its old endpoint support. Orient each inversion orbit consistently and subtract a reference label in the same fiber. A self-inverse endpoint permits the expression $[w]=([w]-[w^{-1}])/2$. Apply the construction to these differences and use Section 2 to preserve the nine. **This supplies an escape from every fixed finite list of rows, but no proof of termination.** It also rules out any nonzero obstruction functional on $\ker e_A$ induced by a functional supported on just finitely many endpoint fibers that annihilates every move. A genuine dual obstruction must survive the creation of new fibers.

## 4. A simultaneous test in every simplicial degree of weight two

Let $C_n(V)=\bigcap_{i=0}^n\ker d_i$ for an augmented simplicial vector space, using the augmentation at $n=0$. These are the cycles in the normalized convention where the differential is $d_0$ and all $d_i$ for $i>0$ vanish on normalized chains. Normalization is exact. Explicitly, to normalize a lift of a normalized element, successively replace $x$ by $x-s_{i-1}d_i x$ for $i$ descending from the top index to 1. This preserves the image, kills the chosen face and keeps the later faces zero.

### Restoring nine while fixing every face

Let $P$ be the span of permutation differences in $B$ and $W=\ker\ell\subset A$. Then $N:P\to W$ is onto at every level, including the augmentation. To see this, quotient $A$ by $N(P)$. The four cuts show that $F_h(a)$ in this quotient is independent of every admissible choice of $a$, using the auxiliary bridge if necessary. This defines an additive function $F$ of $h$ by taking a fresh baseline and telescoping. For any allowed $a,b$, the identity $F_{b/a}(a)=[b]-[a]$ shows $[a]-F(a)$ is constant. Inversion negates it, so it is zero over $\mathbb Q$. This gives the inverse to the induced logarithm, proving surjectivity onto $W$.

The augmented $W$ is acyclic. Here are the details needed for this particular use of normalized chains.

* For $R,S$ lift coefficients by the shift $t_i\mapsto t_{i+1}$, leaving the basis $1,T$ of $S$ in place. This additive shift is a section of $d_0$ and intertwines the other faces with the old ones, including at the augmentation. It preserves the two residues. It need not preserve multiplication. On a unit with all faces 1 the shifted unit has $d_0$ equal to the original and the other faces 1. Units lift at the augmentation as well. Thus the simplicial unit groups are augmented acyclic. The degreewise exact sequence $1\to R^\times\to S^\times\xrightarrow{\epsilon} L\to1$ gives the same conclusion for $L\otimes\mathbb Q$. A section on sets sends $w$ to $T+(1-T)w$, whose ratio to its conjugate is $w$.
* The same section, followed by the additive shift and $\epsilon$, gives a cone on the free space on allowed labels. It preserves allowedness and satisfies the face identities. Passing to the odd direct summand via $(1-\mathrm{inv})/2$ gives acyclicity of $A$ even if the cone itself does not commute with inversion. The log map is onto because every unit in $L$ is a product of two allowed units by fresh residue avoidance. The long exact sequence now gives the assertion for $W$.

For $w\in C_n(W)$ take a normalized filler in $W_{n+1}$, lift it via $N:P_{n+1}\to W_{n+1}$ and normalize the lift. Taking $d_0$ gives $p\in C_n(P)$ with $Np=w$. In particular, applying this to $w=Nc$ proves

$$
 \Gamma C_n(B)= U\big(C_n(B)\cap\ker N\big)\qquad(n\ge0).
$$

This argument restores all the faces at once. There is no assumption that a separate solution at each face admits a compatible lift.

### Generators for the all-face-zero corrections

For good $z=(u,v)$, take a partition of $\{0,\dots,n\}$ into nonempty parts $I_1,\dots,I_s$. Choose increments $h_j$ each in just one coordinate of $S_n^2$, divisible in that coordinate by $\prod_{i\in I_j}t_i$. Use the signed box

$$
 \sum_{J\subseteq\{1,\ldots,s\}}(-1)^{s-|J|}
       X\left(z+\sum_{j\in J}h_j\right).
$$

All vertices have the original residues. Every face kills a direction, hence kills the box. **These boxes span $C_n(B)$, with at most $2^{n+1}$ vertices per box.**

To prove spanning, work in one endpoint fiber. On the coefficients of $1,T$ let $e_i$ set $t_i$ to zero while retaining the other names. These commuting additive idempotents split each coordinate into slots indexed by $J\subseteq\{0,\dots,n\}$, via $\prod_{i\in J}(1-e_i)\prod_{i\notin J}e_i$. The empty slot is fixed by the endpoint. A slot indexed by $J$ is divisible by $\prod_{i\in J}t_i$, since the corresponding principal ideals intersect in their product in the localized polynomial ring. Face $i$ forgets slots with $i\in J$ and reindexes the others bijectively.

The free vector space on the resulting finite product of sets is the tensor product of their free spaces. In each nonempty slot use the basis $[0]$ and $[x]-[0]$ for $x\ne0$. Face $i$ kills a basis tensor exactly when one active difference has $i\in J$. On all other basis tensors this face is a bijection onto the face basis, so hidden linear cancellations create no extra kernel. The common kernel is spanned by tensors whose active masks cover every index. Retain a minimal covering subfamily and expand the other differences into the base point. Every retained mask has a private index, so there are at most $n+1$ of them. Assign each index to a covering mask, retaining the private ones. This gives the partition and the displayed box.

The augmented $B$ is acyclic by shifting the two coordinates on its pentad generators, as in Six-tuples §4. In $M=\operatorname{im}\Gamma$ the normalized boundaries in degree $n$ are exactly $\Gamma C_n(B)$. One inclusion fills the cycle in $B$, and the other lifts a normalized filler from $M$ to $B$ and takes $d_0$. Thus the remaining assertion at weight two is exactly

$$
 C_n(M)=\operatorname{span}\{\Gamma(\text{boxes in degree }n)\}.
$$

In fact the quotient of the left side by the right side is $H_n(M)\simeq H_{n-1}(\ker\Gamma)$, identified with $K_{4+n}^{(2)}(E)$ by the supplied comparison. The box theorem supplies the right side. It does not construct an all-face-zero preimage for an arbitrary cycle on the left. Degree one now has just single increments divisible by $t_0t_1$ and rectangles with one $t_0$ and one $t_1$ increment. Both increments may be in the same coordinate.

## 5. A second coordinate system for the elliptic obstruction

For the fixed cut use $r_i=p_{jk}$ on the opposite edge of the first triple and $s_j=1/p_{lm}$ on the opposite edge of the second triple, using local indices $1,2,3$ on each side. Then

$$
 P=\prod_i r_i=\prod_j s_j,\qquad
 \prod_i(1-r_i)=\prod_j(1-s_j),\qquad p_{i,3+j}=s_j/r_i.
$$

Indeed putting $A_0=x_1x_2x_3$ and $B_0=x_4x_5x_6$ gives $A_0B_0=K^3$. Scale by $K/B_0$ to obtain exactly $x=(P/r_1,P/r_2,P/r_3,s_1,s_2,s_3)$ and $K=P$. In these coordinates the trace equation is the second product equality after expansion. These formulas are reversible, subject to all within and cross labels being allowed.

Consequently $U=\sum_i[r_i]-\sum_j[s_j]$ and $N=\sum_{i,j}[s_j/r_i]$. If $R,S$ denote the sums of the corresponding group basis elements in $\mathbb Q[L]$, the odd image of $(S-1)(R^*-1)$ is exactly $\Gamma$, where star inverts basis elements and the identity term is discarded. This last notation is used only for the displayed allowed expansion. It also exposes a pitfall. Two triples with the same two products have the right geometry, but $U$ is the difference of their **formal distributions**. An equality of products alone cannot give $U=0$. An obstruction to choosing one common path on a fixed curve does not exclude moves through other pentads.

## 6. A second route through ordinary stable homology

Work over any field $F$, with rational group homology. Assume $d\ge2$ and $r\ge1$. There are two independent operations to perform. The first extracts primitives for block sum. The second selects an Adams eigenspace. In the donor file StableWeight.lean, the word Weight means number of positive-degree product factors. Confusing the two would incorrectly turn its lemma killed into Beilinson–Soulé vanishing.

### A finite-rank primitive formula

Let $D_m:GL_r\to GL_{dr}$ place $m$ copies of $g$ on the diagonal and fill the remaining blocks with identities. On an arbitrary homology class $x$ of degree $d$ set

$$
 E_{d,r}x=\sum_{m=1}^{d}(-1)^{m-1}\frac{\binom dm}{m}(D_m)_*x .
$$

This is already primitive **at rank $dr$**. On a primitive input it equals the ordinary stabilization. Thus for the vanishing test we may start with every ordinary cycle, without a separate primitive witness.

**Proof.** In any positive degree $j\le d$, $m\mapsto (D_m)_*a$ on $0,\ldots,d$ is a vector-valued polynomial of degree at most $j$ with zero constant term. Factor through the $d$-fold diagonal to $GL_r^d$. Use the rational Künneth decomposition by the subset of factors having positive homological degree. Resetting the last $d-m$ inputs to the identity kills precisely the terms whose positive support meets those inputs. After block assembly the surviving contributions of the same support size agree by permuting the factors, naturality of the diagonal and conjugacy of block permutations. Koszul signs are included in the permutation of the cross products. Grouping by size therefore gives a sum of $\binom{m}{k}v_k$, $1\le k\le j$.

Apply the reduced diagonal to $(D_m)_*x$. By naturality and Künneth it is a sum of tensor products of two such polynomials, in positive degrees $j,d-j$. Each product has degree at most $d$ and no linear term. Interpolation at $0,\ldots,d$ extracts the coefficient of $m$ with exactly the weights above for the nonzero nodes. The reduced diagonal of $E_{d,r}x$ vanishes. For a primitive $x$, the iterated diagonal contains only one occupied factor, yielding $(D_m)_*x=m(D_1)_*x$. This proves both claims.

**Shorter formalization using existing Lean statements.** The homogeneous chain model already contains level_all, level_double and prim_level_one in [Slat/Level.lean](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Slat/Level.lean#L225-L251). Starting with degree $d$, for $j=d,\ldots,2$ apply

$$
 x\longmapsto\frac{D_*x-2^j S_*x}{2-2^j}
$$

with $D$ doubling and $S$ padding into the same doubled rank. The block swap supplies the conjugator required by level_double. Each step drops one level and preserves primitive inputs up to padding. This gives a second sufficient construction at rank $2^{d-1}r$. The direct interpolation proof above keeps the target at $dr$ and requires the finite Künneth argument. The existing [simulate and reach](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Stable/Model.lean#L84-L132) state detector conclusions. A detector equality alone supplies no bounding chain.

## 7. Explicit Adams weight selection by exterior powers

Let $x$ be primitive in degree $d\ge2$ at rank $R$, and let $v_k$ be the stable image of $(\bigwedge^k)_*x$. Then $v_1$ is the stable class of $x$ and $v_R=0$ by the rank-one result in Stable-weights. Take $v_0=0$. Define

$$
 H_x(m)=\sum_{k=1}^R(-1)^{k-1}\binom{m+R-k-1}{R-1}v_k,
 \qquad \Pi_{q,R} x=[m^{q-1}]H_x(m).
$$

The binomial is the polynomial in $m$ given by the falling product divided by $(R-1)!$. The formula uses only rational scalars, even for an input field of positive characteristic.

**Claim.** These are the individual stable Adams components. More precisely $H_x(1)=v_1$, $H_x(0)=0$ and $\Psi H_x(m)=2H_x(2m)$. Hence the coefficient of $m^{q-1}$ has eigenvalue $2^q$. The sum of the coefficients is $v_1$. Since the eigenvalues are pairwise distinct, the components are unique. In particular these formulas depend only on the stable primitive class, and $\Pi_{q,R}=0$ for $q>R$.

**Proof directly from the supplied equation (7.1).** Write $P(t)=\sum_{k=1}^R v_k t^k$. The paper's scalar identities imply the vector identity by separation by linear functionals. With $F(t)=P(t)/(1+t)^R$ this reads

$$
 \Psi F(-t^2)=F(-t)+F(t).
$$

Expanding the denominator gives $[t^m]F(t)=(-1)^{m-1}H_x(m)$ for every positive integer $m$. For $m<k$ the binomial in that summand is zero. Compare coefficients of $t^{2m}$ to get $\Psi H_x(m)=2H_x(2m)$. It is a polynomial identity by rational interpolation. At $m=1$ only $k=1$ contributes, and at $m=0$ only the rank-one determinant term could contribute. This proves the claim. In Lean this can be done for each functional in the project's Reduced.Short relation using the actual exterior coefficients from Fields.short_law. Do not silently use the rational-algebra-only declaration of Stable.object for arbitrary positive-characteristic fields.

### Weight two becomes particularly simple

For $1\le k<R$ the falling product has one zero factor at $m=0$. Differentiation gives

$$
 \boxed{\displaystyle
 \Pi_{2,R} x=\frac1{R-1}\sum_{k=1}^{R-1}
           \frac{(\bigwedge^k)_*x}{\binom{R-2}{k-1}}}
 \qquad(R\ge2).
$$

All terms are understood in the stable group. For example, at rank 4 this is $\tfrac13 v_1+\tfrac16 v_2+\tfrac13 v_3$. The simplification uses the vanishing of the determinant contribution on the primitive class. It does not assert a determinant identity on arbitrary chains.

**A parity reduction.** Write $\theta(g)=(g^{-1})^{\mathsf T}$. The usual complementary exterior-power pairing identifies $\bigwedge^k\theta$ with $\det^{-1}\otimes\bigwedge^{R-k}$. On primitive input the tensor rule leaves $v_{R-k}$ because the determinant contribution has rank one and vanishes in this degree. The scalar polynomials $b_k(m)=(-1)^{k-1}\binom{m+R-k-1}{R-1}$ satisfy $b_{R-k}(m)=-b_k(-m)$ for $1\le k<R$. Thus $\Pi_{q,R}(\theta_*x)=(-1)^q\Pi_{q,R}(x)$. One may first pass to the matching parity and pair the complementary exterior terms. This does not imply the even part vanishes.

### A chain test with no eigenvalue premise

For fixed $q\ge2$ and $d\ge2q$, let $z$ run through **all ordinary rational bar cycles** of degree $d$ on all $GL_r(F)$. Set $R=dr$. Form the chain

$$
 \mathcal T_{d,q,r}(z)=
 \sum_{k=1}^{R-1} [m^{q-1}]b_k(m)\,
     (\operatorname{pad}\circ\bigwedge^k)_*
     \left(\sum_{a=1}^d(-1)^{a-1}\frac{\binom da}{a}(D_a)_* z\right).
$$

Each exterior representation is padded to the same rank $\binom{R}{\lfloor R/2\rfloor}$. This is an upper bound for forming the chain. Filling may require further stabilization. There are at most $d(R-1)$ map terms before simplification, and the matrix ranks can be expensive. In degree four the inner coefficients are $4,-3,4/3,-1/4$.

The stable primitive vanishing statement at $(d,q)$ is **equivalent** to every displayed chain bounding after some finite padding. In one direction the chain represents precisely a class of that weight. A class zero in a filtered colimit of homology groups dies at a finite stage. In the other direction start with any class of that weight, choose a finite-stage primitive representative, use Section 6 to preserve it and Section 7 to project it to itself. For all fields the project's reduction to algebraic closures of finitely generated fields may be used. The rank and support of an eventual filling remain unbounded here.

This formulation separates building a test cycle from proving it bounds. For a finite source family, a useful stronger certificate is a linear map $h$ on its cycle space into chains one degree higher with $\partial h=\operatorname{pad}_*\mathcal T$. Existence at some common finite stage is equivalent to filling a basis. For a universal proof, the source family must be arbitrary. Sampling cycles of bounded length is insufficient.

## 8. What can be reused in Lean

The replay's Sources.md and sources.csv contain **41 checked ranges in 29 repository paths** at three pinned commits. One file is duplicated across repositories. I searched the available Lean trees by topic and inspected selected statements. The source checks neither rebuild the repositories nor claim exhaustive coverage of the mathematics.

| Task | Use this source | What has to be proved here |
|---|---|---|
| Combine occurrences | [Zeta23 push_total](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L101-L135) and [gln exists_slots](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/GaloisFields/LFunctions/Matchings/DoubleCounting.lean#L128-L152) | Preserve distinct signed occurrences until the actual rational-function push. The stronger route theorem needs separation. The slots theorem requires an existing matching. |
| Quotient the old space | [Zeta23 quotient_image_filtration](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Common/QuotientImageFiltration.lean#L14-L34) and [irredundant span](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Common/ValuationQuotientCompatibility.lean#L18-L48) | Use the actual preimage of the correction space. A failed finite test gives only a finite separator. |
| Write the matrix correctly | [math finiteCombination_kernel_image](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Progressions/Linear/SpanKernelGenerators.lean#L115-L138) and [normalized lifts](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/SecondNeighborhood/KernelBasisLifts.lean#L51-L103) | Account for the coverage hypothesis before treating pivot columns as complete. |
| Normalize simplicial corrections | [gln Dold–Kan naturality](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/GammaSpaces/Duality/PerfectSimplicialModules.lean#L9-L29) and [finite differences](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/LinearMethod/Purity/LeadingForms/MixedDifferences.lean#L55-L76) | Supply the augmentation, the compatible face maps and the slot decomposition. The analytic hypotheses about leading forms play no role. |
| Avoid circular exactness | [math cycle lift](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/DeRham/Comparison/DoubleComplexComparison.lean#L53-L64), [boundary reflection](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicTopology/DeRham/Comparison/DoubleComplexComparison.lean#L89-L101), [gln stair](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AlgebraicGeometry/CurvesAndAbelianSchemes/Theorems/HomologicalAlgebra/DoubleComplex/VanishingOfExactColumns.lean#L85-L91) | Exactness of the auxiliary columns is an input. Prove it for $B,A,W$ as in Section 4. Assuming it for $M$ would assume the desired conclusion. |
| Build primitive inputs | [math level_double](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Slat/Level.lean#L225-L251), [simulation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Stable/Model.lean#L84-L132), [mixed-span lemma](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/StableWeight.lean#L65-L108) | Start with the descending level proof, then implement the smaller-rank formula by finite Künneth. |
| Select Adams weight | [exterior coefficients](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/PolyRep/Lambda.lean#L136-L166) and [character rule](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Stable/Stable.lean#L181-L212) | Use the project's all-field character comparison and equation (7.1). Prove the coefficient recurrence and the positive weight-two formula. |
| Distinguish the K-models | [telescope step](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/StableTelescope.lean#L157-L182), [stage additivity](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/StableWeight.lean#L316-L346), [descent](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/StableExtension.lean#L525-L548), [model scope](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/Model.lean#L10-L23) | First identify stable primitive homology with the rational telescope. The comparison to conventional Quillen K-theory and its Adams operation is a further obligation. |

### A precise comparison to target first

Here is a paper-level route for positive homological degrees, in the donor's convention $i=-d$. Let $H$ be ordinary stable rational $GL$ homology under padding, $I=H_{>0}$ with multiplication by block sum, and $Q=I/I^2$. The diagonal and Künneth give its connected graded bialgebra structure. In $H$ the maps of $m$ repeated blocks are the convolution powers of the identity, so they respect block multiplication by a block permutation. Their positive-degree values are polynomial with zero constant term by the argument of Section 6. Extracting the coefficient of $m$ therefore kills all products of two positive classes. On $Q$ the $m$-copy map equals multiplication by $m$, since every term with two occupied blocks is decomposable. Thus extraction gives a section $Q\to I$ with primitive image and is identity on primitives. This identifies $Q$ with the stable primitives. Equality with the colimit of finite-stage primitive kernels uses filtered exactness and cofinal padding in both factors.

The donor dyadic telescope has transition $c_aD+c_bS+c_cZ$ followed by permutation averaging, with $2c_a+c_b=1$ by [the coefficient identity](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/StableTelescope.lean#L34-L55). For general linear groups permutation conjugation acts trivially and the trivial map vanishes in positive degree. The maps to $Q$ are block additive on every common source by the diagonal decomposition. Hence [BlockAdditive.desc](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/StableExtension.lean#L525-L548) produces a map from the telescope to $Q$. Conversely [stage_stabilize and stage_blockAdditive](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/StableWeight.lean#L316-L346) yield maps from the dyadic stages compatible with ordinary padding. They kill positive block products by applying block additivity to the two projections on a product group and a mixed cross class. These maps descend through $Q$. The composites agree with the identity on the generating stage images in both directions. Dyadic ranks are cofinal. This argument uses the identification of the two chain conventions, including naturality under block maps, which still needs a Lean implementation.

On $Q$ the difference of tensor square and twice exterior square is block additive. The tensor square of $V\oplus W$ has two mixed copies of $V\otimes W$ and the exterior square has one. On indecomposables, block sum becomes addition, so these cancel. This gives compatibility with the chosen operation on primitives. The [local-ring quasi-isomorphism](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/RingsTrace.lean#L557-L563) lands in the donor's exact-category model via [StableIso](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/StableStatement.lean#L45-L54). [The model specification](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/KTheory/Model.lean#L10-L23) expressly leaves comparison with other definitions outside its scope. A formal comparison with Quillen's plus construction and the conventional Adams operations is still required if those are the end statement.

## 9. Replay and next proof obligations

**Verified computations.** The rational-function replay checks the determinant, trace, norm and product symbolically. One same-endpoint move has 24 nonzero full rows and 16 nonzero crossing rows. Eight four-cut blocks clear the latter, leaving the full vector unchanged. A reversed sign is rejected. The triangular-prism version of the same example uses seven four-term blocks. The separate nonlinear test in Section 3a hits the first private row with $(c,v_0,v_1)=(2,2,3)$. Of its 24 nonzero rational rows, just the requested row and its reference lie over the 990 forbidden values. An independent six-deletion example compares naive linear endpoint interpolation with coherent deletions of one six-point lift. The naive vector has 72 residual rows. All rows together give a $108\times6$ correction matrix of rank 6. A separator exists after five columns and fails after adding the sixth. These are constructed examples with known solutions. The solver also checks a planted residual with nonzero endpoint. The projector script checks exact scalar identities up to degree or rank 32, including 11,440 eigen-coefficient equalities. Its Boolean slot tests cover degrees 0, 1 and 2. They check the combinatorics in finite toy fibers.

**Priority for the next run**

1. Implement or independently verify the universal correction conversion of Section 2. Run the existing two-permutation examples through Section 3 with their actual rational functions. The screenshots supply counts and claims, without those exact current input chains. The replay supplies an archived-family boundary and independent repair examples.
2. Seek a general theorem for the dual functional equation or for the span of the one-coordinate columns. A valid certificate must include fresh labels and preserve the ordered endpoint. Do not require a fixed lift of a shared elliptic label.
3. For $K_5^{(2)}$, test the two degree-one box families separately and jointly. Prove the equalities of actual face restrictions. Rank failures relative to a fixed support may disappear on enlargement.
4. Independently formalize the projector from (7.1). The central remaining all-weight target is a bounding chain for $\mathcal T$ after finite padding on arbitrary cycles. The comparison work is independent of that existence question.

**Status.** The reordering repair, the relative generator descriptions and the projector formulas reduce three construction problems. The general six-label span, the higher weight-two box span, the all-weight filling theorem and the end-to-end formal comparison remain open in this handoff.

