# When do extension points save six-point terms?

**1 January 2027 · Proof and finite computations for review.** Write $P_j(K)$ for alternating rational lists of $j$ distinct points on the projective line modulo projective transformations, and $d$ for alternating deletion, starting with a plus sign. A row is an unoriented orbit with no odd stabilizer, with a choice of positive ordering. A column is the boundary of a six-tuple, expressed in the pentad rows. We count columns with nonzero rational coefficients. Combining proportional columns cannot increase this count.

For $K=\mathbb F_q$, let $B_n(q)$ be the largest minimum number of columns **over the algebraic closure** needed to fill a cycle written as at most $n$ signed pentads over $K$. Here are three results.

* Every rational cycle over every field of order at most 32 has the same minimum over every extension. The table in §3 gives $B_n(q)$ for **every** $n$ in this range of $q$.
* For every finite field, as $n$ grows with $q$ fixed, $B_n(q)$ eventually equals the dimension of the cycle space over the base field.
* The bound by the number of occupied pentad rows used for the first result **fails** over $\mathbb F_{41}$. The three-row example in §4 needs four columns even over the algebraic closure. It uses 17 signed input terms.

These results leave open the fixed-$n$, growing-$q$ bound in [the counting argument](Forest.md). Only the abstract descent steps described in §5 have Lean proofs.

## 1. Restricting the rows

Fix a field extension $K\subset E$. A tuple is **defined over $K$ up to projectivity** if it can be transformed into points of $\mathbb P^1(K)$. Call such a tuple a base tuple. Normalize three entries to $\infty,0,1$. Every other entry must then belong to $K$. The choice of frame does not matter because the change between two such frames is defined over $K$. In particular two base lists of length at least three cannot acquire a new identification or an odd stabilizer after extension. Each $P_j(K)$ for $j\ge3$ is a coordinate subspace in the chosen orbit bases.

**Two faces suffice.** If two different deletions of a six-tuple give base pentads, choose three of the four common points as frame. The first face puts five points over $K$, the other puts the remaining point there too. Consequently any column from a nonbase tuple projects onto **at most one base row**. This projection just erases the other coordinates. We do not assume it commutes with the differential.

Suppose a solution uses $b$ base terms and $t$ nonbase terms. Subtract the base boundaries from the target $z$. The remainder $v$ is a base cycle. By projection it has at most $t$ nonzero coordinates. Hence the following finite test suffices to show that no extension saves any terms.

> Every base cycle $v$ can be written as a sum of at most $|\operatorname{supp}v|$ scaled base columns.

Indeed replace the nonbase terms by that expression for $v$. If the test holds only through support $t_0$, the conclusion still applies to every solution using at most $t_0$ nonbase terms. In particular a one-term filling of any nonzero cycle always descends by the [single-pentad argument](Single.md).

For a finite field let $A$ be the base column matrix, $Z=\ker(d:P_5\to P_4)$, $h=\dim Z$. The averaged cone on the finite projective line gives $\operatorname{im}A=Z$. Explicitly average the operation of prepending a point over every point of the line, treating repeats as zero. It commutes with the group and satisfies $dH+Hd=1$ by cancellation. One may keep just $h$ independent columns. Thus for the test above we only need coordinate subsets $I$ of size $t<h$. For each, the checker finds a single set of $t$ independent columns whose span contains the whole subspace $Z\cap\mathbb Q^I$. This also suffices when that subspace is zero. Conversely over $\mathbb Q$ a finite union of proper linear subspaces cannot cover a vector space, so the subspace test is equivalent to the pointwise test.

## 2. A sharp bound with the field fixed

Let $N$ count the nonzero row directions and the distinct nonzero column directions together, allowing duplicates between the two lists. A projected length-$m$ filling lies in a span of at most $m$ directions among these $N$, by §1. If $h>0$, the spans with $m=h-1$ cut proper subspaces of $Z$. Their union misses some integral cycle. This proves eventual equality with $h$, since the cone gives the upper bound. For $h=0$ every value is zero.

There is an explicit, usually very large, cutoff. Choose $h$ independent actual base boundaries. In their coordinates, each of at most $L=\binom{N}{h-1}$ unwanted spans is contained in the zero set of a nonzero linear form. The product has degree at most $L$ and cannot vanish everywhere on $\{0,\ldots,L\}^h$ by interpolation. The resulting integral cycle uses at most $6hL$ signed pentads. Thus $n\ge6hL$ suffices. This argument also applies if the test of §1 fails.

## 3. Exact values through 32

For each field, **count the entries in the last column that are at most $n$**, with repetitions. For example $B_3(25)=2$, $B_{10}(25)=2$ and $B_{11}(25)=3$. The profile uses $\ell^1$ length before collecting orbits. Equivalently one may enumerate integral row vectors of norm at most $n$, since each is realized by that many signed lists and collection only decreases the norm.

| $q$ | Nonzero pentad rows | $h$ | First lengths reaching $1,2,\ldots,h$ |
| --- | ---: | ---: | --- |
| 2, 3, 5 | 0 | 0 | none |
| 4, 7, 8, 9 | 1 | 0 | none |
| 13 | 2 | 0 | none |
| 11 | 2 | 1 | 6 |
| 16 | 4 | 1 | 6 |
| 17 | 3 | 1 | 5 |
| 19 | 5 | 2 | 4, 8 |
| 23 | 6 | 3 | 6, 8, 12 |
| 25 | 7 | 3 | 3, 3, 11 |
| 27 | 8 | 4 | 4, 6, 10, 24 |
| 29 | 9 | 5 | 5, 7, 7, 12, 25 |
| 31 | 11 | 6 | 4, 6, 8, 12, 20, 46 |
| 32 | 11 | 6 | 6, 8, 8, 14, 22, 40 |

**One explicit cancellation.** In $\mathbb F_5[\alpha]/(\alpha^2+2)$ abbreviate a tuple beginning $\infty,0,1$ by its remaining entries in brackets. Then

$$
 -[2,\alpha]-[\alpha,\alpha+2]+[\alpha+1,\alpha+2]
 = \tfrac12 d[2,\alpha,4+2\alpha]-\tfrac12 d[2,\alpha,4+4\alpha].
$$

Each column has faces outside the target. Neither one alone works, and the two-face reconstruction in [the search](README.md) rules out any one-column solution. This is the first jump for $q=25$. Coordinates used in [the certificates](certificates.jsonl) encode $a+b\alpha$ by the integer $a+5b$.

**Exhaustion.** [profiles.py](profiles.py) enumerates unordered tails after the three fixed points and uses [verify.py](verify.py) for signed orbits. This includes all columns up to sign. It divides by integer content and keeps one sign of each nonzero direction. It checks $d^2=0$, that the rank is $h$, and the subspace test of §1. For a requested cost $k<h$, membership in the span of at most $k$ columns is equivalent to membership in one of the spans of exactly $k$ independent columns, since each independent set extends. Each span is tested by a rational basis of annihilating forms. Restriction to free coordinates of $Z$ is injective there.

It suffices to enumerate primitive integral cycles up to overall sign, since their rational filling costs are unchanged by nonzero scaling. Free coordinates of an integral vector are integers. The pivot entries are uniquely determined and checked for integrality, with a common denominator $D$. No assumption about an integral basis of the kernel is needed. The enumeration cap for each search is a reported upper endpoint. Failure to find a witness by that cap fails the replay. Every shorter length is included.

For clarity, the pruning in the lattice enumeration uses only necessary inequalities. Suppose the unspent norm is $R$, the current scaled pivot vector is $x$, and the next free coordinate $a$ contributes $ay$. For each pivot $i$, take $M_i$ to be the maximum of $D$ and the absolute coefficients on all later variables in that pivot. Necessarily

$$
 |x_i+ay_i|\le (R-|a|)M_i.
$$

This follows by splitting the remaining norm between later free variables and final pivots. The same holds for the sum norm using the maximum scaled column norm and $D$. The code uses the linear consequences of the first inequalities with positive denominators, then the sum bound. For the last threshold it excludes a hyperplane as soon as its last active variable is set. This only drops vectors already expressible with fewer than $h$ directions. The independent search then reconstructs a filling of the reported cost at each distinct jump.

## 4. A three-row cycle that needs four columns

Over $K=\mathbb F_{41}$ use the same bracket convention. Take

$$
 z=5[2,17]+10[3,7]-2[6,7].
$$

An exact filling is

$$
 -5[2,17,22]+2[6,7,25]+5[2,3,24]-5[2,6,38].
$$

The [replay](replay.py) checks its boundary and all $\binom{48}3=17{,}296$ triples of directions in the base dictionary. None spans $z$. It checks the test of §1 through two rows. Therefore any filling of cost at most three over any extension must use exactly three nonbase columns, each giving one of the three base rows. Write these as cones on the corresponding ordered pentads with a nonbase vertex in the first slot. Their coefficients are forced to be $5,10,-2$.

Let $P=(\infty,0,1,6,7)$ and $u$ be the nonbase vertex over $P$. The replay checks that $dP$ is five copies with the same sign of a nonzero four-row. The other five faces of the cone on $P$ each consist of $u$ and four base points. A projectivity identifying any two such faces has at least three base points mapping to base points. It is defined over $K$, fixes $u$ and takes the remaining four-sets to one another. In particular none of the five faces is zero by an odd stabilizer, since its base four-set has none.

All contributions from the other two columns are divisible by five in the integral orbit lattice. Reduction of **coefficients** modulo five now forces those five faces to lie in the same unoriented orbit. Indeed in each orbit the signed count is divisible by five. If every count were zero the number of occurrences would be even. A nonzero count consumes all five.

This is impossible. The stabilizer $T$ of $u$ in $\mathrm{PGL}_2(K)$ is trivial unless $u$ has degree two over $K$, since the fixed point equation of a nonidentity fractional linear map has degree at most two. In the quadratic case write $u^2=bu+c$. Its stabilizer consists of the classes of

$$
 \begin{pmatrix}a+bs&cs\\s&a\end{pmatrix},
 \qquad (a,s)\ne(0,0).
$$

These matrices are the transposes of the matrices of multiplication by $a+su$ on $K(u)$ in the basis $(u,1)$, modulo $K^\times$. It has order 42 and is abelian. It acts freely on the 42 base points since a nonidentity element already fixes the two conjugate nonbase points. Identify the base line with $T$ by this regular action and use additive notation.

If all five deletions of the five-set $P$ were translates, each would have the same number of undirected pairs of any given difference $\{\delta,-\delta\}$. Choose a difference occurring in $P$. In the graph on $P$ of pairs with this difference, every vertex has the same positive degree, by subtracting the count after its deletion. The degree is at most two and is even by the handshake lemma on five vertices. Thus it is two. Translation by $\delta$ preserves $P$, so the order of $\delta$ divides five as well as 42, a contradiction. This proves minimality over every extension.

The example rules out a uniform upper bound by the number of **distinct rows** with factor one. It gives no growth lower bound for fixed input length as $q$ tends to infinity.

## 5. Formal part

[Descent.lean](Descent.lean) uses the predicate that slot $d$ is base-valued after normalizing a triple of slots. The four public statements in `SixPoint.Descent` prove the shared-frame argument (`two_faces`), the resulting bound on the number of supported base rows of a nonbase term (`foreign_support`), its extension to lists (`projected_support`), and the replacement by base solutions under the explicit test (`descend`). The inputs include a row key, an occurrence witness for each projected coordinate, and in the last theorem the vanishing of the next boundary on base columns and the support test. Ignored faces can use an arbitrary default key whenever a row exists. If there are no rows the only target is zero. Frames, projective orbit identification and the finite tables have the written and computational justifications above. The proof of §4 is on paper with the indicated finite checks.

## 6. A complete test for three columns over the algebraic closure

Here the base field $K$ is finite. We use the [two-row argument](Pairs.md). If a solution with at most three columns has at most two nonbase terms, §1 leaves a cycle on at most two rows and this cycle can be replaced by at most one base column (zero if there is at most one nonbase term). The same replacement applies to an all-nonbase solution projecting onto at most two rows. Therefore a strict saving at cost three must consist of three nonbase cones over **three distinct** base pentads. Their weights are forced. Over any base field this also proves descent of the minimum through cost two.

In each cone write the nonbase point first. Every other face consists of one nonbase point and four base points. Any equivalence between two such faces has at least three base points mapping to base points and is therefore defined over $K$. It must match their nonbase points. Within each $\mathrm{PGL}_2(K)$-orbit of nonbase points transport all cones so their nonbase point is the same $u$. If $u$ has degree greater than two, its stabilizer is trivial. Consequently all cancellations involving these faces identify their four base points literally up to permutation with the correct signs. There are no odd stabilizers on these faces. The base pentads in this group of cones thus have total deletion zero **before** taking projective orbits. Cone them at one of their own base points. This preserves the boundary and saves at least one term by repetition. The remaining solution has cost at most two and descends. This contradicts strict saving at cost three. Hence it suffices to search over $\mathbb F_{q^2}$ in this last case, since all quadratic elements lie in that field.

[three.py](three.py) first solves over the base through cost three. For the outstanding three-row case, choose representatives of the three base pentads. For each, prepend each possible outside point of the quadratic extension. Record the remaining signed faces in coordinates with four base points first. Moving the nonbase point last uses four transpositions. The 24 orders of the base points suffice, since any identifying map must preserve this distinction. Keep the signs and discard rows with an odd stabilizer. Match the negative sum of the first two vectors against the third list. All successful results are checked again with the unrestricted 120 orders per face. The tests include the negative case over 41 from §4, whose minimality has a separate argument independent of the two-row classification.

This decides the budget-three question given the stated paper arguments. A negative result is a lower bound of four. For larger budgets the finite-extension bound in [Forest §4](Forest.md#4-a-finite-extension-bound-for-exact-searches) is available but grows rapidly.
