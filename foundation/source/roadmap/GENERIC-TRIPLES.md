# Moving any mixed cycle to generic complete triples

29 December 2026 · Research proof for review · [Rank argument](mixed-paper/rank.tex) · [Geometric argument](mixed-paper/open.tex) · [Finite calculation](full_rank.py) · [Earlier centre theorem](PENCIL-MOVING.md)

**Theorem.** In the signed rational space $K=\ker\partial\cap\ker\pi$ on complete cubic fibres of an elliptic curve over $k=\overline{\mathbb Q}$, prescribe both of the following.

- Any finite-dimensional subspace $B$ of $E(k)\otimes\mathbb Q$.
- Any nonempty Zariski open of the five-dimensional variety of a normalized pencil and three ordered distinct complete fibres.

Every class in $K/R_5$ has a representative in which the six centred point coordinates of each triple are linearly independent modulo $B$ and all triples lie in the open. The open can be imposed on the entire switch orbit in every row order, normalization and sign. The number of quartics to do this is at most

$$
       A N\sum_{j=0}^{10}(1+20A)^j,\qquad A=2\cdot 10^6,
$$

for $N$ input triples. It is an upper bound on the moving cost. No bound on heights of algebraic points or on the cost of filling the moved class follows. The [earlier cost](PENCIL-MOVING.md#4-a-linear-cost-for-moving) is smaller if only centres are to be moved.

## 1. Why there are two stages

The [earlier energy calculation](FIBRE-ENERGY.md) descends on one integral functional and can leave every torsion triple. [Low switches](LOW-SWITCHES.md) assume a marked lift and use only pair sums and end parameters. Here the input is directly $b\in K$. All changes to the complete triples are finite sums of quartics.

First move in the rationalized elliptic group modulo $B$. Two entries in each of the three rows give six coordinates after centring. Switches change them by an invertible linear operation. Work at the **minimum** dimension of their span below six. An extension of a switch uses the fibre through one fresh point at each end. The other nine differences in its quartic have rank at least the old rank.

- Six replacements tie only on deleting a row whose two coordinates are independent over those of the retained pair. Such a deletion is called active.
- Three other differences keep just one old residual pair. Put $x_i$ for the selected centred entry and $d_i$ for the difference of the other entries in its row. Their ranks are three plus the rank of $d_i,\sum x_i,x_j-x_k$. The proof uses independence of two residual differences at a fresh point. Even on the same quadratic cover dependence would force a translation $(h,-h)$ preserving the residual correspondence. The sum in a fibre forces $h=0$.

These nine tests use the kernels of maps on six scalar coordinates. The $120$ row planes and $270$ three-spaces have $835$ distinct proper sums, including zero. The [complete table](mixed-paper/rank.tex) has eight lines. For seven lines the vertices without active rows form a connected graph after removing edges failing the three additional tests. Every active vertex can enter that graph. Cone on each active block with **one** common fresh point. At this end the tied replacements cancel by deletion. The other end of each tied replacement is free, since putting the new mark in the old slot leaves the space of linear relations unchanged. Keep those other ends. Then use paths in the free graph to raise the rank of all remaining terms at that level.

In the eighth line the rank is five. The unique relation identifies the images of two entries in different rows. The $240$ switches retaining these points form a connected graph. Separate the incidences at the two remaining choices of residual pairs, using the three rectangles on four entries from [the energy proof](FIBRE-ENERGY.md#41-a-finite-incidence-calculation). For the rank constraint complete only triples $x,z,g$ where $(x,z)$ is a used slot and $g$ is independent over the whole initial span. This keeps the needed rectangles admissible. Average over the full stabilizer of the two fixed points, which can include a two-torsion translation. At each slot the edges on the actual pencil sums now form a cycle. Cone at one new sum. Both ends of the added edges cancel. All other terms have rank six.

## 2. Passing from rank to geometry

Use an extension field of infinite transcendence degree and work modulo **all** constant points in the first stage. Next raise the minimum transcendence degree from at least one to five. The new stage preserves linear independence over the constants. The following are the main geometric points in [the proof](mixed-paper/open.tex).

- In a replacement retaining two rows, equality of dimensions occurs exactly when the deleted row is generic over the pair. In a replacement retaining one pair $U$, centre that pair and use [the generalized Jacobian with modulus $U$](PAIR-LINK.md). The move translates the old square by one varying point. The dimension increases unless the whole surface over the three base coordinates is already present.
- The ordered surface in the second test is irreducible. It has finite translation stabilizer, and its translation class recovers the three base coordinates up to finitely many choices. This follows by studying the two exceptional fibres in the projection to the sum of an ordered pair.
- Given one equality with noncyclic variable row or one surface equality, project other tests to the corresponding base. Equality is controlled by the translation stabilizer of the base locus. The only possible extra row equalities occur at the original active vertex. Thus the same table applies to connectivity. The exceptional hyperplane is excluded by independence over constants. If the only active rows are cyclic and there is no surface equality, the active vertices are pairwise nonadjacent. The free graph is again connected.
- Specialize the finite calculation, preserving a finite list of open conditions and the required ranks. A complete-intersection curve keeps every nonconstant integral combination nonconstant. On an irreducible fibre over the projective line, subtract the constant traces before applying the height pairing. Independence of specialized points alone would not ensure independence modulo the original $B$.

## 3. Checking the finite part

With the Python pins in [CI](../.github/workflows/research.yml) and [RE2 at ad6b7a45](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/ad6b7a45c85e1c9db1aa1e51b7caf12da0b6ffee), run

~~~sh
python -X utf8 -IB roadmap/full_rank.py --engine ../Riemann-Encabulator-2 --direct
~~~

Both enumerations use integer row reduction over the rationals. The shorter one closes under invertible matrices checked to permute the two sets of test spaces. The direct one adjoins every space to every sum. For every proper sum the script checks graph connectivity and the choices at active vertices, including both directions of the exceptional edges. It also checks the row-plane containment used for the dimension argument. In each line RE2 independently verifies one incidence rank and rejects a sign error. These finite computations do not check the algebraic geometry.

**Remaining problem.** Work with cycles whose normalized triples are individually generic. A uniform theorem for every mixed cycle supported in one nonempty open would suffice. The open for a [star](MIXED-LIFTS.md#3-arbitrary-size-with-general-fibres-at-one-root) requires joint conditions on the entire list of fibres. Individual genericity does not imply these. The elliptic motivic comparison and the all-field claim remain separate.
