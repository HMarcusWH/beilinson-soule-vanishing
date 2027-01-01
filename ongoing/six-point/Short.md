# Two signed pentads already cancel

**Claim for review.** For any field $F$, let $P_j$ be the rational coinvariants of the alternating lists of $j$ distinct points of $\mathbb P^1(F)$ under $\mathrm{PGL}_2(F)$. Let $d$ delete one entry at a time with signs starting at $+$. If $z\in P_5$ is a sum of at most two signed lists and $dz=0$, then **$z=0$ in $P_5$**. In particular $B_1(q)=B_2(q)=0$ for every prime power. The empty six-chain suffices.

This is a written argument with an [exact finite check](short/check.py). It uses no comparison with K-theory. Counting signed lists means that coefficients have magnitude one before collection. A dependence with unequal coefficient magnitudes is a different question. The [single-list proof](Single.md) also works independently of the finite check below.

## Matching faces

It suffices to prove the assertion for exactly two terms, since we may double a single term. Index positions starting at zero. Write $[a,b]$ for the determinant of two homogeneous coordinates. Use

$$
 C(a,b,c,d)=\frac{[a,c][b,d]}{[a,d][b,c]},\qquad r(t)=1/(1-t).
$$

This ratio is the fourth coordinate after normalizing the first three to $\infty,0,1$. Even reorderings act by $1,r,r^2$ where $1$ denotes the identity map. Odd reorderings act by these maps composed with $t\mapsto 1-t$. This follows from the transpositions and the Klein four kernel in the action on the formal ratio. Permuting only the first three positions still realizes all six maps with the indicated parities.

An unordered four-point orbit gives a rational line unless an odd permutation fixes its ratio, in which case its class is zero. The latter ratios form the single harmonic orbit $-1,2,1/2$ in characteristic different from two, and there are none in characteristic two. In characteristic three the three values coincide. Thus the ten signed faces pair off. Pair opposite contributions in every nonzero row. The even number of leftover zero faces can be paired arbitrarily, since a harmonic match admits either parity. For each pair choose an identification making the two contributions opposite.

Reordering either pentad, with the corresponding sign on its coefficient, preserves the matched cancellations. Indeed the deletion sign together with the induced permutation of each face gives the sign of the whole reordering. The number of pairs **between** pentads is odd, so it is one, three or five.

## One pair between pentads

Each pentad has two internal pairs. Normalize the first such pair to the deletions of positions 3 and 4 in

$$
 W(x)=(\infty,0,1,x,r(x)).
$$

Indeed the deletion signs are opposite, so the two entries differ by an even transform. The identity would give a repeated point. Interchanging these entries if needed gives $r$. Cyclically permuting the anchors conjugates $r$ by a power of itself, so we can take the second internal pair at positions 1 and 2. Its ratios are

$$
 -x/(x-1)^2,\qquad -1/(x(x-1)).
$$

The first is $r^i$ of the second. Put $v=1-x$. Clearing denominators and dropping factors $x,1-x,x^2-x+1$ (nonzero by distinctness), the three equations for $i=0,1,2$ give respectively an impossibility, $v^2+1=0$, or

$$
 \Phi_{10}(v)=v^4-v^3+v^2-v+1=0.
$$

For $v^2+1=0$ the reordering $(0,2,3,4,1)$ normalizes back to $W(x)$ and is odd, so the word vanishes. For the last case the remaining face has ratio $u=x^2/(x-1)$ satisfying $u^2-3u+1=0$. A harmonic value then requires characteristic five by substitution. In that characteristic $\Phi_{10}(v)=(v+1)^4$, so $v=-1$.

All roots of $\Phi_{10}$ in the field are related by inversion and cubing. Indeed $-v$ is a primitive fifth root outside characteristic five, and the characteristic-five case has only one root. The following reorderings of $W(1-v)$, after normalization, realize the operations.

| Reordering | New parameter $v$ | Sign |
| --- | --- | --- |
| $(0,2,1,4,3)$ | $v^{-1}$ | $+$ |
| $(0,4,3,1,2)$ | $v^3$ | $-$ |

These identities are checked by taking the last two normalized coordinates modulo $\Phi_{10}$. In characteristic five cubing fixes $v$, so this is again a zero word. Otherwise every nonzero word in this case has nonzero deletion and belongs to the same unoriented projective orbit. On the rational line of this orbit the deletion map is injective. This handles both pentads, including the possibility of a zero word.

## At least three pairs between pentads

Place two matches at deletions 3 and 4 in each pentad. Normalize both initial triples to $\infty,0,1$. Permute the second triple so the match at deletion 4 is realized by literal equality with the required parity. Thus the fourth entries agree and the two pentad coefficients are opposite. The match at deletion 3 must now be even. The identity transform, or any transform fixing the fifth entry, gives identical pentads and we are done. Otherwise a simultaneous permutation of the anchors conjugates the even transform to $r$. Up to an overall sign, the chain is

$$
 A-B=(\infty,0,1,x,y)-(\infty,0,1,x,r(y)).
$$

The following seven factors are nonzero by the distinctness and the excluded equality $y=r(y)$.

$$
 x,\quad x-1,\quad y,\quad y-1,\quad x-y,\quad xy-x+1,\quad y^2-y+1.
$$

The finite calculation proves that at least one relation in the table holds. The displayed reordering of $A$ normalizes to $B$ whenever that relation holds. Each reordering is even, giving $A-B=0$.

| Vanishing factor | Reordering |
| --- | --- |
| $xy-2x+1$ | $(0,2,4,3,1)$ |
| $xy-x+y$ | $(1,0,3,2,4)$ |
| $x^2-x+1$ | $(2,0,1,3,4)$ |
| $x-y-1$ | $(2,3,0,1,4)$ |

### Exhaustion and polynomial verification

The six remaining deletions, in order $A_0,A_1,A_2,B_0,B_1,B_2$, have signs $+,-,+,-,+,-$. A simultaneous cyclic reordering of the anchors preserves the twist $r$ and puts a remaining cross match at $A_0$. Choose its partner in three ways. Pair the four other positions in three ways. At each pair there are three allowed transforms. This gives $3^5=243$ systems of three polynomial equations in $x,y$. The code forms homogeneous ratios directly, tests equality by determinant and cancels only the seven nonzero factors above.

For each system the checker proves that a product of the eleven listed factors (seven exclusions and four conclusions) must vanish. It forms rows of coefficients of monomial multiples of the equations through total degree eight. Reducing a proposed product to zero using these rows proves the implication. A failed search would be inconclusive. The targets need not include every product since a single successful test suffices.

The first pass uses only unit integer pivots, so it is valid in every characteristic. In a second pass for unresolved systems, every prime dividing a pivot or a removed content is recorded. Outside those characteristics all scalings are invertible. For each recorded prime the checker starts again with the original equations reduced modulo that prime and uses only nonzero pivots. These arguments apply to all extension fields. The projective permutation identities above are verified separately by exact polynomial division in the integers.

Run from the repository root with Python 3.12 and the standard library.

```sh
python -IB ongoing/six-point/short/check.py
```

Expected output

```text
243 systems: {'integral': 224, 'split': 19}
Prime branches: {2: 17, 3: 8, 5: 3, 7: 3, 13: 1, 53: 1}
Single-pair identities, even projectivities and negative controls passed.
```

The two negative controls reject an incorrect permutation–factor association and an insufficient single equation. The checker verifies the algebraic identities and finite enumeration. The pairing and normalization arguments above remain on paper.

## Relation to the source arguments

The [earlier two-word estimate](../../foundation/source/campaign14/Four.md#2-a-two-word-estimate) uses two common rows of nonalgebraic words in characteristic zero and allows rational coefficients. Here opposite signed occurrences force an even twist after the first alignment. This lets us keep every face, including harmonic ones, and work in all characteristics. The determinant method follows the normalization pattern of [constantterm/gln, MarkedLine, lines 21–43](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/ProPGrothendieckConjecture/MarkedLine/CrossRatios.lean#L21-L43). That result concerns the cross-ratio identity. The cancellation and elimination here require additional arguments.

## Up to five terms and the number of independent coordinates

The following reduction holds over **every field** without a K-theory hypothesis. Write $k$ for the subfield of elements algebraic over the prime field. Normalize each list independently to $(\infty,0,1,x,y)$, and call the transcendence degree of $k(x,y)/k$ its dimension. This is invariant under reordering, since coordinate changes are rational with rational inverses.

**Claim.** In any cycle of at most five signed pentads, cancel opposite copies and remove zero words. Each remaining word has dimension at most one.

**Two faces determine a word up to finitely many choices.** Permute two deletion positions to the end and normalize the common triple. The remaining two entries are anharmonic transforms of the two ratios. Thus a pair of deletion ratios generates exactly the coordinate field of the word over $k$. In dimension two every pair is algebraically independent. In particular all five faces give distinct nonzero rows.

Suppose there is a remaining word $A$ of dimension two. Each face has an opposite occurrence in another word. Two go to the same word $B$, which therefore also has dimension two. As above, align the two chosen pairs, keeping the signs. The case of an identical word with opposite sign has already been removed. Hence

$$
 A=(\infty,0,1,x,y),\qquad B=(\infty,0,1,x,r(y)),
$$

with opposite coefficients and $x,y$ algebraically independent. Call deletions of the first three entries the private faces of each word.

**The six private ratios are pairwise algebraically independent.** For faces from the same word this is already proved. Specialize $x=y$ in the rational function field $k(x,y)$. Each private ratio of $A$ becomes $1$. Those of $B$ become, in order,

$$
 y^2/(y-1),\qquad -y/(y-1)^2,\qquad -1/(y(y-1)).
$$

All three are nonconstant in every characteristic. If a mixed pair were dependent, take an irreducible relation in two variables over $k$. Substituting $1$ in the first variable would give the zero polynomial in the second, forcing the factor $X-1$. This contradicts nonconstancy before specialization. In particular no private row is shared between $A$ and $B$, and a word of dimension at most one can meet at most one private row.

**No other word can cancel three private faces.** Such a word $C$ would match two private faces of one pentad, say $A$, and one of $B$. The roles may be exchanged by using $r(y)$ as the second independent parameter and the inverse twist, conjugated to $r$ by a simultaneous anchor permutation.

The shared triple of the two chosen $A$ faces consists of $x,y$ and an anchor $a$. Normalize it to $\infty,0,1$ in that order. The other two entries $u,v$ both specialize to $1$ along $x=y$, by the determinant formula for $C(x,y,a,d)$ with $d$ another anchor. As before, the two matched signs put the other word in the form $(\infty,0,1,u,r^{\pm1}(v))$. The identity twist would cancel $A$ outright. In the limit the five entries are $\infty,0,1,1,b$ with $b=0$ or $\infty$. Each of its four-faces has a repeated entry and no triple collision. Hence its projective ratio has a well-defined value in $\{0,1,\infty\}$ by the homogeneous determinant formula. No transform of that ratio can match a private face of $B$, whose specialization is nonconstant.

The six private faces must therefore be covered by at most three other words, each covering at most two. If there are five words in all, the odd total of 25 faces forces at least one harmonic face. Its word has dimension at most one, so the three words together cover at most five. With fewer words they cover at most four. This contradiction proves the claim.

## Consequences for support

The uniform bounds through all prime powers below are **conditional on the specified field results**. The elementary classification and the fixed-characteristic length-three bound are independent of them.

### Three terms reduce to finitely many constant shapes

Every nonzero cycle of three **signed** terms can be represented over an extension of degree at most eight of the prime field. In a fixed algebraic closure of the prime field there are at most **4,680** such cycles up to overall sign. This is a coarse upper bound on the number of inputs, distinct from a count of the six-tuples needed to fill one. The proof of these two assertions uses no K-theory.

Assume $H+B+C$ is nonzero and closed, with signs included in the words. None is zero and no two cancel by the two-term theorem. At least one of the 15 faces is harmonic. In particular characteristic two is impossible. Set one harmonic face aside in $H$. Pair off the remaining 14 occurrences as before. Normalize $H=(a,b,c,d,t)$ with its constant harmonic anchors $\{a,b,c,d\}=\{\infty,0,1,-1\}$. Fix its sign by an overall sign, adjusting for any reordering. Its four remaining ratios are fractional linear functions of $t$ with distinct inverse images of $\{0,1,\infty\}$, namely four different triples of the anchors. Thus no pair agrees identically up to an anharmonic transform.

**Two of the four rows go to the same partner.** Call the partner $B$ and the matched positions $c,d$. Send $a,b,t$ to $\infty,0,1$ in that order. In this frame $c,d$ have coordinates $u=\alpha s,v=\beta s$ where $s$ is a fractional linear coordinate vanishing at $t=a$ with a pole at $t=b$, and $\alpha,\beta$ are distinct nonzero constants. Indeed the normalizing map is $z\mapsto C(a,b,t,z)$. As in the two-term argument the partner has opposite sign in the chosen frame and the form

$$
 B=(\infty,0,1,u,w),\qquad w=r(v)\text{ or }r^2(v).
$$

Identical words with opposite signs would cancel. The three private ratios of $B$ are $u(w-1)/(w(u-1)),(w-1)/(u-1),w/u$. Substitution gives respectively

$$
\begin{array}{c|ccc}
 w & 0 & 1 & 2\\ \hline
 1/(1-\beta s) &
 \frac{\alpha\beta s^2}{\alpha s-1} &
 \frac{\beta s}{(1-\beta s)(\alpha s-1)} &
 \frac{1}{\alpha s(1-\beta s)} \\
 1-1/(\beta s) &
 \frac{-\alpha s}{(\beta s-1)(\alpha s-1)} &
 \frac{-1}{\beta s(\alpha s-1)} &
 \frac{\beta s-1}{\alpha\beta s^2}
\end{array}
$$

Every entry has degree two as a map of projective lines in every characteristic under consideration. A degree $e$ and a degree $f$ map can agree at at most $e+f$ points unless identical, by taking the determinant of their homogeneous forms. Postcomposition with an anharmonic transform preserves degree.

* If the two remaining $H$ faces are paired together or either meets a private $B$ face, $t$ belongs to a list of at most $3\cdot2+2\cdot3\cdot3\cdot3=60$ values. The first summand tests the internal pair under three transforms. The other tests two $H$ positions against three $B$ positions under three transforms, each comparison of degree at most three. No comparison is an identity. Once $H,B$ are fixed the signed class $C$ is unique since two choices differ by a two-term cycle. There are $\binom42\cdot2=12$ choices of the original matched positions and twist, hence at most 720 cycles here.
* Otherwise the two remaining $H$ faces both match $C$, giving two possible twists for $C$ in the frame $c,d,t$. Consider the six private faces of $B,C$. At $t=c$ the $B$ word has $u=1$ and $w$ off the anchors, because $v$ is still off the anchors. Exactly one private $B$ face (deletion of position 2) has four distinct entries. For $C$ the two untwisted coordinates have a common zero at $t=c$. Its twisted word thus has two double points and no triple point. All other private ratios therefore take values in $\{0,1,\infty\}$ at this specialization. In particular the distinguished private $B$ face cannot match any of those five faces identically under any transform. For an actual solution it must match one, giving at most $5\cdot3\cdot4=60$ values of $t$ per choice. This use of $t=c$ tests rational function identities only. That specialization is not an allowed input. There are three unordered partitions into pairs and two twists per partner, hence at most 720 cycles here.

**No partner gets two rows.** Pairing all four $H$ rows internally would make $H$ a cycle, hence zero. So one pair is internal and one face goes to each partner. The Klein four group of double transpositions preserves the harmonic frame up to projectivity, with even sign. Its three orbits on unordered pairs allow three choices of internal pair. Under the three permissible transforms this gives at most $3\cdot3\cdot2=18$ choices of the pair and $t$, each of degree at most two.

For each choice, name $B$ and $C$ by which remaining row they meet. Put their matched faces first and order these four entries to realize the chosen match literally, incorporating the corresponding signs. This fixes two signed forms $(\infty,0,1,e,x)$ and $(\infty,0,1,f,y)$ with $e,f$ prescribed by $H$. Each new word has four remaining ratios, fractional linear in its last entry with distinct inverse images of the anchor triple.

* If $B$ has an internal pair, the Klein four group on its fixed face again leaves three choices. Each comparison gives at most two roots under each of three transforms. Thus there are at most 18 choices for $B$, and $C$ is unique.
* Otherwise all four matches go between $B$ and $C$. Use the transitivity of the two Klein four actions to arrange one match at deletion 3 on both sides. This gives $y=h(x)$ with three possible transforms $h$. At least one of the remaining three matches must be a nonidentity equation in $x$. Otherwise all four nonconstant faces of $B$ and $C$ would match as functions. Their triples of inverse images of $0,1,\infty$ would agree after applying $h$. Their unions are the respective four fixed points, so $h$ would carry one such set onto the other. It would follow that $B,C$ agree as unordered projective words with the variable point carried along too. Over the function field their nonconstant rows are distinct within each word, so cancellation forces the signs to be opposite. This would give $dH=0$, a contradiction. Thus the nonidentity equation gives at most $3\cdot3\cdot3\cdot2=54$ values of $x$ per $h$, comparing the three remaining positions on each side under three transforms.

The total is at most $720+720+18(18+3\cdot54)=4680$. All choices of ordering used to normalize two shared rows can be fixed in advance. A change of ordering of their common triple only conjugates the even twist. At a single shared row the order of its partner can be chosen to realize literal equality because the parity required by the pairing has already been specified.

The explicit parameters used above have joint degree at most four over the prime field, either from one comparison of degree at most four or from two successive quadratic equations. When only uniqueness was used for the last word $C$, two external matches place it in the same field by two-face recovery. With just one external match the two internal pairs put $C$ in the cyclotomic case. Its residual $u$ is an anharmonic transform of a known ratio, and $u=2-v-v^{-1}$ determines $v$ up to a quadratic extension. This proves the claimed degree-eight bound.

**Uniformity for length three.** For any fixed prime $p$, the possible coordinate fields above are finite of size at most $p^8$. Averaging the ordinary cone over the points of the relevant field gives $B_3(p^a)\le 3(p^8+1)$ for every extension degree $a$. The filling may be taken over the algebraic closure as required in the definition. For varying primes, assume $D(L)=0$ for number fields $L$, as in the [Borel–Yang argument in Comparison §4](../../foundation/source/campaign6/Comparison.md#4-a-second-calculation-and-number-fields). An ultraproduct along primes tending to infinity has characteristic zero. In it the three-term reduction places every nonzero cycle over a number field, where it fills. The first-order argument below therefore gives $\sup_q B_3(q)<\infty$ using only that number-field input. This avoids any assumption for positive-genus curves or even rational function fields.

### Five terms in positive characteristic

For a field of characteristic $p$, assume $D(L)=0$ for global function fields $L$ of characteristic $p$. For finite fields it follows directly by averaging the cone. The five-word reduction above then gives a filling for every such cycle over an **algebraically closed** field $F$ of characteristic $p$.

Indeed $k=\overline{\mathbb F}_p$. Group the dimension-one words by the relative algebraic closure of their coordinate field in $F$. A shared transcendental face puts two words in the same group, since each coordinate field is then algebraic over the same one-variable subfield. Thus the sum $Z$ in any group has boundary supported only on constant rows. Its finitely many coordinates generate a field of transcendence degree one over $k$. There is a simultaneous specialization of these coordinates to $k$ preserving the distinctness within each word and every prescribed face identification. To see this take the finitely generated $k$-algebra inside the coordinate field generated by the coordinates, by all necessary inverses and by witnesses to the cancellations and constant identifications. It has a $k$-point by the weak Nullstellensatz. The resulting constant chain $Z_0$ satisfies $dZ_0=dZ$. Extra coincidences preserve the equality.

Now $Z-Z_0$ is a cycle defined over a finitely generated field of transcendence degree one over $\mathbb F_p$, hence a global function field. Here one takes only the finitely many coordinates actually used. Normalization of triples again descends the equality. Fill each such difference and the remaining constant cycle separately. This splitting also works when different groups involve unrelated transcendental parameters.

Two routes to the stated field input are available for review.

* Use the comparison $D(L)\simeq K_4^{(2)}(L)_{\mathbb Q}$ in [One extra prime, p. 11](../../contributions/one-prime/paper.tex), citing Kupers, Rudenko and Sierra, Proposition 10.5(v). For a smooth proper curve over the finite constant field use Harder–Soulé as stated in [Geisser, Theorem 8](https://www.mathsoc.jp/assets/file/sections/algebra/algsympo/algsymp10/geisser.pdf#page=3). Localization at closed points and passage to the generic point give $K_4(L)_{\mathbb Q}=0$ since $K_3$ of every finite residue field is torsion by [Quillen's computation](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.IV.pdf#page=10).
* Alternatively, assume the [one-prime theorem](../../contributions/one-prime/paper.tex) and the projective homology quotient there. Represent a fourth homology class over $L$ on finitely many matrices. Enlarge the places so that the matrices lie in the old arithmetic group and the ring is principal. The theorem makes the image diagonal after adjoining one more prime, hence also over $L$. This route retains the manuscript's analytic proof obligations.

### Uniformity through prime powers

If the positive-characteristic field input holds in every characteristic and the [characteristic-zero five-word argument](../../foundation/source/campaign15/Five.md) holds with its [four-word predecessor](../../foundation/source/campaign14/Four.md), their computational checks and field inputs, then

$$
                     \sup_q B_5(q)<\infty.
$$

In fact the two branches provide a finite filling over every algebraically closed field for every input of length at most five. For fixed input length and signs, being a cycle and having a filling of at most $m$ terms are first-order conditions on the coordinates. Use the finitely many orbit diagrams of [the counting argument](Forest.md), deciding consistency over $\mathbb Q$ separately for each diagram. If the minima were unbounded, take examples with lengths needed tending to infinity and a fixed input length and signs. A nonprincipal ultraproduct of their algebraic closures gives a cycle with no finite filling by Łoś's theorem, a contradiction. When the primes themselves tend to infinity the ultraproduct has characteristic zero, so that part uses only the characteristic-zero argument. This does not control any one fixed prime through growing extensions.

For $B_3$ the shorter number-field reduction above replaces the characteristic-zero five-word result. The bounds for lengths three through five are existence implications. They do not prove the estimate for arbitrary fixed lengths required by the general growth test.
