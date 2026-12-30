# The selected degree-four bound through seven words

29 December 2026 · Research proof with a finite calculation · [Prior proof](SHORT-SUPPORT.md) · [Enumeration](support_tables.c) · [Exact solves](support_extra.py) · [Independent boundary test](support_verify.py)

The [eight-word continuation](EIGHT-WORDS.md) uses the same branch tree with a larger support limit and a different final induction.

**Proposition.** Every normalized rational four-cycle in an arbitrary discrete group supported on $m\le7$ words has a rational filling on at most $23m$ five-words. With the [BS106 selector](LINEAR-LAYERS.md#5-a-support-bound-equivalent-to-the-full-target), this gives

$$
                         b(4,2,m)\le16\cdot23m\qquad (m\le7).
$$

The rank is $R(4)=\binom{16}{4}=1820$. The separate [all-degree argument](BAR-INTERSECTIONS.md) covers $m<n$ without enumeration. The bounds add over separate cycles in these ranges. No finiteness hypothesis on the ambient group is imposed.

## 1. Selector and support reduction

Use the block counts $1,\ldots,4$ padded to rank 16 and then the exterior powers of orders $1,\ldots,4$ padded to rank 1820. The respective rational coefficients are

$$
 b=(4,-3,4/3,-1/4),\qquad a=(2075/3,-881/6,67/3,-11/6).
$$

They satisfy $\sum_l b_l l^j=[j=1]$ for $1\le j\le4$ and

$$
 \sum_{i=1}^4 a_i\sum_{k=1}^i (-1)^{k-1}\binom{16}{i-k}k^{j-1}=[j=2]
                       \qquad(1\le j\le4).
$$

These are exactly the two interpolation equations in [the exterior calculation](EXTERIOR-MAPS.md#1-removing-products-before-testing-a-weight). Apply each composite homomorphism to a rational filling and sum with the product coefficients. The group entries transform over the given field. The chain coefficients remain rational in every characteristic. Normalization can only discard terms, so this costs at most sixteen times the original filling.

To find the original filling, choose a word with all five homogeneous vertices distinct as root. The [branching argument](SHORT-SUPPORT.md#3-searching-without-a-group-presentation) looks for a five-chain whose boundary has root coefficient one and all remaining nonzero coefficients among the other words already named. This suffices for elimination by subtraction even when the cycle coefficients were arbitrary. If there is no such root, the [equivariant homotopy](SHORT-SUPPORT.md#1-removing-repeated-vertices) fills at cost at most 23 per word. Thus a bound of 23 per elimination suffices by induction on support.

## 2. Finite enumeration and the extra columns

A state uses twenty oriented differences of each named word and a common identity. Impose inverses and the multiplication laws along triples of vertices. Each closure pass compresses decreasing representatives in increasing order and merges forced equalities. A forced identity difference in the root, a forced identity slot in any word, or two equal words are the only rejection tests. The tables store positive equalities, so unrecorded products may acquire extra identifications later.

Choose a nondegenerate boundary row with only one owner if possible. It must either disappear or match another word. Branch on every allowed identity of its merged slot, every row with a different owner, and every position of one new word if room remains. If all rows are shared, ask whether the root column is in the span of the others. If not, some equation must change. Branch on each possible disappearance, pairwise merger or new owner of a row. A genuine counterexample would persist in at least one branch until the support limit and all possible identifications are exhausted. The branch order and that of the words agree with [the original Python search](support_search.py).

For the rank comparison, each column has Euclidean norm at most five, since it is a signed sum of at most five unit vectors. Hadamard bounds every minor by $5^8=390625<1000003$ for the implemented range. The C program checks primality and this inequality. Therefore reduction cannot change the comparison with rational rank. Hashing only locates candidate states. Equality compares every label of the closed partition. The optional bounded cache can revisit an evicted state. It has a separate exact set of already reported leaves. Closure and branching do not require a cache for termination since a step adds a word or identifies previously distinct labels.

For a positive root test use the [insertions and splittings](SHORT-SUPPORT.md#4-checking-the-actual-boundary). All products without a prescribed value have their own symbols indexed by ordered input pairs. All exterior coefficients are required to vanish. For seven named words, repeatedly delete columns forced to have coefficient zero by a private exterior row. Prefer short columns that share rows with many others. This changes which primitive is returned. The original unpruned ordering sometimes used more than 23 terms, including a 43-term solve. That cost is not a lower bound.

**Negative control.** The original candidates fail on twelve of the 708 leaves for limit six. In the first such case the six words, with integers standing for group labels, are

$$
 (1,6,2,6),\ (6,2,6,12),\ (2,6,12,6),\ (12,6,1,6),\
 (6,1,6,2),\ (6,12,6,1).
$$

Here label 1 is not the identity. Label zero is the identity. Right multiplication by $a=6$ permutes $X=\{1,2,12\}$ in a three-cycle. In each of the twelve cases the same statement holds with the common letter $a$ and the three other letters $X$. The asserted three products are read directly from the partial table. Hence $x a^3=x$ and $a^3=1_G$. With $h=a^{-1}$ add the two product rules $aa=h$ and $hh=a$. Try the following extra five-words for $u,v\in X$ and $l\in\{a,h\}$.

$$
               (a,u,a,v,a),\qquad (u,l,a,v,a),\qquad(l,a,u,a,v).
$$

The twelve full boundary calculations now use 18 words each. This is a finite extension to these leaves. It does not assert that every failure at larger support has a letter of order three.

## 3. Reproduction

Use fresh filenames, the Python pins in [the workflow](../.github/workflows/research.yml) and [the focused RE2 revision](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/ad6b7a45c85e1c9db1aa1e51b7caf12da0b6ffee) at the sibling path. In PowerShell, with Lean installed, one can compile in the Lean directory using `leanc -O3 -DBUNDLED_CLANG -std=c11 ../roadmap/support_tables.c -o ../../tables.exe`. The preprocessor option only supplies standard C library declarations for the bundled compiler. The default C command is

~~~sh
cc -O3 -std=c11 roadmap/support_tables.c -o ../tables
../tables 6 ../six.tab
../tables 7 ../seven.tab
python -X utf8 -IB roadmap/support_extra.py ../six.tab --save ../six.json
python -X utf8 -IB roadmap/support_extra.py ../seven.tab --save ../seven.json
python -X utf8 -IB roadmap/support_verify.py ../six.tab ../six.json
python -X utf8 -IB roadmap/support_verify.py ../seven.tab ../seven.json
~~~

For an independent exhaustive enumeration at six use the slower Python implementation. It compares all tables in order before reconstructing the witnesses. The optional elimination callback leaves the original short-search behaviour unchanged.

~~~sh
python -X utf8 -IB roadmap/support_extra.py ../six.tab --python 6 --replay ../six.json
~~~

| Limit | Recursive calls | Closed states | Shared | Leaves | Largest cost |
|---:|---:|---:|---:|---:|---:|
| 5 | 871679 | 53004 | 95 | 56 | 17 |
| 6 | 20359040 | 1041405 | 993 | 708 | 21 |
| 7 | 482970096 | 21703236 | 8186 | 5050 | 21 |

The row for limit five is reproduced by [the original full command](SHORT-SUPPORT.md#4-checking-the-actual-boundary). The limit-seven file contains 8, 48, 652 and 4342 solutions at four, five, six and seven named words respectively. The maximum costs in these groups are 16, 17, 21 and 11. The ordered table digests in the certificates use SHA-256 on the concatenated byte labels, ignoring text line endings.

**Independent check.** The verifier reads the labels as five-by-five difference arrays, rebuilds products including the order-three consequence, and spells out the six faces of every reconstructed primitive. It checks every table against the enumerator output, all coefficients and the root normalization, and independently checks the selector equations. Doubling a primitive must fail. It does not itself prove exhaustiveness of the enumeration.

The selector is applied here to an explicit unprojected primitive. In general unprojected cycles can survive, for example [the alternating four-generator shuffle](SHORT-SUPPORT.md#4-checking-the-actual-boundary). The universal selected bound is still open.
