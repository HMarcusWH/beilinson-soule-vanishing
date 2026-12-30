# Bar cycles with fewer words than the degree

29 December 2026 · Research proof for review · [Intersections](bar_intersections.py) · [Earlier range](SHORT-SUPPORT.md#2-a-range-in-all-degrees) · [Selector](LINEAR-LAYERS.md#5-a-support-bound-equivalent-to-the-full-target)

**Proposition.** Let $n\ge4$. For any discrete group the antisymmetrization of a normalized rational $n$-cycle on $m<n$ distinct words is zero as a chain. It bounds on at most $((n+1)!-1)m$ normalized $(n+1)$-words. In particular for the selected image in degree $n\ge2q\ge4$ over all fields,

$$
 b(n,q,m)\le n^2((n+1)!-1)m\qquad (m<n).
$$

Keep the smaller [earlier bound](SHORT-SUPPORT.md#1-removing-repeated-vertices) when $2m\le n$, and the [degree-four bound](SHORT-EXTENSION.md) on its own range. These bounds add over any sum of cycles satisfying their respective hypotheses.

## 1. Two matches

A normalized word is a homogeneous list of $n+1$ group elements with adjacent entries different, modulo simultaneous **left** translation. Use representatives with first vertex $1$. Work with a collected cycle, with nonzero coefficient at each word. A word is full if its vertices are all distinct. A full word is ordinary if its vertex set in this normalization is not a subgroup. A word with fewer than $n+1$ distinct vertices will be called repeated.

Consider an ordinary $w=(1,w_1,\ldots,w_n)$ with last vertex $g$. Its $n-1$ internal deletions survive and are distinct. Neither end deletion can agree with an internal one, by aligning the surviving endpoint. Each internal deletion must have another owner in the cycle. Assign it to any one of these other owners $v$. Let $c(w,v)$ count the assignments, putting $c(w,w)=0$. We first bound the number of matches, before any choice of assignments.

- **Internal matches.** If an internal deletion of $v$ matches one of $w$, their endpoints agree. Neither end deletion of $v$ can then match an internal of $w$, by the same endpoint argument. Two different matching rows force $v$ to have the same set as $w$, since the two retained sets cover all vertices of $w$. The two orders agree on every pair except possibly the two omitted vertices, so $v$ swaps just two adjacent internal positions. Such a neighbour matches exactly those two rows. With equal endpoints, two words differing by disjoint swaps have no matching internal rows. Deleting a single vertex cannot repair both swaps.
- **Two end matches.** Otherwise the two ends of $v$ are the only possible matches. If $v$ is a full subgroup list, both normalized end sets lie in its subgroup. Their union would be the whole vertex set of $w$, a contradiction. A repeated $v$ with both ends matching must have its only repetition at the two endpoints, since each end deletion is full.
- **Reverse direction.** Suppose $v$ is ordinary with two end matches. Its last vertex differs from $g$. Write $a=v_1$, so $a\ne1$, and $w^{\hat i}$ for deletion at $i$. For distinct internal $i,j$,

$$
 v=(w^{\hat i},ag)=(1,a\,w^{\hat j}).
$$

Here the second list starts with $1$ followed by the translated list. No internal match in the reverse direction is possible since the endpoints differ. If the suffix of $w$ matched an internal deletion of $v$, alignment at the last vertex would give $a w_1=1$. The list $a w_1,\ldots,a w_n$ contains $a w_j$, so this vertex must be the prepended identity in $v$. Thus $j=1$. Now $i\ge2$ gives $a=w_1$ and $a^2=1$. If $i>2$, comparison in position two gives $w_2=a w_2$, impossible. If $i=2$, then $w_3=a w_2$ and $w_4=a w_3=w_2$, again impossible since $n\ge4$. Reversing both lists and normalizing proves the same for the prefix. Thus two end matches in one direction force **no** match in the reverse direction.

For fixed ordinary $w$ there is at most one repeated $v$ matching twice. In the display $ag=1$, so $a=g^{-1}$ is fixed. Distinct possibilities must omit different $i$ and also different $j$ since either end determines $v$ when its endpoints coincide. Rotate $w$ one place to the left and left multiply by $a^{-1}$ to obtain the list $w'$. Deleting $a^{-1}w_i$ from $w'$ gives exactly $w^{\hat j}$. If there were two possibilities, $w,w'$ would have equal sets and orders agreeing up to at most one adjacent swap. A swap at positions $l,l+1$ would give $a^{-1}w_{l+1}=w_{l+1}$, impossible. Equality gives $w_i=a^i$ and $a^{n+1}=1$, contradicting ordinariness.

## 2. Accounting for disjoint swaps

Join two ordinary words by an edge if one is obtained from the other by swapping adjacent internal positions. Write $D_w$ for the number of neighbours receiving **two** assignments from $w$, and $B_w$ for the number of unordered pairs of neighbours of $w$ that swap disjoint positions. The $D_w$ swaps must be disjoint since one deletion can be assigned only once. Hence

$$
 B_w\ge\binom{D_w}{2},\qquad D_w-B_w\le1.                     \tag{1}
$$

For $o$ ordinary words there are at most

$$
                 o(o-1)+\sum_w (D_w-B_w)                   \tag{2}
$$

assignments to ordinary owners. Indeed start with one per ordered pair of different words. At different endpoints a double is paid for by a zero in reverse by §1. With equal endpoints only the $D_w$ can give doubles. Each pair of neighbours counted at $w$ in $B_w$ gives two zero assignments between those neighbours. It is counted at most twice in the sum of the $B_w$. The relative permutation is the product of two disjoint transpositions, whose decomposition into two transpositions is unique up to order. This proves (2). In equality, every such disjoint pair must be counted twice, and there can be no other zero between ordinary words with equal endpoints. In particular each disjoint pair occurs in its full commuting square.

## 3. Repeated words cannot supply an extra direction

Assume $o>0$ and $m\le n-1$. Call a repeated word bad if it has at most $n-1$ distinct vertices. It cannot supply any internal row of an ordinary word. Let $b$ count these bad words. Among the remaining nonordinary owners each supplies at most one match per ordinary word, except for at most one repeated double per ordinary word. Thus

$$
 o(n-1)\le o(m-1-b)+\sum_w (D_w-B_w)+o\le o(m+1-b).
$$

If $b>0$, equality is necessary, with $b=1$. Every ordinary $w$ has an assigned repeated double $v$ and $D_w\ge1$. Choose a neighbour $u$ receiving two assignments from $w$. Its swapped positions are disjoint from the two omissions assigned to $v$. Neither end of $v$ can then be an internal row of $u$. Its vertex set would require the same omitted element, leaving the swapped order different. All internal deletions of $v$ have repeated endpoints. Therefore $c(u,v)=0$, an extra loss on a nonbad owner, contradicting equality. This proves $b=0$.

Let $R$ be the number of repeated words and $\mathcal T$ the repeated words whose endpoints coincide. For $w\in\mathcal T$ its $n-1$ internal deletions are distinct, nondegenerate, and have repeated endpoints. Its ends are full. Only repeated words can cover these internal rows. An internal match requires the same endpoints, so the owner also lies in $\mathcal T$. Two internal matches again give an adjacent swap. To see this, compare the ordered interiors of the lists, which are distinct-vertex lists. Two end matches would require $v_0=v_{n-1}$ and $v_1=v_n$, making $v$ bad. Thus on $\mathcal T$ the same assignment count (1)–(2) applies with just the internal swaps. There are no doubles from outside $\mathcal T$. If $\mathcal T$ were nonempty, we would get $n-1\le R$ on averaging. But $R\le m-o\le n-2$. So $\mathcal T$ is empty.

## 4. The equality case

Now no nonordinary owner can match twice. By (1)–(2),

$$
 o(n-1)\le o(m-1)+\sum_w (D_w-B_w)\le om .
$$

Equality is necessary throughout. It holds for **every** assignment. In particular $m=n-1$ and at every vertex $D_w-B_w=1$, so $D_w$ is one or two. Use the directed graph $w\to u$ of the assigned internal doubles for one fixed assignment.

**Each double is mutual.** If $w\to u$, the swap at $u$ going back to $w$ cannot overlap another swap at $u$ going to a distinct neighbour $v$. Overlapping swaps would make $w,v$ differ by a three-cycle. Their only common deletion removes the middle vertex of the three in $u$, a row already assigned by $w$ to $u$. The zero $c(w,v)$ would concern equal endpoints and would not come from disjoint swaps, contrary to equality in (2). It follows that if $u$ did not assign both rows back to $w$, its $D_u$ assigned swaps and the swap to $w$ would all be disjoint. This gives $B_u\ge\binom{D_u+1}{2}$, impossible.

**The two rows have no third owner.** If a row assigned in a double $w\to u$ had an additional owner $v$ not adjacent to $w$, reassign this one row to $v$. Then $D_w$ drops while $B_w$ is unchanged, contradicting equality for every assignment. By mutuality any third owner must therefore be adjacent to both $w$ and $u$. This would be a triangle of transpositions, impossible by permutation parity.

A vertex with two assigned swaps lies in a commuting square by equality in (2). Each of the two neighbours therefore has $B\ge1$ and hence two assigned swaps as well. Thus the mutual graph has constant positive degree one or two on each component. Along an edge the cycle coefficients of the two words agree, since one of the shared deletions occurs in adjacent positions in the two words, with opposite signs and no third owner. Their antisymmetrizations have opposite signs. Summing over the edges of a component and dividing by its degree proves that the alternating image of all ordinary words is zero.

## 5. Alternation and the selector

The remaining full lists are orderings of finite subgroups of size $n+1$. Consider the alternating complex on finite subsets modulo left translation, with an ordering for orientation. Its image under signed permutation averaging embeds in the normalized homogeneous chains, since each signed orbit is disjoint from the others and is either zero by an odd stabilizer or nonzero. Alternation commutes with deletion. A subgroup $H$ with nonzero orientation has its $n+1$ faces in one orbit, with the same oriented contribution since left multiplication is transitive and preserves orientation. No nonidentity translation fixes $H$ minus one point. Two different subgroups of size $n+1$ cannot have translated faces in common. A nonempty intersection of cosets is a coset of the intersection of subgroups, of size at most $(n+1)/2<n$ unless the subgroups coincide. Hence the boundary is injective on the surviving subgroup orientations. Repeated words have alternating image zero. Since the cycle has zero boundary, the remaining subgroup contribution also has alternating image zero.

The [equivariant homotopy](SHORT-SUPPORT.md#1-removing-repeated-vertices) between identity and alternation uses at most $\sum_{j=1}^n j\,j!=(n+1)!-1$ terms per word. Its application to the entire cycle gives the asserted filling. Applying the block and exterior homomorphisms to this primitive and taking their prescribed rational linear combination gives the selector bound. No weights or characteristics are excluded.

The following finite tests check the match classifications on small cyclic and dihedral groups. The argument above does not depend on these examples.

~~~sh
python -X utf8 -IB roadmap/bar_intersections.py --full
~~~
