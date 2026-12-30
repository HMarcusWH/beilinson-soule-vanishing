# Filling projective loops and controlling the fifteen positions

**Beilinson–Soulé research handoff · 30 December 2026**

## Main results

1. **Finite loop correction.** For a projective cycle, split the face identifications into generator steps and follow the induced paths on triples. They give a finite matrix of projective transformations. If each row has at most two nonzero terms, the cycle bounds. The same proof works whenever the support average in §2 passes its exact check. There is no finite-orbit assumption on the original loop group.
2. **A broader group criterion.** In characteristic zero, a cycle with a gluing whose loop group has rational homological dimension at most two bounds. The proof in §4 uses the fact that the pairs with large stabilizer form a matching. This is a sufficient condition. Computing that dimension for an arbitrary subgroup is a separate problem.
3. **A concrete filling.** The new test has 192 distinct oriented pentads, 480 paired faces and a chosen loop group without a finite orbit even over an extension of $\mathbb Q$. Starting from the pentads, the solver recovered a filling by 424 six-tuples. There are 46,080 distinct ordered two-permutation endpoints. This is an engineered stress test over $\mathbb Q$. It checks the construction in a case the previous finite-orbit criterion cannot certify using the same gluing.
4. **Endpoint identity.** On any generic projective cycle the fifteen separate endpoint distributions of the two-permutation expression are multiples of **one common vector** with coefficients $0,1,-1$. The cut $123\mid456$ vanishes automatically.
5. **Relative distribution theorem.** Given a full lift, a prescribed set of fifteen rational-function distributions is realizable by another lift with the same ordered endpoint exactly when the three linear conditions in §6 hold. In particular the single signed direction in result 4 can be retained over the rational parameter. All fourteen independent orthogonal combinations then vanish simultaneously.

The universal question is still open. In particular result 5 requires a lift for the **total** symbol sum. It cannot supply that lift from endpoint data alone. The tests below are exact finite computations. The general theorems are paper arguments, without a new Lean build.

## 1. Starting point and the repository transfer

Work with rational coefficients. Let $X=\mathbf P^1(E)$, $G=\mathrm{PGL}_2(E)$ and $C_j=\bigwedge^j\mathbb Q[X]$. Write $d$ for alternating deletion beginning with a positive sign and $P_j=(C_j)_G$ for coinvariants. A pentad is in $C_5$. A six-point filling is in $C_6$. Use $p_xv=[x]\wedge v$. Then $dp_x+p_xd=1$, including repetitions, which vanish in the exterior algebra.

Use the supplied *Projective-stars*, Theorem 1.1, and *Simultaneous-lifts*, Theorem 1.1, for the distinction between the boundary of an actual lift and its image in coinvariants. The free-group calculation in *Plane-models*, §3.4, suggests expanding words before attempting to cone. *Paired-configurations*, §§1–4, supplies the two-permutation expression. *Six-tuples*, §§1–2, supplies the ordered label model. The packaged BS-Termination.md gives the earlier explicit lift of an individual generic six-point boundary.

| Source checked | What was used | Limit of the transfer |
|---|---|---|
| Zeta23 [SeparatorTree](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorTree.lean#L230-L253) | Reindex opposite directed occurrences together and compute the final remaining sum. | A tree does not control non-tree terms. We retain all of them. |
| math [CellModule](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/CellModule.lean#L37-L50) and [boundary of a word](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/CellModule.lean#L55-L70) | Fox multiplication, inverse and boundary formulas. | Here transformations act on tuples from the left and our lists of letters are chronological. |
| math [RelationSplit](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/RelationSplit.lean#L63-L85), [hypothesis](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/RelationSplit.lean#L13-L30) and [PictureChains](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/PictureChains.lean#L111-L124) | The word-area retraction pinpoints where a stronger argument would need information on relations among relations. | The retraction assumes the stated zero-charge property and is additive. It does not automatically split the matrix on edge-cycle coefficients. |
| gln [CrossedHomomorphism](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/OpenGroupSplitting/FoxCalculus/CrossedHomomorphism.lean#L10-L24), [cyclic resolution](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/GroupHomology/InfiniteCyclicResolution.lean#L21-L49) and [cone](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/Complexes/KroneckerClass/Affine/ConeHomotopy.lean#L30-L63) | Keep track of the coefficient action in each product. Test finite support before using a contraction. | Invariance under one infinite cyclic free shift forces zero, but projective pairs can have nontrivial stabilizers. |

The archive includes 15 checked ranges in 11 source files. Sources.md and sources.csv fix the revisions and passage hashes. These are structural sources and were checked against Git objects. The new proofs are given below.

## 2. A finite correction from relator words

### 2.1 From paired four-faces to a matrix

Let $C\in C_5$ have $[dC]=0$ in $P_4$. Choose projectivities $g_1,\dots,g_m$ and actual four-chains $F_i$ so that

$$
 dC=\delta F,\qquad \delta F=\sum_i(g_i-1)F_i.
$$

This is exactly what paired opposite four-faces supply. A reversed occurrence uses $(g^{-1}-1)v=-(g-1)g^{-1}v$. One can also choose new representatives along a spanning tree and use the remaining loop maps. For a face killed by an odd stabilizer one can work with twice the coefficient and divide at the end. Write $Y_i=dF_i$. Then $\delta Y=0$ on actual triples.

For a word $r=(a_1,\ldots,a_k)$ of nonzero signed indices in chronological order, let $P_0=1$, $P_j=g_{|a_j|}^{\operatorname{sgn} a_j}P_{j-1}$. Use only words with $P_k=1$ in the actual projective group. In column $r$ of a matrix $D$, put in row $i$ the sum of

$$
 +P_{j-1}\quad(a_j=i),\qquad -P_j\quad(a_j=-i).
$$

Entries act by transport, extended linearly. Combine identical transformations in the same entry. A row term is a nonzero scalar times one transformation applied to one column. The identity
$\delta D=0$ follows by summing $P_j-P_{j-1}$. Every operator commutes with $d$.

**Finite extraction lemma.** There is always a finite list of such words and triangle coefficients $T_r\in C_3$ satisfying $dF=DT$.

Replace an oriented triple by the signed average of its six orderings in the free ordered space. This section is equivariant. For each coefficient of $Y_i$ draw the arc from the ordered triple $t$ to $g_i t$. Reverse negative arcs and take positive masses. Conservation at every ordered triple is exactly $\delta Y=0$. Follow positive arcs until a vertex repeats. Subtract the minimum weight on the resulting directed circuit. Each step deletes at least one arc and introduces none. The product around the circuit fixes three ordered distinct points, so is the identity projectivity. Its column applied to the initial triple with that mass recovers the circuit. Return to alternating triples. Rotation changes the initial triple by a prefix, and reversal changes the sign. Both conventions are implemented in relators.py. No group presentation or global word-problem oracle is required.

### 2.2 The remaining test

Put $W_r=dT_r\in C_2$. Then $dW_r=0$ and $DW=0$. A sufficient correction is

$$
 dQ_r=W_r,\qquad DQ=0,\qquad Q_r\in C_3. \tag{1}
$$

For a fixed matrix, (1) is equivalent to the existence of a closed coefficient vector $V$ with $DV=dF$. Take $V=T-Q$. To see why this solves the original problem, fix any points $x,y$ and set

$$
 R_r=p_x V_r,\qquad U=F-DR,\qquad B_i=p_x U_i,\qquad
 L=p_y(C-\delta B).
$$

Now $dR=V$, $dU=dF-DV=0$, $dB=U$, and $\delta U=\delta F$. Thus $d(C-\delta B)=0$ and

$$
 \boxed{C=dL+\sum_i(g_i-1)B_i.} \tag{2}
$$

This is an equality on actual ordered exterior generators. Every new row is included. Only after checking (2) do we pass to coinvariants.

### 2.3 The two-term theorem

For a nonzero finite edge cycle $w$, let $S(w)$ be the set of vertices in its nonzero edges after coefficients have been combined. Set

$$
 A(w)=\frac{1}{|S(w)|}\sum_{x\in S(w)}p_xw,\qquad A(0)=0.
$$

Then $dA(w)=w$, $A(gw)=gA(w)$, and $A(cw)=cA(w)$ for rational $c$. These statements follow respectively from the cone identity, permutation of the support and preservation of nonzero support under rescaling.

**Theorem.** If every row of $D$ has at most two terms after combination, $Q_r=A(W_r)$ satisfies (1). The same holds if in each row the evaluated terms split into zero singles and opposite pairs.

Indeed a single term in $DW$ must be zero. In a two-term row, $agW_r=-bhW_s$. Applying $A$ to this equality gives $agA(W_r)=-bhA(W_s)$, including self-pairings. Sum over the disjoint pairs. More generally, an arbitrary number of terms with a common transported vertex support may be grouped if their sum is zero, because on that support the average uses the same linear map. The unrestricted test is simply to compute $DA(W)$ in full.

A geometric sufficient condition is that the triple flows admit a decomposition over a list of relation words using each generator at most twice across the entire list, with arbitrary triangle coefficients on those words. A single closed orientable surface word $\prod[a_i,b_i]$ has this incidence property. The condition concerns the words realizing $dF$, not just the existence of a relation in the loop group.

**Stopping measure.** Circuit extraction strictly decreases the number of positive arcs. The support average then uses the vertices already present in each edge coefficient. The final assembly uses two cones and the recorded finite matrix. No recursive processing of new labels occurs.

### 2.4 Exact scope of the test

If arbitrary finite enlargements of the generator and relator lists are allowed, solvability of (1) for some list is also necessary for a projective filling. To see this, write a filling as (2), adjoining generators for the finitely many transports and padding $F$ by zeros. Then $\delta(F-dB)=0$. Repeat circuit extraction on ordered **four**-tuples with the signed $1/24$ section. This gives $F-dB=D'R'$ for finite relator columns. Consequently $dF=D'dR'$ has closed coefficients. Append those columns to $D$, use the closed coefficients there and subtract from the original $T$ padded by zeros. This gives (1).

This converse is an exact characterization. It does not bound the necessary enlargement. In particular one may not assume that $A$ is additive on arbitrary four-term rows. The stress test in §3 gives a failure of precisely that assumption.

## 3. What the replay actually proves

The fixture starts from two unipotents

$$
 a=\begin{pmatrix}1&3\\0&1\end{pmatrix},\qquad
 b=\begin{pmatrix}1&0\\3&1\end{pmatrix}.
$$

Let $K=aba^{-1}b^{-1}$ and $h=K+2I$ using the normalized matrix representative in fixture.py. Put $c=hbh^{-1}$ and $e=hah^{-1}$. Since $h$ commutes with $K$, the product $[a,b][c,e]$ is the identity. Triangulated prisms between transported tetrahedral boundaries give the signed test input. This is deliberately constructed to test a surface relation. The solver receives only pentads.csv. In the clean replay the fixture generator is deleted before the solve.

| Independent check | Result |
|---|---:|
| Distinct alternating projective pentads | 192 |
| Matched four-faces | 480 pairs |
| Literal pairs in the recovered charts | 384 |
| Other pairs | 24 for each of four repeated transformations |
| Distinct nonidentity based loop maps | 12 |
| Ordered triple arcs and directed circuits | 192 and 24 |
| Canonical words after grouping | 1 |
| Output | 424 six-tuples and 124 explicit transported pentads |
| Original normalized ordered two-permutation endpoints | 46,080 |
| Mixed or auxiliary four-sets checked for the six-point formulas | 133,560 |

The detected loop group contains $x\mapsto x+3$ and an element moving infinity. In characteristic zero a finite orbit under that translation can contain only infinity. The second map rules this out. This is a proof for the recovered gluing, even over an extension field. It makes no claim about every possible choice of projectivity on those faces.

The recovered chronological word is $(-4,-3,1,3,-1,2,4,-2)$. The corresponding $T$ has four triangles and is closed. Thus this instance needs the relator step but no further edge correction. The initial construction gave a 432-term filling. Reconstructing the word in its canonical order gave the packaged 424-term version. There is no minimality claim.

**Checks against false positives.** The independent checker uses only pentads.csv, filling.csv and moves.json. It checks (2) before quotienting and rejects one reversed coefficient. On a second test with the previous six-point boundary, changing the face identifications gives eleven nonclosed triangle coefficients and fifteen two-term rows. The support average clears them all. On the 192-pentad test another valid set of identifications produces 384 two-term rows and 96 four-term rows. All two-term rows pass. The latter leave 384 nonzero triangle entries in total. The solver finds the successful maps by looking for repeated projectivities among the four choices per face. That search is a heuristic for these inputs. Equality (2) is the certificate.

**Keeping the failed maps in the system.** The extra replay in extend.py uses the 424-term witness to test the converse of §2.4. It keeps all 480 old generator slots and 422 old words. Append the four successful generators, pad the original $F$ by zeros, and form $K=(F_{\rm old},-dB_{\rm good})$. Then $\delta K=0$ and $dK=dF$ in the padded list. Circuit extraction on 14,592 ordered four-tuple arcs gives 6,144 circuits, grouped into 481 additional words with four-chain coefficients $S$. For the new columns $D'$ we have $K=D'S$. In the enlarged matrix use $Q=(T,-dS)$. This has the prescribed boundary and $[D,D']Q=0$. The program also checks the correction from the failed support average as an explicit $dV$ in §8. Every one of the 484 generator rows is tested, including the four new ones. The old 384 entries disappear. This demonstrates transfer of a successful solution to the enlarged original system. It uses that solution as input, so it is not an independent way of finding it.

**Back to the six-label problem.** A generic pentad has six distinct anharmonic values per four-set and disjoint orbits for its different four-sets. The same condition on every four-set holds for each output six-tuple. For a projective pentad $P$ let

$$
 z(P)=\sum_{h\in S_5}\operatorname{sgn}(h)
 \big((Ph,Ph\pi_4)-2(Ph,Ph\pi_{23})\big),
 \qquad \pi_4=02341,\quad\pi_{23}=12043
$$

in zero-based one-line notation, with the two factors normalized separately. It is alternating in $P$ and invariant under a common projectivity. Thus (2) implies $z(C)=z(dL)$ **as an ordered endpoint chain**. All individual end pairs are kept. Apply BS-Termination.md §§4–6 to each of the 424 six-tuples, with the displayed coefficients. The split endpoint condition follows from §5 below. For an arbitrary bounding chain of a generic input, the relative moving argument in §7 of that note permits generic bounding six-tuples over an infinite field.

The kit supplies a sequential generator for the resulting split lift. It verifies all four-set conditions and all 46,080 input endpoints, together with the projective filling. It decodes a sample rational summand and tests both telescopes on the first six-tuple. It does **not** expand the complete product of 424 large rational-function constructions. The transfer to all cells uses the formulas proved in the earlier note.

## 4. A criterion for the loop group in characteristic zero

Here is a separate argument that does not require the two-term condition. Let $H\le\mathrm{PGL}_2(E)$ and let $\mathrm{hd}_{\mathbb Q}H\le k$ mean $H_i(H;M)=0$ for every rational $H$-module $M$ and every $i>k$. The assumption is on **all coefficients**. It passes to subgroups by induction of coefficients and Shapiro's lemma.

**Proposition.** Suppose $E$ has characteristic zero and $k\ge1$. If $\mathrm{hd}_{\mathbb Q}H\le k$, then
$$
 H_k(H;Z)=0,\qquad Z=\ker(d:C_2\to C_1).
$$
In particular at $k=2$ every projective pentad cycle admitting face gluing with such a loop group bounds. This includes the case where the generators after tree trivialization lie in any larger group having the indicated dimension bound.

**Proof.** Call a pair of distinct points large if its pointwise stabilizer in $H$ has rational rank at least $k$. A pointwise stabilizer is a subgroup of $E^\times$ after the pair has been moved to $0,\infty$.

First show that large pairs form a matching. Put one such pair at $\infty,0$, with a free abelian subgroup $A\simeq\mathbb Z^k$ of dilations in its stabilizer. If another large pair contains infinity and a different finite point, its stabilizer contains a nonidentity dilation about that different point. Commuting this map with a nonidentity dilation about zero produces a nontrivial translation. Let $M$ be the additive subgroup generated by all $A$-conjugates of that translation. Then $M\rtimes A\le H$. Characteristic zero implies $M$ has positive rational rank. If its rank exceeds $k$, it contains $\mathbb Z^{k+1}$, impossible by the dimension bound.

Otherwise let $r=\dim_\mathbb Q(M\otimes\mathbb Q)$, so $1\le r\le k$. Use the dual line $V=(\bigwedge^r(M\otimes\mathbb Q))^\vee$ with the $A$-action inflated to the semidirect product. Rational homology of $M$ is its exterior algebra, by taking the directed union of its finitely generated free abelian subgroups. The homology spectral sequence of the extension has
$$
 E^2_{k,r}=H_k(A;H_r(M;\mathbb Q)\otimes V)=H_k(A;\mathbb Q)\ne0.
$$
No incoming differential can come from beyond column $k$, and no outgoing differential can go above row $r$. This forces nonzero homology in degree $k+r$, another contradiction. This proves the matching claim at either endpoint.

Let $C_2'$ be the oriented edge module after discarding the large pairs. Projection $Z\to C_2'$ is injective, since no nonzero finite edge cycle is supported on a matching. Every remaining unordered-pair stabilizer has a pointwise subgroup of index at most two and rank less than $k$. Its degree-$k$ homology with the orientation character vanishes by the exterior formula on that subgroup and finite group averaging. By Shapiro on each orbit, $H_k(H;C_2')=0$. The exact sequence of the injection shows $H_k(H;Z)\to H_k(H;C_2')$ injective, because the cokernel has zero homology in degree $k+1$. This proves the proposition's homology assertion.

Finally
$$
 \cdots\longrightarrow C_6\longrightarrow C_5\longrightarrow C_4
 \longrightarrow C_3\longrightarrow Z\longrightarrow0
$$
is a rational projective resolution of $Z$ as an $H$-module. Exactness is the cone identity. A tuple of length at least three has finite setwise stabilizer, since a projectivity fixing three ordered points is the identity. Its signed orbit module is induced from a projective rational module of this finite stabilizer. Consequently degree two of the coinvariant resolution is exactly pentad cycles modulo six-tuple boundaries for $H$. A choice of charts along the gluing tree gives such an $H$-cycle. Project its filling to $G$-coinvariants. This proves the application. $\square$

The standard homology inputs are [Clara Löh, Group Cohomology, Theorem 1.7.8 and §3.2.3](https://loeh.app.ur.de/teaching/grouphom_ss19/lecture_notes.pdf). The matching and projection arguments above are included explicitly. For any characteristic the same projection proof at $k=2$ works if the large-pair graph is known to be a forest and the same homological dimension hypothesis holds. The nontrivial-translation argument in positive characteristic would require a replacement.

**What cannot be inferred.** The fact that the face graph is one-dimensional gives a free source for its loop group. A quotient of a free group can have much higher homological dimension. No bound of two is being assumed for arbitrary projective holonomy. Even three independent dilations give a subgroup $\mathbb Z^3$ over $\mathbb Q$. Such a group is easy by a common fixed point but illustrates why a dimension bound is not automatic.

## 5. All fifteen endpoint distributions

For the rest of the note a symbol is an allowed unit $[w]$ with $[w^{-1}]=-[w]$. Over $E$ allowed means $w\ne0,1$. In the rational-function setting of §6 use the residue test there. Let $A_{ij}$ denote the one-position distribution, namely the linear extension of $[x_ix_j/K]$ on ordered sextuples. Index edges from 1 to 6. Write $\Gamma=\sum A_{ij}$ and $N=\sum_{i\le3<j}A_{ij}$.

For $r$ define the three transforms $r,(r-1)/r,1/(1-r)$. For $\phi(t)=t,-t,t^2$ let $f_\phi(r)$ be the sum of their three symbols after applying $\phi$. For a pentad $P$ put
$$
 F_\phi(P)=\sum_{i=0}^4(-1)^i f_\phi(\operatorname{cr}(\partial_iP)).
$$
Write $F_+,F_-,F_2$ in the order above. Each $f_\phi$ is alternating in the four points. A transposition replaces the three arguments by a permutation of their inverses, and all three choices commute with inversion. The generic conditions avoid forbidden special values. Thus all three $F$ sums vanish on projective cycles.

Define $R(P)=A_{13}z(P)-16F_+(P)$. The complete table is below. A row stands for the linear combination of the four column headings. Edges in the same row have identical formulas.

| Edges | $F_+$ | $F_-$ | $F_2$ | $R$ |
|---|---:|---:|---:|---:|
| 12 | 16 | 0 | 8 | 0 |
| 34, 56 | 16 | −8 | 0 | 0 |
| 13, 16, 24, 26, 35, 45 | 16 | 0 | 0 | 1 |
| 14, 15, 23, 25, 36, 46 | 0 | 0 | 0 | −1 |

In particular
$$
 \Gamma z(P)=144F_+-16F_-+8F_2,\qquad Nz(P)=80F_+-8F_-.
$$

**Verification by formal brackets.** Use a signed Laurent monomial on the ten independent ordered brackets $\langle ij\rangle$ for $i<j$, and negate when reversing a bracket. For an ordering $(a,b,c,d,e)$ put
$$
 u=\frac{\langle db\rangle\langle ca\rangle}
          {\langle da\rangle\langle cb\rangle},\quad
 v=\frac{\langle eb\rangle\langle ca\rangle}
          {\langle ea\rangle\langle cb\rangle},\quad
 u-v=\frac{\langle ca\rangle\langle ba\rangle\langle de\rangle}
 {\langle cb\rangle\langle da\rangle\langle ea\rangle}.
$$
The formulas for $1-u,1-v$ interchange $b,c$. These identities follow by determinants. For each of 120 orders and each of the two target permutations, take the componentwise target/source ratios $(a',b',c',d',g')$ of $(u,1-u,1-v,v,u-v)$. Form
$$
 x=(a',c',a'c'b'/g',a'c'd'/g',b'd'/g',b'd'),\qquad K=a'c'b'd'/g'.
$$
Add each $x_ix_j/K$ to its own counter with the signed coefficient of §3, using the negative coefficient at the inverse key. The key is one sign bit and ten integer exponents. The independent computation of the three $F$ vectors and subtraction gives the table. The program universal.py checks all 3,600 contributions by integer operations. The three face vectors have 15 keys each. The remaining 60 keys in $R$ have coefficients $\pm2$. These disjoint supports are tested before specialization. After the determinant formulas, no unproved independence of actual bracket values is required. Any further coincidences preserve the identities.

Let $\eta$ be the final column, as a vector of length 15. For every generic cycle $C$,
$$
 (A_{ij}z(C))_{i<j}=\eta R(C). \tag{3}
$$
This is at most one direction. For a particular cycle $R(C)$ can be zero. Every vertex sum of $\eta$ is zero. Of the 70 labelled cubic nine-edge graphs, 4 of the 10 complete bipartite cuts and 12 of the 60 triangular prisms have indicator orthogonal to $\eta$. These 16 sums vanish simultaneously at the endpoint without assuming $R(C)=0$. Other graphs may still vanish on particular inputs.

The identity is an endpoint calculation. Substituting independently chosen rational paths for its symbols would not preserve the defining sextuple equations. Section 6 explains the exact passage to paths.

## 6. Relative control of all positions over the parameter

Take an infinite field $E$ and $S$ the semilocal ring of rational functions in $T$ regular at 0 and 1. Put $\bar T=1-T$, $L=\{a\in S^\times:a\bar a=1\}$, $e(a)=a(1)$. A label is allowed if $e(a)\ne1$. Let $\mathcal A$ be the rational space on allowed labels modulo inversion, $\ell:\mathcal A\to L\otimes\mathbb Q$ the additive logarithm. This is a formal map, so $\ell([ab])=\ell([a])+\ell([b])$ whenever the three brackets are defined. Use $\log a$ for the image of an arbitrary unit of $L$ in the rationalized group. Let $\mathcal B$ be the free rational space on ordered projective configurations of *Six-tuples*. They satisfy
$$
 \prod x_i=K^3,\quad\sum x_i=K\sum x_i^{-1},\quad
 x_i,K\in L,\qquad x_i x_j/K\text{ allowed}.
$$
Common scaling $x\mapsto ux$, $K\mapsto u^2K$ is understood. Write $e$ also for the induced ordered endpoint and label maps.

**Theorem.** Fix any $b\in\mathcal B$ and fifteen proposed distributions $v_{ij}\in\mathcal A$. There exists $b'$ with $eb'=eb$, $\Gamma b'=\Gamma b$ and $A_{ij}b'=v_{ij}$ for every position if and only if

1. $ev_{ij}=eA_{ij}b$ for every edge.
2. $\sum v_{ij}=\Gamma b$.
3. There exist $\xi_i\in L\otimes\mathbb Q$ such that $\ell(v_{ij})=\xi_i+\xi_j$.

Necessity of the third condition follows on a generator by taking $\xi_i=\log x_i-\tfrac12\log K$, then extending linearly. We prove sufficiency in two steps.

### 6.1 Adjusting two vertex sums with eighteen ordered terms

Put $S_i=\sum_{j\ne i}A_{ij}$, with indices sorted inside $A$. For $h\in L$ with $e(h)=1$ write $F_h(a)=[ha]-[a]$ for any allowed $a$. We will give an ordered chain in $\ker e\cap\ker\Gamma$ whose vertex sums are
$$
 (F_h(a),-F_h(a),0,0,0,0). \tag{4}
$$
The case $h=1$ needs no terms. Otherwise introduce
$$
 t(a)=\frac{1-ha}{1-a},\qquad a(t)=\frac{1-t}{h-t},\qquad
 x(t)=e\left(\frac{t-1}{h-1}\right).
$$
For $t=t(a)$ one has $\bar t=t/h$ and $x(t)=e(a)/(e(a)-1)\notin\{0,1\}$. Conversely use $t$ with $\bar t=t/h$ and $(t-1)/(h-1)$ regular at both ends with second residue $x\notin\{0,1\}$. Writing $X=(t-1)/(h-1)$ gives $\bar X=1-X$ and $a=X/(X-1)$. Thus $a$ is an allowed norm-one unit. All such $x$ are available by choosing $e(a)=x/(x-1)$ and lifting any nonzero residue $c$ via
$$
 l_c=\frac{1-T+cT}{T+c(1-T)}.
$$
Write $t^*=h/t$. Then $a(t^*)=1/(ha(t))$, $x(t^*)=1-x(t)$ and $f(t^*)=f(t)$ where $f(t)=F_h(a(t))$.

**The four entries.** Choose four such $t_i$ with $\prod t_i=h^2$ and set $a_i=a(t_i)$, $K=1/(h\prod a_i)$,
$$
 X=(h,1,Ka_1,Ka_2,Ka_3,Ka_4).
$$
The product equation is automatic. The identity
$$
 \prod(1-ha_i)-h^2\prod(1-a_i)
 =h(h-1)\left[-1-h^{-1}+\sum a_i-h\sum_{i<j<k}a_i a_j a_k
                         +h(1+h)\prod a_i\right]
$$
shows that the trace equation holds, since the bracket equals the trace equation after rearrangement and multiplication by $1/K$. The labels are $h/K$, the eight $ha_i,a_i$, and $Ka_i a_j=1/(h a_k a_l)$ on complementary pairs. Thus it suffices to avoid residue 1 in every product of two $a_i$ and the product of all four. Let $D(X)=X-(12)X$ denote the actual ordered difference with the first two positions exchanged. It has zero endpoint because $e(h)=1$, and zero full sum. Its first vertex sum is $\sum_i f(t_i)$, its second the negative, and the other four are zero.

**Producing a pair sum.** Given $t,v$ having distinct $x$ values, put $r=t/v$ and $\rho=e((r-1)/(h-1))=x(t)-x(v)\ne0$. For a choice $u$ consider the pair $(u,(u/r)^*)$. Its product is $hr$ and its first parameters are $y,1-y+\rho$ where $y=x(u)$. Indeed $\bar r=r$ and $x(u/r)=y-\rho$. The required quotients are regular at both ends since $r$ is a unit and $r-1$ is divisible by $h-1$ in $S$.

Take three choices $u_1=t,u_2,u_3$ such that each $y_i,y_i-\rho$ avoids 0 and 1, all $y_i$ are distinct and no two sum to $1+\rho$. These are finite exclusions. For a pair of indices $i,j$, use the pair for $u_i$ and the stars of the two entries for $u_j$. The four parameters are
$$
 y_i,\quad1-y_i+\rho,\quad1-y_j,\quad y_j-\rho.
$$
Their $t$ product is $h^2$. No two parameters sum to 1, exactly the condition that no two $a$ residues multiply to 1. For the total product, the product of the $a$ residues of an unstarred pair with parameter $y$ is
$$
 P(y)=\frac{y(1-y+\rho)}{(y-1)(\rho-y)}
     =1+\frac{\rho}{(y-1)(\rho-y)}.
$$
The product for all four is $P(y_i)/P(y_j)$. Equality $P(y_i)=P(y_j)$ would require $y_i=y_j$ or $y_i+y_j=1+\rho$. This verifies every label, including the edge 12.

Write $D_{ij}$ for this ordered difference. Its first vertex sum is $b_i+b_j$ with $b_i=f(u_i)+f(u_i/r)$. Therefore $(D_{12}+D_{13}-D_{23})/2$ realizes $f(t)+f(v)$. Finally, using two other distinct parameter values $v,w$, combine the three pair sums as
$$
 f(t)=\tfrac12\big((f(t)+f(v))+(f(t)+f(w))-(f(v)+f(w))\big).
$$
This gives (4) with at most nine differences, or eighteen ordered terms. The halves are in the coefficient field $\mathbb Q$. No division by 2 in $E$ is used. The replay verifies the balances, norm, all 270 labels, endpoint and all six vertex sums over $\mathbb Q(T)$, including a separate example at $e(a)=-1$.

### 6.2 Removing the remaining edge vector

Start with $v_{ij}-A_{ij}b$. Its entries have zero endpoint, its total is zero and its logarithm is of vertex form. The kernel of label evaluation is spanned by $[w']-[w]$ with $e(w')=e(w)$. Orient each inverse pair consistently by residue and subtract one representative in each fiber. When the residue equals its inverse use $[w]=([w]-[w^{-1}])/2$. Each difference is $F_h(w)$ for $h=w'/w$.

The six vertex sums add to twice the total, hence to zero. Apply (4) with positions $i,6$ for each $i=1,\ldots,5$, by linearity. Subtract the images of the resulting corrections. All six remaining vertex sums are now zero. Their logarithms are still of vertex form by necessity on each correcting configuration. If these logarithms are $\xi_i+\xi_j$, the zero-star equations give $4\xi_i+\sum_j \xi_j=0$ for every $i$. They force every $\xi_i=0$. Each remaining edge coefficient is thus in
$$
 \mathcal K=\ker e\cap\ker\ell\subseteq\mathcal A.
$$

**Rectangles.** For four distinct positions $i,j,k,l$ use the edge vector $e_{ik}-e_{jk}-e_{il}+e_{jl}$ where $e_{ab}$ is a coordinate basis vector. These rectangles span the zero-star subspace over $\mathcal K$. The ten edges among positions 1 through 5 have sum zero and determine the five incident to 6. Transfer between two of the ten edges sharing a vertex by using 6 as the fourth corner. A spanning tree on the ten edges under adjacency by intersection needs nine transfers. The code checks this basis explicitly.

It remains to realize a rectangle times $u\in\mathcal K$. Clear denominators and orient as above to write an integer multiple of $u$ as $\sum([w_i']-[w_i])$ with equal endpoints in each pair. The product $\prod h_i$ for $h_i=w_i'/w_i$ has zero rational logarithm and is therefore torsion. A torsion rational function in $E(T)$ is constant. Its endpoint is 1, so $\prod h_i=1$ exactly. Pick a baseline $b_1=l_c$ avoiding residue 1 and every $e(w_i)^{-1}$. Update $b_{i+1}=h_i b_i$.

For each step take the four-cut sextuple of BS-Termination.md §6 with $a=w_i$, $b=b_i$, $h=h_i$. Namely
$$
 s=l_d,\quad
 K=s\frac{1+h-1/a-1/b+(1-hab)s}{(1+1/h-a-b)s+1-1/(hab)},
 \qquad X=(h,1,aK,bK,s,K/(habs)).
$$
The earlier determinant argument ensures an allowed choice of $d$ outside finitely many residues. Place the first four entries in the four designated positions. Apply the two swap differences $(1-(ij))(1-(kl))$. The endpoint vanishes by the first swap and the total by symmetry. Its edge vector is exactly the rectangle times $F_h(a)-F_h(b)$. The baseline terms telescope and $b_{m+1}=b_1$. Divide by the cleared multiple. This realizes every remaining rectangle and finishes the theorem.

**What forces termination here.** The vertex step processes a fixed list of five finite sums. The next step uses a nine-edge spanning tree on a fixed set of ten chords. Each rectangle has a fixed finite list of differences. All three corrections keep the earlier constraints. There is no iteration on the degrees of the new rational functions.

## 7. Consequence for simultaneous cancellation

Assume a full lift $b$ with $eb=z(C)$ and $\Gamma b=0$ is available. The formal logarithms of (3) have vertex form and zero vertex sums, so $\ell R(C)=0$. Choose a lift $\widetilde R$ with $\ell\widetilde R=0$. To do so, clear denominators, orient negative letters by inversion and take a further multiple to make the product of endpoint letters exactly one. Lift each letter arbitrarily and divide the first lift by the product of all the lifts. Its endpoint stays fixed and the product becomes one. Divide by the common multiple. For the empty sum take zero.

Apply §6 to $v_{ij}=\eta_{ij}\widetilde R$. All three conditions hold. Hence a single ordered chain has fifteen distributions in exactly the signed pattern of §5, now over $E(T)$. Every combination orthogonal to $\eta$ vanishes as an actual rational-function symbol sum. This includes both sub-sums of the designated nine/six split and the 16 cubic choices above at the same time. If $R(C)=0$, one can set every distribution to zero. If $R(C)\ne0$, zeroing all fifteen positions individually contradicts the prescribed endpoint.

The proof of §6 is constructive. The bundled stream implements the designated nine/six split from the earlier formula. The new star and rectangle code tests the two additional constructions separately. No claim is made that the stream implements the simultaneous fourteen-combination form.

## 8. The next unresolved statement

For unrestricted input, a concrete target is now to find a decomposition $dC=\delta F$ and a finite relator list giving $dF=DT$ for which $dQ=dT,\ DQ=0$. The triple-circuit step is automatic, so the remaining work is the second equation together with the prescribed boundary. The support average already settles the two-term rows. For longer rows start from $Q_0=A(dT)$ and seek $Q=Q_0+dV$. This parametrizes all choices because every actual closed triangle chain bounds. The exact test is
$$
 DdV=-DQ_0.
$$
Keep every transported triangle in this system. A rank obstruction for a chosen finite list of four-tuples tests only that list and presentation. The stress case shows why changing the face maps and recombining the resulting words matters. There is no uniform argument here ensuring that every input reaches a successful choice, nor an independent proof of all higher degrees and weights.

