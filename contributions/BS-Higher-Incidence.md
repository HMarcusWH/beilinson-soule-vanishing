# Higher incidence in projective Fox matrices

**Beilinson–Soulé research note · 30 December 2026**  
**Question.** Does $DdT=0$ imply the existence of finite triangle chains $Q$ satisfying $dQ=dT$ and $DQ=0$?

**No for a prescribed matrix.** This fails even for a matrix obtained by following the ordered triple circuits of an actual pentad chain. In the 192-pentad test, a single four-term row forces $0=1$. The argument excludes every finite choice of new triangle points. An equivalent example with maximum row width three uses repeated generator slots.

**There is a constructive repair for a class of enlargements.** A finite cyclic stabilizer supplies a precise operation for clearing a row of any width. The uncovered rows have to pass a final test. In the failed example that test succeeds after 36 pivots, 56 two-generator relations and one eight-letter relation. All 422 original columns and all 480 generator slots are retained. The solver receives the pentads alone. The six-point filling is computed only afterwards.

**A quantitative distinction.** Adding fewer than 56 columns cannot work here. A second obstruction shows that 57 is optimal among extensions satisfying the factorization in §6, including the exhibited construction. The minimum over unrestricted word additions is either 56 or 57. These results concern a specific chain and general criteria. They do not prove universal vanishing in weight two.

## 1. Conventions and the exact lifting condition

Let $X=\mathbf P^1(E)$, $C_j=\bigwedge^j\mathbb Q[X]$ and $d$ be alternating deletion, with the first sign positive. Chains have finite support. Write $Z_j=\ker(d:C_j\to C_{j-1})$. For $p_xv=[x]\wedge v$, the identity $dp_x+p_xd=1$ implies $Z_j=dC_{j+1}$. We use $E=\mathbb Q$ for the certificates.

Let $C\in C_5$, let $G=(g_i)$ be a list of projectivities and put
$$
\delta F=\sum_i(g_i-1)F_i=dC,\qquad Y_i=dF_i,\qquad F_i\in C_4 .
$$
A word is chronological. Its prefix products satisfy $P_0=1$ and $P_j=g_{|a_j|}^{\operatorname{sgn} a_j}P_{j-1}$. A relator has final product one. Its Fox column has $+P_{j-1}$ in slot $i$ for $a_j=i$ and $-P_j$ for $a_j=-i$, summed over occurrences. Thus $\delta D=0$ by telescoping. Every entry commutes with $d$.

One can recover $DT=Y$ directly. Replace each triangle by the signed average of its six orderings. Draw the edge from $t$ to $g_i t$ with its mass, reversing negative edges. Conservation follows from $\delta Y=0$. Follow positive edges until a vertex repeats, then remove the minimum mass on the resulting circuit. Each step deletes an edge. A circuit fixes an ordered triple, hence gives a relation. Its initial triple, with the removed weight and orientation, is its coefficient. The same proof works for four-tuples. This is the extraction used in the replay.

Put $W=dT$. Then $DW=0$. For fixed $D$ we have equivalences
$$
 \begin{aligned}
 &\exists Q\quad dQ=W,\quad DQ=0\\
 \iff{}&\exists V\in Z_3^{\,\#\mathrm{columns}}\quad DV=Y\\
 \iff{}&\exists U_i'\in C_4,\ B_i\in C_5\quad F=DU'+dB .
 \end{aligned}
$$
Indeed $V=T-Q$. Given $V$, take $U'=p_x V$ columnwise and $B=p_x(F-DU')$ rowwise. Conversely take $V=dU'$. In particular, changing the coefficients $T$ while leaving $DT=Y$ fixed cannot change solvability. After the test succeeds, $C-\delta B$ is closed, hence
$$
 C=dL+\delta B,\qquad L=p_y(C-\delta B).
$$
All equalities up to this point are on actual tuples, before passing to coinvariants.

## 2. A separator that survives every change of support

Write $\ell:E^\times\to E^\times\otimes_{\mathbb Z}\mathbb Q$ additively. For ordered distinct projective points define
$$
 r(a,b,c,e)=\frac{[eb][ca]}{[ea][cb]},\qquad
 b(a,b,c,e)=\ell(r)\wedge\ell(1-r).
$$
Brackets denote determinants of chosen homogeneous lifts. This expression is projectively invariant. We work in the ordinary exterior square, with **no** Steinberg quotient. For rational points it suffices to use integer coordinates
$$
 b_{pq}=v_p(r)v_q(1-r)-v_q(r)v_p(1-r).
$$

**Lemma.** The function $b$ is alternating and $b(dC_5)=0$.

**Proof.** Fix homogeneous representatives for the points and let $L_{ij}=\ell([ij])=L_{ji}$, since $\ell(-1)=0$. Define an alternating triangle function
$$
 c(i,j,k)=L_{ij}\wedge L_{jk}+L_{jk}\wedge L_{ki}+L_{ki}\wedge L_{ij}.
$$
By the determinant identity on four points,
$$
 \ell(r)=L_{13}+L_{02}-L_{03}-L_{12},\quad
 \ell(1-r)=L_{23}+L_{01}-L_{03}-L_{12}.
$$
Expanding the wedge gives $b(t)=-c(dt)$. This proves both assertions by $d^2=0$. The individual triangle function depends on the representatives. Its restriction to closed triangles does not. The replay also checks the expansion on six formal determinant symbols in all 24 orders. $\square$

Consequently $\beta(dU)=b(U)$ defines a projectively invariant functional on $Z_3$, because two primitives differ by a boundary. This use of **closed** triangles is essential.

Let $A=\epsilon(D)$ be the matrix of signed occurrence counts. Augmentation $\epsilon$ replaces each group element by 1. Every solution would give
$$
 b(F)=A\,b(U').
 \tag{1}
$$
More generally, applying any invariant linear functional on $Z_3$ to $DV=Y$ has this effect. A row vector $\lambda$ with $\lambda A=0$ and $\lambda b(F)\ne0$ therefore excludes a solution.

**Small local model.** Take $F=(\infty,0,1,3)$, $T=(\infty,0,1)$, and for each deletion $i$ take the unique projectivity $g_i$ carrying $T$ to that ordered face. For the one-entry operator $\sum_{i=0}^3(-1)^i g_i$ we have $DT=dF$, $DdT=0$ and $A=0$, whereas $b_{2,3}(F)=-1$. This model explains the obstruction. The next example verifies it inside the actual Fox construction.

## 3. The failed matrix and the threshold at three terms

In this section row and column indices start at **zero**. Letters of words still use signed **one-based** generator numbers. The input is the engineered surface example from the previous loop calculation. Its 960 face occurrences pair in 480 projective shapes. For pair $j$ the replay orders the possible nonidentity orientation-compatible maps by lexicographic target permutation and takes index $j$ modulo the number of choices. It then extracts the ordered triple circuits of §1. The resulting 480 by 422 matrix has 384 two-term rows and 96 four-term rows. The earlier support average leaves 384 triangle terms.

**Single-row certificate.** Row 57 has all four terms in column 57 with coefficients $+1,-1,-1,+1$. Thus its entire augmentation row vanishes. But
$$
 F_{57}=(7,29,211,4244),\quad r=\frac{429930}{385567},\quad
 1-r=\frac{-44363}{385567},\qquad b_{2,11}(F_{57})=1 .
$$
The two valuation vectors in the order $2,11$ are $(1,0)$ and $(0,1)$. Equation (1) would require $1=0$. Enlarging the triangle support cannot affect this contradiction. It even persists on embedding the same rational data in a characteristic-zero field, since the inclusion of multiplicative groups stays injective after rationalization and so does its exterior square.

A second check uses a different functional and the only three nonzero columns on these rows.

| Row | 48 | 57 | 69 | $b_{2,3}(F_i)$ |
|---|---:|---:|---:|---:|
| 1 | −2 | −2 | 0 | 0 |
| 6 | 2 | 0 | 2 | 8 |
| 11 | 0 | 0 | −4 | −2 |
| 39 | 0 | 2 | 2 | 0 |
| Sum | 0 | 0 | 0 | 6 |

**Trivalent variant.** Duplicate each four-occurrence generator $i$ as a labelled slot $i'$ with the same projectivity. Reassign two occurrences to $i'$ and append the identity word $(i,-i')$, whose column is $(1,-1)$ on those slots. Put $F_{i'}=0$ and give the added word the sum of the two reassigned contributions to $DT$. This restores $DT=dF$ on both slots. Adding their equations recovers the old row and cancels the bridge. The replay checks a 576 by 518 system with 384 rows of width two and 192 of width three. The two rows above old slot 57 still force $1=0$. This variant allows duplicate generator slots and a chosen word decomposition. The unsplit example already comes directly from circuit extraction.

For comparison, two terms always work. For a finite edge cycle $w$, let $A_0(w)$ be the average of $p_xw$ over vertices of its nonzero edges, and $A_0(0)=0$. Then $dA_0(w)=w$. The average commutes with projectivities and rational rescaling. Opposite transported terms in $DW$ therefore cancel after applying the average. Width three is the first possible failure in the labelled setting.


## 4. A constructive theorem for higher incidence

A column addition means we keep $D$ as a block, pad $T$ by zeros, and ask both equations for the enlarged matrix. Extra generator slots, when used, have $F_i=0$. No values of an earlier filling are input.

### 4.1 Changing the row operators

For a relator $r$ write $\partial r$ for its Fox column. Chronological concatenation gives $\partial(uv)=\partial u+(\partial v)P_u$. Thus for relators $r,s$,
$$
 \partial(rs)=\partial r+\partial s,\qquad
 \partial(wrw^{-1})=(\partial r)P_w .
$$
**Normal consequences cannot improve solvability.** If the new words belong to the normal closure of the old words, their columns on closed triangles are already in the old image, since transport preserves closedness. This holds for arbitrary finite products, inverses and conjugations. Repackaging an old relation cannot escape §3.

### 4.2 Finite stabilizers and a strict decrease

Start with closed triangle coefficients $V$ already assigned to some columns, possibly none. Put $E=Y-DV$. The maintained conditions are $dE=0$ and $\delta E=0$. Suppose a row $i$ to be removed has a retained row $u$ such that
$$
 K=g_u^{-1}g_i,\qquad K E_i=E_i,\qquad K^m=1 .
$$
For $E_i\ne0$, finite order actually follows from invariance. Some power fixes a supporting unordered triple, then a further power fixes three distinct points individually. For $E_i=0$ no correction is needed.

**Row operation.** Use the word $(i,-u)^m$ in one-based notation with closed coefficient $E_i/m$. The column is
$$
 (e_i-e_u)(1+K+\cdots+K^{m-1}).
$$
Indeed, the two letters in repetition $k$ give $K^k$ and $-K^{k+1}$. On the specified coefficient the output is exactly $(e_i-e_u)E_i$. The new residual vanishes at $i$, and $E_u$ becomes $E_u+E_i$. All other slots are unchanged. If $g_i$ itself fixes $E_i$, use $(i)^m$ alone. The word can already be present, be a normal consequence, or be appended. Only the last possibility may change the problem.

This operation works simultaneously with one retained row per block if the conditions hold at the start for the removed rows. It works successively on a rooted forest if they are rechecked on the **accumulated** residual at each deletion. Each operation removes one active slot permanently. No row already removed can receive a new term. The condition $g_iF_i=g_uF_i$ on **oriented** faces suffices before any pivots.

### 4.3 Reusing old columns

Let $N_i=1+K_i+\cdots+K_i^{m_i-1}$. For a set of candidate columns require $K_iD_{ij}=D_{ij}$ at each nonroot row as a group-ring identity. Subtracting these columns preserves $K_iE_i=E_i$. If exactly one remaining candidate hits a row and
$$
 D_{ij}=aN_i h,\quad a\ne0,\qquad
 V_j=\frac{h^{-1}E_i}{a m_i},
$$
then that row clears, $dV_j=0$, and we can delete the candidate. Unused candidates may be set to zero. This condition includes a single invertible translate for $m_i=1$. A nonzero signed count by itself does not justify division by a group-ring element.

### 4.4 Closing the remaining rows

After deletion, extract circuits on the remaining closed triangle vector $E$ by §1. Write $E=D_0 S$. If every row has at most two terms, the support average gives $V_0=S-A_0(dS)$ with $dV_0=0$ and $D_0 V_0=E$. The same conclusion holds if $dS=0$ or if the full test $D_0 A_0(dS)=0$ succeeds. Use $V_0$ on these columns. Concatenating the closed coefficients and setting $Q=T^+-V^+$ proves both equations.

**Termination and scope.** The number of unused candidate columns decreases, then the active row count decreases, then the finite circuit extraction decreases its edge count. The last condition is an actual check. A nonzero unhandled residual is a failed attempt. This gives a sufficient theorem at arbitrary initial row width and no initial filling. For an unchanged matrix all words used must already be available in its column image.

**Alternative comparison.** Suppose another presentation $\delta'F'=dC$ can be solved on closed triangles, say $D'V'=dF'$. On the combined generator list, $(F,-F')$ is a four-tuple circulation. Extract $D''U=(F,-F')$ directly by §1. Then $D''dU+(0,D'V')=(dF,0)$. This transfers a successful low-incidence decomposition to any gluing, using only relations and boundaries. It still requires a successful decomposition somewhere.

## 5. What the solver constructed

The solver scans the paired faces for projectivities recurring at least twice, with inverses identified. For the 96 moving pairs, it finds four maps matching 24 pairs each. In the baseline all four already occur, in the needed direction, at rows 16, 132, 260 and 379. The 384 other pairs are fixed as oriented faces by involutions.

| Stage | Exact result |
|---|---|
| Isolated involution rows | All 384 solved on their existing square relations |
| Moving pairs | 96 rows on 38 old words |
| Invariance tests | Columns 50 and 161 excluded from the pivot list |
| Old pivots | 36 rows cleared and never revisited |
| Extra relations on two slots | 6 of length two and 50 of length four |
| Four remaining rows | 80 triangle terms each |
| Extracted final relation | One length-eight word with a closed 40-term coefficient |
| Direct verification | 479 edge equations and 480 transport equations |
| Added generator slots | 0 |

The final word in signed one-based indexing is
$$
 (-380,-261,133,17,-133,-17,380,261).
$$
Omitting it from the supplied coefficient vector leaves 320 nonzero triangle terms. Section 6 rules out **every** coefficient choice on that 56-word extension. A separate verifier walks each word directly on points and recomputes exterior signs. Only after both equations pass does it form $C=dL+\delta B$. The two-cone assembly here has 16,808 six-tuple terms and 20,867 transported pentad terms. The optimization concerns relation count, not the size of the downstream filling.

**Variation of the gluing.** The same solver with three cyclic offsets in the face-map list gives the following checks on the same input. Minimality is only studied for offset zero.

| Offset | Old columns | Failed average terms | Old pivots | New columns | Edge equations checked |
|---:|---:|---:|---:|---:|---:|
| 0 | 422 | 384 | 36 | 57 | 479 |
| 1 | 421 | 392 | 30 | 63 | 484 |
| 2 | 433 | 384 | 44 | 49 | 482 |
| 3 | 414 | 384 | 21 | 72 | 486 |

**All choices for this input.** There is also a uniform argument independent of the pivot search. Keep the 480 labelled pairs and the direction prescribed by their first occurrence. Every fixed pair has three nonidentity choices, all involutions. Every moving pair has four choices, and exactly one is a designated recurring map $h$. For each of the four choices $g$, the replay checks $(h^{-1}g)^2=1$ and $h^{-1}gF_i=F_i$ and checks the bridge on $dF_i$. Use up to four auxiliary slots for the designated maps. Apply §4.2 to the 384 fixed rows and the 96 moving rows. All dependence on the original choices disappears. The four remaining rows are precisely the four sums of $dF_i$ by designated map. Their direct circuit extraction yields one eight-letter word with a closed four-term coefficient.

Hence **all $3^{384}4^{96}$ labelled nonidentity choices** for these particular paired faces admit a repair with at most four additional generators and 481 additional words. This product counts independent choices before quotienting by equivalences. The proof checks the local alternatives and one common residual, without looping over the product. It works for any initial extraction with $DT=dF$, by setting its old closed coefficients to zero if necessary.


## 6. Lower bounds and the missing projected equation

For any selection of rows, form the rational matrix $B$ of $b_{pq}(F_i)$, with one column per prime pair. If $k$ new words suffice, (1) requires
$$
 k\ \ge\ \operatorname{rank}[A\mid B]-\operatorname{rank}A .
 \tag{2}
$$
This remains true on the original rows when adding generator slots. It holds for arbitrary added word columns preserving the old block and the target. For the 96 four-term rows and primes at most 503, exact elimination gives ranks $36$ and $92$ respectively for $A$ and $[A\mid B]$. Thus $k\ge56$ without a condition on the new words.

### 6.1 Recover one equation before taking signed counts

Let $\pi$ sum the 24 moving rows whose target agrees on the oriented face with the action of the projectivity in slot 16. The replay lists those rows. On this sum the final word of §5 has entry $P-N$ with normalized matrices
$$
 P=\begin{pmatrix}1&17229/2065\\ -1044/2065&5197/2065\end{pmatrix},\qquad
 N=\begin{pmatrix}1&31971/48838\\14547/48838&10111/48838\end{pmatrix}.
$$
Directly on the input,
$$
 \pi Y=(P-N)dF_*,\qquad
 F_*=\left(\frac{-38806}{52991},\frac{-261248}{373025},
 \frac{-503912}{722153},\frac{-2101450}{3020579}\right).
$$
This equality can be checked on eight triangles. The replay finds $F_*$ by testing four-element subsets of the support and taking the inverse image by $P$. It has cross-ratio $2093/1224$.

The transformation $H=P^{-1}N$ is nonscalar and satisfies $\operatorname{tr}(H)^2=4\det H$. In characteristic zero it has infinite projective order, by factoring out the repeated eigenvalue and taking powers of a nonidentity unipotent. If $(P-N)v=0$ on finite triangle chains, $Hv=v$. An unordered triple with finite orbit would be fixed pointwise by a positive power, impossible. Hence **$P-N$ is injective on finite triangle chains**.

Consider the following explicit class of columns $D_j$ on the original rows, allowing new words and even new generators as long as
$$
 \pi D_j=(P-N)M_j
 \quad\text{for a finite group-ring element }M_j .
 \tag{3}
$$
Every original column satisfies (3). All 56 added bridges project to zero. The final word has $M=1$. The property persists under finite sums and right translations, hence under normal consequences of these relations. It is a checkable condition. We have no proof it holds for every possible relator.

If $D^+V^+=Y$ with closed coefficients, cancel $P-N$ **before** augmentation. This gives
$$
 \sum_j M_j V_j=dF_*,
 \qquad
 \sum_j \epsilon(M_j)\beta(V_j)=b(F_*).
 \tag{4}
$$
For the old words the new scalar row has entries $-1,-1,-2$ in columns $48,57,69$ and zero elsewhere. Append it to $A$ and append $b(F_*)$ to $B$. The same rank argument now gives $93-36=57$.

| Columns present | Rank on 96 rows | Rank including (4) | Rank needed including (4) |
|---|---:|---:|---:|
| Original 422 | 36 | 36 | 93 |
| Original plus 56 bridges | 92 | 92 | 93 |
| Original plus 56 bridges and the final word | 92 | 93 | 93 |

These ranks use exact rational elimination. The file minor.csv supplies 93 selected valuation columns on 97 rows. A second implementation, using dense elimination modulo 1009, certifies the two lower bounds for the target ranks. The rational upper bounds on the old column ranks are checked separately.

### 6.2 Why this is stronger than the first test

After the 56 bridges, **every invariant linear functional on closed triangles** passes the scalar span test. Indeed the four disjoint block sums annihilate the augmented columns on the 96 rows. Rank 92 implies they span the entire left kernel there. The grouped targets are the action of the last word on $dF_*$, as the replay verifies directly. Each of its four rows has one positive and one negative occurrence. Any invariant functional therefore kills all four block sums. The other 384 rows have their own nonzero scalar pivots on disjoint columns.

Yet equation (4) fails by the rank table. Thus even exhausting those invariant tests does not establish a simultaneous lift. The order of operations matters. Projection and cancellation retain information that is lost on applying augmentation first.

## 7. Exact scope of unrestricted extensions

Keep the generator list fixed and let $H$ be its subgroup. Allow any finite number of true relation words. Then a successful extension exists **if and only if** $[C]$ bounds in the $H$-coinvariant complex.

One direction follows from §1. Conversely, if $C=dL+\delta B$, then $F-dB$ is a four-tuple circulation. Here one may express every $(h-1)$ by generator steps, using $(ab-1)=(a-1)b+(b-1)$ and the inverse rule. Extract $D'U=F-dB$ by the four-tuple version of §1. Appending those columns gives closed coefficients $dU$ and $D'dU=dF$. This reverse implication explains why starting with such a filling would be circular as a proof of universal solvability. The positive construction in §§4–5 never uses it. If arbitrary projectivities can be added as well, the same equivalence holds for the full projective group.

A useful target for further work is a theorem producing a strictly smaller set of rows with the stabilizer property of §4, or another independent certificate for the surviving rows. Any proposed unrestricted theorem must account for (4) and must permit genuinely new relations. None of these calculations establishes higher simplicial vanishing, other Adams weights, or the comparison to Quillen K-theory.

## 8. Repository checks and reproduction

The three source trees supplied methods for separation, finite elimination and relation spans. The arguments above are derived in the projective chain setting. The cited Lean results have their own hypotheses.

| Source | What transfers | What requires a separate proof here |
|---|---|---|
| Zeta23 [RangeSeparation](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/OPICA/RangeSeparation.lean#L12-L21) and [ValuationQuotientPivots](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Common/ValuationQuotientPivots.lean#L3-L29) | Detect nonmembership and count pivots modulo the old image | Construct $b$ on closed triangles and the extra projected row |
| math [CoreStripping](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/CoreStripping.lean#L25-L58), [CellModule](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/CellModule.lean#L37-L50) and [RelationSplit](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/RelationSplit.lean#L13-L30) | Remove a uniquely solvable incidence, track its Fox position and retain the other rows | Invert a finite cyclic sum on its fixed subspace. The additive retract has an explicit hypothesis on identities among relations |
| gln [RelationSpan](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/SenOperatorWeights/RelationModule/RelationSpan.lean#L9-L46), [FoxCokernel](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/SenOperatorWeights/RelationModule/FoxCokernel.lean#L7-L16) and [InfiniteCyclicResolution](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/PatchedComplexes/ArithmeticHomologyFiniteness/GroupHomology/InfiniteCyclicResolution.lean#L23-L49) | Handle conjugates through the coefficient action and use finite support against a shift | Prove (3) and injectivity on actual triangles. The generator-specific crossed maps in FoxCokernel cannot be presumed |

The archive includes 18 checked ranges in 12 Lean files, Git revisions and blob hashes, the exact correction, two rank calculations and a verifier. Run **python3 run.py --variants** after extraction. The solver runs in a fresh directory with six Python modules and pentads.csv. The previous filling, previous move list, example generator and saved correction are absent. It reproduces the supplied correction before the independent action check. These are paper arguments with exact Python certificates. No new Lean formalization or donor rebuild is claimed.

