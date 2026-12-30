# Finite cancellation for the two-permutation boundary

**Beilinson–Soulé research handoff · 30 December 2026**

## Result and limits

For the 1,440 ordered pairs in the supplied test, there is a finite rational chain $W_{\rm split}$ of allowed configurations over $\mathbb Q(T)$ with

$$
 eW_{\rm split}=z,\qquad NW_{\rm split}=0,\qquad UW_{\rm split}=0.
$$

Here $N$ uses the nine edges crossing $123\mid456$, $U$ uses the six edges within those triples, and $e$ evaluates at $T=1$. The last two equalities hold in the space of **rational-function symbols**. The affine lift of the same input has 5,400 nonzero full rows. This resolves the failed affine test in the previous handoff by allowing new configurations with cancelling endpoints.

The construction below also gives a full lift for the two-permutation expression on generic projective boundaries, with the separate split whenever the prescribed endpoint has $Nz=0$. Such boundaries were already zero at the class level in *Paired-configurations*. The useful extra information here is an explicit ordered lift, its stopping argument, and a way to isolate the failure of the construction on a general cycle. No nonzero projective homology class is shown to vanish by this example. The general six-label problem, higher degrees, other weights and the formal comparison with Quillen K-theory remain open in this work.

The key weight is $\beta(\pi)=4\,\#\operatorname{Fix}(\pi)-3$. It is forced up to scale even when all 120 permutation weights vary independently under the two cancellation conditions in §3. Attempting to kill the fixed faces by the same coefficient trick forces the zero vector. This is a useful stopping rule for the search.

## 1. What transfers from the three Lean repositories

| Source | Hypothesis that makes the proof stop | Use here |
|---|---|---|
| Zeta23, [invariant split](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean#L56-L79) and [recursion](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M43EigenCopies.lean#L62-L83) | Splitting off a nonzero invariant summand strictly drops the finite dimension of the complement. Both files are labelled candidates. The recursion file explicitly says “Uncompiled continuation candidates.” | Fix the space of 120 weights first. Compute its exact remaining dimension before spending effort on further coefficients. A count of currently visible label rows has no such monotonicity. |
| math, [row elimination](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/TotalComplex/RowElimination.lean#L37-L61) and [monomial descent](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/Resolution/Blowups/MonomialTermination.lean#L41-L75) | Exactness supplies the row correction and the earlier coordinates are protected. The monomial argument has an explicit integer drop on every chart. | First clear the full map, then stay in its kernel. The last correction also stays in the kernel of the ordered endpoint. There is no assumed drop in the degrees of rational functions. |
| gln, [cone](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/Complexes/KroneckerClass/Affine/ConeHomotopy.lean#L30-L63), [prisms](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFields/Complexes/KroneckerClass/KatzMeasure/IteratedPrisms.lean#L54-L85) and [telescoping homotopy](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/FiniteLevelDuality/KoszulComplex/Exactness/TelescopingHomotopy.lean#L27-L57) | The cone decreases length. The staircase assumes local exactness. In the telescoping identity, mixed terms cancel under explicit commutation hypotheses and the terminal projection is retained. | Use signed differences at a fixed frame. Check each mixed term and explicitly compute the last product of the auxiliary factors. A nontrivial final factor would be a surviving residual. |

The replay lists 13 ranges in 11 source files in Sources.md and sources.csv, with pinned Git blobs and line digests. These are structural transfers. None of the cited Lean statements asserts the lifting theorem here. No Lean build or formal proof of this note is claimed.

## 2. Objects, input and paths

Use an infinite field $E$ and rational coefficients. Put $\bar T=1-T$, $\epsilon f=f/\bar f$, and use functions regular and invertible at 0 and 1 for units. Let $L$ be the norm-one group. A label $w\in L$ is allowed if $e(w)\ne1$. Write $[w^{-1}]=-[w]$. Use the free space $B$ of **ordered** projective sextuples with

$$
 \prod_i x_i=K^3,\quad\sum_i x_i=K\sum_i x_i^{-1},\quad
 x_i,K\in L,\qquad p_{ij}=x_ix_j/K\text{ allowed}.
$$

Common scaling by $h$ scales $K$ by $h^2$. No permutation relation is imposed on $B$. Write $\Gamma=N+U=\sum_{i<j}[p_{ij}]$ on a generator.

I use the coordinate identity of *Six-tuples*, Proposition 2.1, and the alternating conventions and three permutations of *Paired-configurations*, §§1–4. Normalize five moving projective points to $(\infty,0,1,u,v)$. Write

$$
 a=\epsilon u,\quad c=\epsilon(1-v),\quad b=\epsilon(1-u),\quad
 d=\epsilon v,\quad g=\epsilon(u-v).
$$

The actual entries are

$$
 x=(a,c,acb/g,acd/g,bd/g,bd),\qquad K=acbd/g.
$$

For a path pentad $P$, set $r_i=\operatorname{cr}(\partial_i P)$, using the fourth coordinate after normalizing the first three to $\infty,0,1$. Require distinct points at both ends and different cross ratios at the two ends of each deletion. With indices starting at zero,

$$
 \Gamma(P)=\sum_{i=0}^4(-1)^i\Lambda(r_i),\qquad
 \Lambda(r)=\lambda(\epsilon r,\epsilon(1-r)),\qquad
 \lambda(s,t)=[t]-[s]-[t/s].
$$

Indeed the five ratios are $u(1-v)/(v(1-u)), (1-v)/(1-u), v/u,v,u$. The formula follows by inversion in the first two. Thus simultaneous reordering changes $\Gamma$ by the sign, and reversing time negates it. Both operations still change the **ordered** chain.

For the replay take

$$
 X=(0,1,1/2,1/18,1/60,1/138),\qquad Y=(7,29,53,211,997).
$$

The original six points are $(\infty,0,1,17,59,137)$ moved by $x\mapsto1/(1+x)$. Set $P_j=\partial_j X$, $n_j=(-1)^j$, $I=\{0,1,2,3,4\}$. Write $Ph$ for the tuple with entries $P_{h(i)}$. An ordered pair $(P,Q)$ specifies the normalized ends at 0 and 1, hence one endpoint in $B_E$. With $\pi_2=01243,\ \pi_4=02341,\ \pi_{23}=12043$ in one-line notation, the archived sum is

$$
 z=\sum_{j=0}^5\sum_{h\in S_5} n_j\operatorname{sgn}(h)
 \big((P_jh,P_jh\pi_4)-2(P_jh,P_jh\pi_{23})\big).
$$

These are the unaveraged signs of the CSV. All 1,440 ordered pairs of normalized ends and their coefficients are checked. The extra transposition family $z_2$ uses the same sum with $3(P_jh,P_jh\pi_2)$ instead.

Use affine paths $(1-T)p+Tq$ between finite points. The constant point $\infty$ is allowed. From finite $p$ to $\infty$ use the homogeneous pair $((1-T)p+T,1-T)$. The essential rule is to use the **same path for equal pairs of actual points**. For the six-point generalization choose a common chart with finite original and auxiliary points. Require every original four-set to have six distinct anharmonic values and different four-sets to have disjoint orbits. Choose five distinct auxiliaries away from those points so that every four-set involving an auxiliary has cross ratio outside the original orbits. These exclusions are finite at each choice over an infinite field. The replay verifies 90 original ratios and all 315 other four-sets.

## 3. A forced coefficient system

Temporarily add $z_2$. Put the first pentad of each term back in the order $P_j$. Conjugating $\pi_k$ by $h$ gives the canonical target permutation $\pi=h\pi_k h^{-1}$. On passing through $\Gamma$ the sign of this reordering cancels the input sign. The multiplicities per permutation on the odd classes $2,4,3\,2$ are respectively $36,4,-12$ by centralizer sizes. Complete them to $4\beta$ on all of $S_5$.

| Cycle type | $1^5$ | $2\,1^3$ | $2^2\,1$ | $3\,1^2$ | $3\,2$ | $4\,1$ | $5$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\beta$ | 17 | 9 | 1 | 5 | −3 | 1 | −3 |

Two identities explain the choice.

1. For $A\subset I$, $|A|\le2$, and each injection $f:A\to I$,

$$
 \sum_{\pi|_A=f}\operatorname{sgn}(\pi)\beta(\pi)=0.
$$

Expand $\beta$ as $-3+4\sum_k 1_{\pi(k)=k}$. Even after one extra prescribed value, two free slots remain. Swapping them pairs opposite signs.

2. Fix a deletion $i$. Group the surviving four target indices up to the Klein four group $V_4$ of double transpositions and the identity, acting on the four slots. For each such group of four permutations, the **unsigned** sum of $\beta$ is 0 when $\pi(i)\ne i$ and 20 when $\pi(i)=i$. In the first case exactly three surviving indices can be fixed, each once over the four permutations. In the second, four can be fixed once each, and $i$ is fixed four times. Thus the sums are $4\cdot3-12$ and $4\cdot8-12$.

**Uniqueness without class symmetry.** Use 120 independent unknowns. The first condition gives 226 rows. The moved part of the second gives 120 rows. The combined integer matrix has rank at least 119 by elimination modulo 1009 and at most 119 by the displayed nonzero integer vector. Adding the 30 fixed-face rows raises the rank to 120 modulo 1009, hence also over the rationals. The seven-class matrix has rational rank six. The code constructs both matrices from the permutations.

There is also a short dual certificate. For arbitrary weights $w$, set $s=\sum w$, $f=\sum w\,\#\operatorname{Fix}$ and form $s_-,f_-$ by inserting the sign. The low conditions imply $s_-=f_-=0$. Killing all fixed and moved groups separately would imply $s=f=0$. But

$$
 15(s-s_-)-5(f-f_-)=20\sum_{4\,1} w+30\sum_{3\,2}w.
$$

The transposition contribution drops out. With the odd totals in the table the right side is $20(30)+30(-60)=-1200$. The contradiction survives any redistribution within these odd classes and any choice of transposition weights. This rules out this particular coefficient-only strategy. It leaves other path constructions and cancellations between different faces available.

## 4. A finite lift with exact endpoint accounting

### 4.1 The high-order differences

For fixed $j,\pi$, write $x=P_j$, $t=x\pi$. For each subset $J\subset I$ of size at least three, choose **one** projectivity on $t$ aligning its first three slots in $J$ to those of $x$. If a four-subset of $J$ has equal source and target cross ratios, use its first three slots instead. The fourth then aligns as well. If there are two matching faces the projectivities agree on a triple and all five points align. Write $b$ for this target and hold it fixed throughout the signed difference.

For each bijection $\sigma:I\to\{0,\dots,4\}$ and $A\subseteq J$, take paths from
$u_i=x_i$ for $i\in A$ and $u_i=Y_{\sigma(i)}$ otherwise, to $b_i$. Give this corner the weight

$$
 \frac{4n_j\beta(\pi)}{120}(-1)^{|J|-|A|}.
$$

Let $H$ be their sum after omitting the exceptional corners below. The active indices are those in $J$. There are only $10+5+1=16$ choices of $J$ per source and permutation.

**Why omissions are legitimate.** A face with equal cross ratios at both ends must consist of four original points. In the generic case the corresponding permutation fixes the omitted slot and acts on the others by $V_4$. This happens only for the identity or a double transposition. Our frame choice makes the four paths constant. Give a constant four-face value zero only in the intermediate face calculation. If all five are constant the contribution is zero. Otherwise put the four constants first, normalize them to $\infty,0,1,c$ and call the fifth path $v$. With $r=\epsilon v$, $s=\epsilon(1-v)$, $t'=\epsilon(c-v)$, the remaining faces contribute

$$
 -\lambda(r,s)+\lambda(r,t')-\lambda(r/s,t'/s)+\lambda(1/s,t'/s)=0.
$$

This is direct cancellation by inversion. Consequently the entire exceptional corner has zero formal face sum. It is omitted from $B$, including from the endpoint calculation. This is the matching-face identity in *Paired-configurations* used before passing to the quotient. We never insert a forbidden label into an actual configuration.

### 4.2 The face computation

Temporarily include the exceptional corners in the face computation using the zero convention just proved.

* If the deleted slot $i$ is active, pair $A$ with $A\mathbin{\triangle}\{i\}$. The other four ordered paths agree term for term. Their coefficients are opposite.
* If $i\notin J$ and $\pi(i)\ne i$, use the moved groups from §3. The four target slots have the same cross ratio within each group. They are placed in the same frame by the surviving triple. When $|J|=4$ and there is a matching face, this is precisely that four-set. Thus the four actual target points agree within the group. The coefficient is zero.
* If $i\notin J$ and $\pi(i)=i$, each of the six surviving $V_4$ classes has coefficient 20. With the common coefficient $4n_j(-1)^i$ removed, the answer depends only on the **actual ordered four-face**, its surviving active subset, and the shared auxiliary set. A uniform bijection restricts to a uniform injection on any subset. Thus the two orders of deleting two points of $X$ give exactly the same decorated face with opposite signs.

This proves $\Gamma H=0$ on the six-point boundary. The last step works whenever the actual ordered faces already cancel before quotienting by projectivities. Section 7 explains precisely what changes otherwise.

### 4.3 Recovering the intended endpoint

For fixed $\pi,j,A,\sigma$ the normalized target at the endpoint is independent of $J$. The sum of the signs over the supersets is

$$
 c_a=\sum_{k=\max(3,a)}^5(-1)^{k-a}\binom{5-a}{k-a},
 \qquad(c_0,\dots,c_5)=(-6,3,-1,0,0,1).
$$

Omissions depend only on $A$ and $\pi$ for a fixed source, since they are tested on the two ends. They occur only when $a\ge4$. Hence the top term contains precisely the admissible permutations. The intermediate sizes three and four have no surviving coefficient.

Let $L_{\rm low}$ be the terms of size at most two with coefficients $4n_j\beta(\pi)c_a/120$, summed over $\sigma$, using the **unnormalized** target $x\pi$ and affine paths. These have the required lower endpoints. To compute $\Gamma$, reorder the paths by $\pi^{-1}$. The target now has order $x$. The locations and values of the original source marks are determined by $\pi|_A$. The remaining auxiliary assignments run uniformly over all injections, so the reordered path sums agree within each such fiber. The sign of $\pi$ gives the first identity in §3. Thus $\Gamma L_{\rm low}=0$.

The admissible even terms $E_{\rm even}$ use types $3\,1^2$ and $5$, with raw paths $x\to x\pi$ and weights $4n_j\beta(\pi)$. Inverse permutations have equal weights. Reordering the reverse path by $\pi^{-1}$ contributes sign $+1$ and time reversal contributes $-1$. Hence $\Gamma E_{\rm even}=0$.

Finally for $k=2,4,23$ take $d_k=3,1,-2$ respectively, $y=x(h\pi_k h^{-1})$. Include in $D_{\rm ord}$ the difference

$$
 n_jd_k\big(\operatorname{sgn}(h)\,(xh\to yh)-(x\to y)\big)
$$

using the same paths in the two orders. Each difference has zero full sum. By the multiplicities in §3,

$$
 W_+=H-L_{\rm low}-E_{\rm even}+D_{\rm ord},\qquad
 \Gamma W_+=0,\qquad eW_+=z+z_2.
$$

This corrects the order explicitly, which is essential in the free space $B$.

## 5. Removing the transposition family without leaving a residual

Take $T_2$ to be the lift of $z_2$ in normalized coordinates using $u(T)=u_0+(v_0-u_0)T$ and $v=\bar u$. On the archive $\Gamma T_2$ still has **540 nonzero rows**, even though its endpoint is zero in the symbol space.

Write $p=\epsilon(1-u)$, $q=1/\epsilon u$. Conversely for $p,q\in L$ with residues of $p,q,pq$ outside $\{1,-1\}$, put

$$
 u=(1-p)/(1-pq),\qquad v=qu=\bar u.
$$

The slope pairs of §2 are $(1/q,1/p),(p,q),(1,-1)$. The cross ratios of slopes between successive pairs and the three ratios of pair products give allowed entries under the stated exclusions. Expanding the fifteen labels gives

$$
 \Gamma C(p,q)=2\big(\mathcal B(p)+\mathcal B(q)-\mathcal B(pq)\big),
 \qquad\mathcal B(w)=[w]+[-w]-\tfrac12[w^2].
$$

For example the first four slope ratios give $-2[pq]-[p^2]-[q^2]$. The last three product ratios give $-2[-pq]+[(pq)^2]$. This proves the formula directly. The genericity in §2 excludes the unwanted residues of the three arguments for the original transpositions.

Temporarily replace $\mathcal B(w)$ by a formal odd letter $\langle w\rangle$, and let $\tau(p,q)=\langle p\rangle+\langle q\rangle-\langle pq\rangle$. After dividing by the common coefficient 3, the letters of $T_2$ cancel at the endpoint. Indeed their values

$$
 \frac{1-v_0}{1-u_0},\quad \frac{u_0}{v_0},\quad
 \frac{u_0(1-v_0)}{v_0(1-u_0)}
$$

are functions of single ordered deletions. The signed average of an alternating projective cycle has zero sum on deleting any prescribed slot, by grouping the permutations by the omitted index. This is the balanced-deletion lemma of *Paired-configurations*. The replay checks these matches directly as well.

After clearing denominators if necessary, orient each inverse pair consistently by its residue and list the resulting differences $\langle w_i'\rangle-\langle w_i\rangle$ with equal endpoints. Their product of ratios is **exactly one**. Each original triangle has product one, replacing a letter by a negative inverse preserves the product, and all letters used here have residues outside $\{1,-1\}$.

Pick $B_1=\epsilon(1-T+cT)$ with $c$ avoiding $0,\pm1$ and all $\pm e(w_i)$. At step $i$ use $q_i=B_i/w_i$, add the difference

$$
 C(w_i',q_i)-C(w_i,q_i),\qquad B_{i+1}=B_iw_i'/w_i .
$$

The two configurations have equal ordered endpoint. Their formal triangle difference is the desired pair **minus** $\langle B_{i+1}\rangle-\langle B_i\rangle$. The baseline residue is constant, and $B_{m+1}=B_1$ as functions. Thus the $m$ steps have no terminal error. Applying $2\mathcal B$ linearly and restoring the common factor gives a chain $D_2$ with $eD_2=0$, $\Gamma D_2=\Gamma T_2$. In the replay $m=360$, and the equality is also checked by the direct fifteen-label expansion.

It follows that

$$
 \boxed{W=W_+-T_2+D_2,\qquad eW=z,\quad\Gamma W=0.}
$$

The procedure is indexed by the initial list of pairs. No output letter is put back onto that list.

## 6. Preserving the nine-label cancellation and closing the six

Write $\mathcal J$ for the average over the ten unordered cuts into triples, taking the part containing vertex 1 first and sorting both parts. Every edge crosses six cuts. Hence $N\mathcal J=3\Gamma/5$ and $\Gamma\mathcal J=\Gamma$.

Take the original affine lift $b_0$ of $z$ in normalized coordinates. The archive has $Nz=0$ for the specified cut. Put

$$
 D=5N(1-\mathcal J)b_0=5Nb_0-3\Gamma b_0.
$$

This has zero endpoint and multiplicative product one. The latter follows since $\prod_{i<j}p_{ij}=1$ and the product over crossing edges is also 1. Orient inverse pairs and collect equal-residue differences as in §5. In general clearing denominators and ignoring self-inverse letters can leave a root of unity in the product. Its endpoint is 1, so it equals 1, since a torsion element of $E(T)^\times$ is constant. The same argument applies after dividing out a common integer factor.

For each pair write $a=w$, $h=w'/w$ and take $b$ equal to the current baseline. Its residue is fixed, chosen away from 0, 1 and all $e(a)^{-1}$. Update $b\mapsto hb$. To realize the pair difference use the relative four-cut identity from the previous handoff. For clarity the whole formula is

$$
 s=\epsilon(1-T+cT),\qquad
 K=s\frac{1+h-a^{-1}-b^{-1}+(1-hab)s}
 {(1+h^{-1}-a-b)s+1-(hab)^{-1}},\qquad
 x=(h,1,aK,bK,s,K/(habs)).
$$

The product is $K^3$. The trace identity is the defining equation of $K$ after multiplication by its denominator. Conjugation gives $\bar K=1/K$. Writing $K=s(A+Bs)/(Cs+D')$, one has

$$
 BD'-AC=-\frac{(a-1)(b-1)(ah-1)(bh-1)}{abh}.
$$

This is a unit. At the endpoint $K/s$ is nonconstant in $c$ and $B$ has nonzero residue. The three types of varying factors are proportional to $s$, $K$, $K/s$ or their inverses. The constant labels $ha,hb,a,b,1/(hab)$ are already allowed. Thus avoiding zeros, poles and forbidden labels excludes only finitely many $c\in E^\times$. The replay tests all fifteen residues for each choice.

For an ordering $d$ let $X_d$ denote the ordered sextuple above permuted by that word. Define

$$
 R(h;a,b)=-\tfrac12\big(X_{135246}-X_{235146}-X_{145236}+X_{245136}\big).
$$

All four have the same full sum. When $e(h)=1$ they agree in pairs at the endpoint. The signed difference of crossing indicators before the factor $-1/2$ is supported on $13,23,14,24$ with coefficients $-2,2,2,-2$. Consequently

$$
 eR=0,\qquad \Gamma R=0,\qquad NR=[ha]-[a]-[hb]+[b].
$$

The reference terms telescope because the last baseline equals the first. Restore multiplicities and divide by five to obtain $R_0$ with $NR_0=D/5$. Therefore

$$
 \boxed{W_{\rm split}=\mathcal J W+(1-\mathcal J)b_0-R_0.}
$$

Its endpoint is $\mathcal J z+(1-\mathcal J)z=z$. Its full sum and its nine crossing symbols vanish separately. Subtraction gives $UW_{\rm split}=0$. The replay uses 12,240 relative blocks, fixed baseline residue 3 and 495 distinct auxiliary tests. The baseline reaches 566 distinct factors. Its complexity can grow while the number of unprocessed original pairs strictly decreases.

**If the starting point is an existing nine-zero lift $b_9$**, take $W_{\rm split}-b_9$ as the correction. It lies in $\ker e\cap\ker N$ and cancels the exact six-label error $Ub_9$. For a different endpoint with $\Gamma z=0$ but $Nz\ne0$, a split lift of that same endpoint is impossible. One can split the averaged endpoint $\mathcal J z$ and restore the original endpoint separately for the full problem. The triangular-prism convention in the previous handoff gives 360 nonzero endpoint rows on this specific CSV.

## 7. The general cycle and its remaining obstruction

### Generic boundaries

In the alternating projective configuration complex, a boundary is a finite linear combination of boundaries of ordered six-tuples. If the six-tuples are generic in the sense of §2, apply the construction termwise. The signed average over the five surviving points is independent of the chosen representative, including the orientation sign. Hence internal cancellations occur at the actual ordered endpoint. The split in §6 can be performed once on the final sum when $Nz=0$.

If the given pentads are generic but a bounding chain is not, the following relative moving argument suffices. Work first with actual oriented tuples of distinct points before projective coinvariants. Call lengths up to three good, and require the four-set tests of §2 thereafter. Goodness is hereditary. Build an equivariant chain map $M$ into good tuples through length six, equal to the identity on good tuples. For a bad tuple $s$ choose a representative up to reordering and projectivity. The already constructed $M\partial s$ is a finite actual cycle of good faces. Cone it from a point avoiding the finite exceptional sets for its entire support. Each forbidden equality involving the new point is a nonidentity rational condition. For two different triples one can see this by comparing their distinct preimages of $\{0,1,\infty\}$ under the two cross-ratio maps. The oriented cone has boundary $M\partial s$.

Average the cone with the orientation character over the setwise stabilizer of $s$ in $\mathrm{PGL}_2(E)$. The stabilizer is finite since three distinct points determine a projectivity. The boundary remains $M\partial s$ by equivariance in lower degrees. Extend equivariantly with orientation signs. The recursion ends by length and descends to coinvariants. Applying $M$ to any bounding chain preserves its prescribed good boundary. This argument assumes a boundary exists.

### Projective gluing

For a general alternating projective **cycle**, take its signed ordered average, clear denominators and pair opposite ordered four-faces in the same projective orbit. Use a vertex of a graph for each occurrence of a pentad and an edge for each such pairing. Each edge carries the unique projectivity matching the two ordered faces. Change representatives along a spanning tree of each component. All tree matches are now literal matches. The other edges record the projectivities obtained around loops, called the holonomy here.

More explicitly, for an ordered face $F$ let $\Phi(F;Y)$ be the sum over its six target orders modulo $V_4$ and the active subsets of sizes three and four of its four slots. For each, use the frame of §4, the signed corners, uniform injections of auxiliaries and the face value $\Lambda$ with zero assigned to a constant face. Omit the coefficient 20. For an arbitrary signed list of source pentads the lift before the final split has full residual

$$
 80\sum_P n_P \sum_i (-1)^i\Phi(\partial_iP;Y).
$$

Here the source coefficients are taken **before** the unnormalized inner alternation used in §2. If the input list itself is the normalized signed average of a cycle, alternating again with the normalization $1/120$ gives that same average, so scale the lift and residual accordingly. Use a common affine chart for the finite source points. For a finite list choose auxiliaries avoiding all special ratios needed for every pentad.

After the tree changes the residual consists only of signed non-tree differences $\Phi(F;Y)-\Phi(gF;Y)$ with the indicated common factor. All other terms have already cancelled. This is a finite expression for the defect of this particular lift. It can still be altered by the full image $\Gamma(\ker e)$.

**A sufficient stopping condition.** If the loop group of each component preserves a nonempty finite set of points of $\mathbf P^1(E)$, average the oriented cone on the pentads of that component over that set. A cone with a repeated vertex is zero. The identity $\partial C+C\partial=1$ also holds in that case, since only deletion of the repeated vertex contributes to $C\partial$. The coned faces cancel in projective coinvariants along every edge. The finite set is invariant on loop edges and tree edges already agree. Thus each component bounds. Apply the relative moving argument and §4. This covers trivial gluing, a common fixed point or an invariant pair as well as a finite loop group. There is no assumption that arbitrary projective cycles admit such pairings.


**A terminating test over the rationals.** The companion gluing.py decides the finite-orbit condition for a *given* pairing on rational points. It does not need to guess an orbit size.

1. Enumerate the group by multiplying by the loop generators, stopping on closure or upon reaching 13 distinct projective matrices. A finite subgroup has size at most 12. Indeed, choose both real representatives of each element with determinant of absolute value one. They form a finite group, so averaging a positive definite form conjugates it into the orthogonal group. Its projective orientation-preserving part is cyclic, of index at most two. If a rational matrix represents a generator, its eigenvalue ratio $\zeta$ is a root of unity and $\zeta+\zeta^{-1}=(\operatorname{tr}g)^2/\det g-2$ is a rational algebraic integer between $-2$ and $2$. The possible projective orders are $1,2,3,4,6$. On finite closure, use the orbit of infinity.
2. An infinite group preserving a finite set of at least three points would embed into the finite permutation group of that set, since a projectivity fixing three points is the identity. Thus only sizes one and two remain. Find a generator whose square is nonidentity, or a pair with this property for their product. Otherwise the generators are commuting involutions or identities and generate a finite group.
3. Every invariant singleton or pair lies in the rational fixed points of that nonidentity square. Solve its quadratic equation, including the point at infinity. Test each nonempty subset of those at most two points against every generator. Failure excludes this sufficient condition for that pairing over $\mathbb Q$.

The replay independently changes the charts of all six pentads, matches 15 face pairs, removes five tree edges and checks the ten remaining loop products. It also tests finite groups, a common fixed point, a preserved pair and two examples with no finite rational orbit. An ordered incidence pairing is part of the certificate. Changing the pairing may change the result.

**Failure test.** In face_probe.py use $F$ equal to the sorted first four points of $X$, $g(x)=2x+3$, and the displayed $Y$. Evaluate at $T=11$ and $\bar T=-10$ with rational arithmetic. Transporting both $F$ and $Y$ gives identical values, as affine interpolation predicts. Transporting only $F$ leaves 39,780 nonzero specialized rows. One row of $\Phi(gF;Y)-\Phi(F;Y)$ is $-427028/197401$ with coefficient $-6$ after multiplying the unweighted $\Phi$ by 120. The specialization sends inverse letters to opposite signs and self-inverse values to zero. A nonzero specialized row disproves literal rational-function equality for this rule. It does **not** show that this difference survives all relative corrections. In particular this is a local mismatch test, not a nonvanishing example in K-theory.

### What the next proof has to establish

For the unscaled sum of loop differences $\Delta$ above, the precise test for a full lift is $\Delta\in\Gamma(\ker e)$, since two ordered lifts differ by an element of $\ker e$. Section 6 then restores the split when allowed. Requiring a separate fill for every single edge is stronger than needed.

A bounded experiment should take a finite list of equal-endpoint differences, build columns from their full fifteen-term images, and use the union of **all** their rational-function rows with the input rows. A rank certificate for this full matrix certifies success. Failure is specific to the chosen list. Never discard new rows after projecting onto the old ones. For the present weight model §3 rules out solving the remaining gluing by tuning the 120 entries again. A general proof needs another identity controlling the sum around loops, or an independent filling in the projective complex.

## 8. Verification ledger

| Check | Result | What was actually compared |
|---|---:|---|
| Archived normalized ordered endpoints | 1,440 | All coordinates and all signs |
| Permutation unknowns | 120 | Exact combined ranks 119 and 120 by integer witnesses and modular lower bounds |
| Frame templates | 11,520 | Both normalized endpoint coordinates and all deleted cross ratios over $\mathbb Q$ |
| Raw corners | 16,588,800 | Before averaging identical unused assignments |
| Exceptional corners | 40,320 | Constant matched face, omitted by §4.1 |
| Active face occurrences | 62,208,000 | Exact ordered path pairs within each box |
| Inactive face occurrences | 20,736,000 | 986,475 exact ordered path keys, all total coefficients zero |
| Transposition repair | 360 pairs | Full fifteen-label image and ordered endpoint |
| Crossing repair | 12,240 blocks | Entire input word vector, admissibility and exact return of baseline using §6 |
| Negative control | Rejected | Altering one group of 16 weights preserves local tests and fails the inactive sum |

The 82,944,000 face occurrences are the **virtual signed expansion**, including the omitted corners handled by the identity. The C++ replay compares ordered tuples of exact rational point IDs before applying $\Lambda$. Equality of those paths implies equality of rational-function labels. It does not expand millions of large polynomial fractions or constitute a proof-assistant verification. The Python checks cover the lower terms, signed identities, ordered endpoints, repairs and a small independent symbolic decoding sample. The included generator gives a finite expression for the full witness. See README.md in the replay for reproduction commands.

