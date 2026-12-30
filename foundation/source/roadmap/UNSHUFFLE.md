# Signed unshuffles on parallel arrows

29 December 2026 · Research proof for review · [Free paths](FREE-PATHS.md) · [Hankel criterion](HANKEL.md) · [Source crosswalk](GLN.md)

An Adams operation on loops typically multiplies the length of the word on which a trace is evaluated. We construct a representative of the same homology operation that preserves length. On determinant-one lists of size two it acts by the square of the power, already on functions.

Use an algebraically closed field $F$ of characteristic zero and $N$ labels, with differential given by alternating restriction, deleting one label at a time. We start in positive numbers of labels. On zero labels one may use the constant term with the identity operation. In this note a signed function $f$ satisfies
$$
 f(iw)=-f(wi),\qquad f(uiiv)=f(uv).
$$
It is zero on odd words and at the empty word. In $\mathcal T^-$ these functions have finite Hankel rank. In the subspace $\mathscr X^-$ they are virtual traces. A typical generator of the latter comes from invertible matrices $g_i$ on a common space. Use the odd involutions
$$
        S_i=\begin{pmatrix}0&g_i\\g_i^{-1}&0\end{pmatrix},
  \qquad f(w)=\operatorname{str} S_w=\operatorname{tr}(\Gamma S_w)
$$
where $\Gamma$ assigns the two summands signs $+,-$. See [HANKEL §2](HANKEL.md#2-rank-is-a-sum-of-squares) for the signed basis.

## 1. The operation and a prism

For an integer $r\ge1$ and a word $w$ of length $2m$, color its positions independently by $1,\ldots,r$. Let $\pi_\kappa$ read the colors in order, preserving the original order within each color. Define
$$
       Q_r f(w)=r^{-m}\sum_{\kappa}
                   \operatorname{sgn}(\pi_\kappa)\,
                           f(\pi_\kappa w).                       \tag{1}
$$
Give value zero on odd words. The two successive sorts in $Q_rQ_s$ are the sort by an ordered pair of colors with the second sort primary. Signs multiply and the two normalizations give $(rs)^{-m}$. Thus $Q_rQ_s=Q_{rs}$ and $Q_1=1$.

**Theorem 1.** On both $\mathcal T^-$ and $\mathscr X^-$, (1) is a chain map homotopic to the power operation $\Psi^r f(w)=f(w^r)$. For a cycle vanishing upon every deletion, one can pass from one operation to the other by changing the rule at **one label at a time**, staying among such cycles.

**Proof.** Use the finite-dimensional graded quotient of the word algebra constructed in the proof of [HANKEL, Theorem 2](HANKEL.md). Denote its generators also by $S_i$. Its functional $\ell$ is zero on odd elements and satisfies
$\ell(ab)=(-1)^{|a||b|}\ell(ba)$ on homogeneous inputs. In the virtual trace case one can work separately on each matrix representation with $\ell$ its supertrace.

Use the graded tensor product of $r$ copies. Generators $S_{ij}$ in distinct slots anticommute. Set
$$
       L_i=r^{-1/2}\sum_{j=1}^r S_{ij},\qquad
       P_i=\eta\prod_{j=1}^r S_{ij},\qquad
                        \eta^2=(-1)^{\binom r2}.
$$
Multiply in increasing order of slots. Both operators square to one. Define
$$
       \ell_r(a_1\widehat\otimes\cdots\widehat\otimes a_r)
                             =\ell(a_1\cdots a_r).
$$
Let $\sigma$ rotate the first slot to the last with the sign from moving its homogeneous factor through the others. Then
$$
              \ell_r(uv)=(-1)^{|u||v|}\ell_r(v\sigma(u)).
$$
For $u$ supported at slot $j>1$ this follows by counting the factors before slot $j$ on the left and after slot $j-1$ on the right. At $j=1$ use the signed trace identity for $\ell$. These cases generate the tensor algebra and consecutive moves give the displayed formula.

We have $\sigma(L_i)=L_i$ and $\sigma(P_i)=(-1)^{r-1}P_i$. In any nonzero evaluation of a homogeneous word the total original parity is even. For $L_i$ the crossing sign is $-1$. For $P_i$ it is $(-1)^r$ and the extra rotation contributes $(-1)^{r-1}$. Thus in both cases moving the letter from the front to the end negates the value, **including even $r$**. Mixed assignments of the two rules to individual labels obey both signed laws. They are representative functions by the finite-dimensional realization. Expanding their products expresses each value as a linear combination of values of $f$ itself. This proves independence of the realization. No expansion can introduce a missing label.

For the trace subspace one more check is needed. On the graded tensor power of the representation space let $C$ be the signed cyclic permutation that sends the first slot to the last. Then
$$
                      \ell_r(u)=\operatorname{tr}(T u),
                          \qquad T=\Gamma_{\rm tot} C.
$$
This contraction can be checked on homogeneous matrix units. The column index in each slot must equal the row index in the next, cyclically. The tensor and cyclic permutation signs cancel the parity signs of all but the first row index, leaving precisely the supertrace of the product. Conjugation by $T$ negates both $L_i$ and $P_i$. The operator $T$ has finite order, and $T^2$ commutes with every mixed letter. On each eigenspace of $T^2$ rescale $T$ by a square root of the eigenvalue to obtain an involution. Its positive and negative spaces are interchanged by every mixed letter. The readout is therefore a linear combination of actual signed traces, also for mixed assignments.

The all-$L$ rule gives (1) by collecting slots, including the sign of the stable sort. For the all-$P$ rule the sign of collecting the slots of two consecutive letters is $(-1)^{\binom r2}$, cancelled by $\eta^2$. Pair all letters. The result on an even word is $f(w^r)$. On an odd word both sides are zero, since moving a whole odd copy around $w^r$ negates the value.

Number the labels starting with zero. For the $i$th summand of the prism use $L$ through $i$, insert a second copy of $i$ using $P$, and use $P$ thereafter. Multiply by $(-1)^i$. On deleting either copy the two terms telescope as $i$ varies. The other deletions cancel with the prism after deletion of the corresponding original label. This gives
$$
                          \partial H+H\partial=\Psi^r-Q_r.
$$
If the input vanishes on all proper restrictions, the extra deletions vanish separately. The same duplication argument works with any fixed choices on the other labels. $\square$

The identity is over $F$. The result on rational virtual trace homology can be used after scalar extension, which detects rational linear relations. No claim is made that every individual mixed trace has rational coefficients in the signed basis.

## 2. A degree bound from singleton blocks

**Theorem 2.** On a fixed even word of length $2m>0$ the expression $r^m Q_r f(w)$ is a polynomial in $r$ of degree at most
$$
              \min(2m,m+\lfloor N/2\rfloor).
$$
Consequently the finite word windows admit simultaneous weight projections for all $Q_r$. The maximum Laurent exponent is at most $\lfloor N/2\rfloor$.

**Proof.** Choose the $k$ occupied colors, then choose their positive block lengths with total $2m$. The choice of occupied colors contributes $\binom rk$. For given lengths the remaining terms are permutations of the original positions that increase within each block. Group them by the output word. If $2k-2m>N$, there are more than $N$ singleton blocks. Two of their output letters agree. For this output interchange the two singleton preimages. It preserves the ordering constraints, fixes the output and reverses the sign. Thus the whole coefficient vanishes. This proves the bound, with zero constant coefficient at every positive length.

On a finite window write $Q_r=\sum_j r^j E_j$ as a finite Laurent polynomial. Comparing coefficients in the two variables of $Q_rQ_s=Q_{rs}$ gives $E_i E_j=0$ for $i\ne j$ and $E_j^2=E_j$. The sum of the $E_j$ is the identity by $Q_1=1$. The argument uses the infinitude of the positive integers in $F$. $\square$

There are two limitations. First, the bound is an upper bound and the weights with $N=n+1,\ n\ge2q$ satisfy it. Second, allowing all lengths at once gives no proof that an individual projection preserves finite rank. Even compatible system-wide solutions to the face equations can have infinite rank, as in [HANKEL §5](HANKEL.md).

## 3. Clifford systems and weight two

Use a symmetric scalar matrix $B$. Suppose a signed function satisfies
$$
          f(uijv)+f(ujiv)=B_{ij} f(uv)                             \tag{2}
$$
for every pair of labels, and that at most $2q$ letters span the others in the following sense. There are a set $Z$ of at most $2q$ labels and coefficients $p_{ia}$ such that
$$
                    f(uiv)=\sum_{a\in Z}p_{ia} f(uav)                \tag{3}
$$
in every context. Finally assume all values below length $2q$ vanish.

**Theorem 3.** Under these hypotheses $Q_r f=r^q f$ for every $r\ge1$.

**Proof.** The function $Q_r f$ satisfies (2) with the same $B$. In the two sums, assignments putting the adjacent positions in different slots cancel in pairs by interchanging their colors. Assignments to the same slot give adjacent positions in the sorted word, and removing both does not affect the sign. Summing over the common slot gives $r$ choices, just compensating for the extra factor $r^{-1}$. Equation (3) transfers by linearity. On words of length $2q$, (2) and the shorter vanishing imply alternation, so every sign in (1) cancels with the sign of the permutation of the word. The answer is $r^{2q-q}f(w)$. The shorter values remain zero. For longer words argue by induction in the length. The difference $Q_r f-r^q f$ is alternating at the new length by (2). Expand in the spanning letters by (3). Every resulting word has a repetition and hence zero value. $\square$

For example take the generator matrices of a Clifford algebra on a nondegenerate space of dimension $2q$ and an even graded trace with the signed rotation law. Choose an orthogonal basis. Below length $2q$ every basis word misses a basis element. In even length that missing invertible odd element commutes with the word by anticommutation, so conjugation by it both preserves and negates the value. Odd lengths already vanish. This gives the short-length hypothesis.

For arbitrary $g_i\in\mathrm{SL}_2(F)$ take the odd matrices of §1. The adjugate on $2$-by-$2$ matrices is linear. Polarizing the identity $g\operatorname{adj}(g)=\det(g)I$ gives
$$
                  S_i S_j+ S_j S_i
                    =\operatorname{tr}(g_i g_j^{-1})I .
$$
Each generator lies in the span of at most four of them. The trace difference at length two is zero because the two traces are equal, by the same polarized determinant identity or invariance of trace under inversion in $\mathrm{SL}_2$. The value at zero is zero. Thus Theorem 3 applies with $q=2$ and no genericity hypothesis.

**Corollary.** For every virtual sum of such lists the power operation $\Psi^r$ acts on its cycle class by $r^2$. The coefficient $4$ for the two-copy sum rule is an equality on every word. To get the power operation itself one uses the prism. This calculation alone cannot bound the cycle. In particular it leaves the weight-two equation at five labels open.

## 4. Replay and scope

```sh
(cd lean && lake build BeilinsonSoule.SpinWeight BeilinsonSoule.SingletonBlocks)
python -X utf8 -IB roadmap/unshuffle.py --engine ../RE2-alpha11
```

For $r=2$, [Unshuffle](../lean/BeilinsonSoule/Unshuffle.lean) and [UnshuffleFinite](../lean/BeilinsonSoule/UnshuffleFinite.lean) construct the two actions on functions, prove the mixed laws for arbitrary choices, realize the result in finite dimension and identify the product action with word repetition. [UnshufflePrism](../lean/BeilinsonSoule/UnshufflePrism.lean) proves `prism` on full cycles. Its conclusion is a finite sequence of neighboring-face moves in the representative function complex. [SingletonBlocks](../lean/BeilinsonSoule/SingletonBlocks.lean) formalizes the permutation cancellation and binomial bound for arbitrary lengths and numbers of colors. [UnshuffleGram](../lean/BeilinsonSoule/UnshuffleGram.lean) and [UnshuffleVolume](../lean/BeilinsonSoule/UnshuffleVolume.lean) prove the two-copy version of Theorem 3. [SpinTwo](../lean/BeilinsonSoule/SpinTwo.lean) and [SpinWeight](../lean/BeilinsonSoule/SpinWeight.lean) verify its hypotheses for all determinant-one two-by-two matrix families and prove `Spin.weight`.

The [script](unshuffle.py) checks 26,240 mixed-rule cases, detects 714 failures under a changed product sign and tests the power law on 36 nonzero determinant-one examples. It uses exact elimination from [the Encabulator release](ALPHA11.md) for the finite ranks and weight spaces, including cone minors of sizes 8, 20 and 40. In the full alternating window with five labels through length eight, the 39 dimensions split with multiplicities $6,9,17,5,2$ at exponents $-2,-1,0,1,2$ respectively. This is a finite calculation. Neither a formal comparison with motivic groups nor the general $r$-fold tensor construction in §1 is part of these Lean proofs.
