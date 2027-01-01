# Uniform filling bounds in the all-weight test

**1 January 2027.** The exact logarithmic bound holds at every tested weight for total support at most four. The general estimate is open. The proof below also reduces **uniform boundedness** to finitely many weights for each fixed integral mass budget. The set of budgets is still infinite.

Read [Range.lean](Range.lean) for the unconditional cases, [Simultaneous.lean](Simultaneous.lean) for the remaining statement, and [Equivalence.lean](Equivalence.lean) for the relation to vanishing. [Stable §§1–2](Stable.md) specify the groups, the field of definition of each chain and the two costs.

Write $q\ge 2$ for the Adams weight, $d=2q$ and $c=d-2^{q-1}$. In the Lean files $w=q-1$. The degree and first matrix rank are both $d$. The exterior rank is $\binom d2$. The group maps $L,J$ are exterior square and block inclusion. The input must satisfy all three equations

$$
\partial z=0,\qquad \partial a=(\Delta_\#-i_{1\#}-i_{2\#})z,
\qquad \partial b=L_\#z-cJ_\#z.
$$

Support counts distinct nonzero terms after collecting rational coefficients. Integral mass counts repetitions with absolute values. All terms retain degeneracies. In [Growth.lean](Growth.lean), `Uniform` quantifies over all finite fields and allows output over their algebraic closures. `AllWeights` asks for the eventual bound $\log Q/(d\log\log Q)$ on rational output support for every $q,m$. No theorem here asserts `AllWeights` unconditionally.

## What has a uniform bound

| Input | Conclusion | Lean proof |
| --- | --- | --- |
| Total rational support at most three | $z=0$ | [SmallBudget.zero](SmallBudget.lean) |
| Total rational support at most four | $z=0$ for $d\ne8$. At $d=8$ a filling has at most 2,044 terms. These bounds hold over the original field. | [Range.four and Range.log_four](Range.lean) |
| Integral mass at most $m$, $q\ge 2m+5$ | $z=0$ in every field | [Range.high_weight](Range.lean) |
| $L_\#z=0$ as a chain | At most $(2^{d+1}-1)\,2\,\lvert\operatorname{supp}z\rvert$ terms | [Range.exterior_zero](Range.lean) |
| Degree eight and all vertices of $b$ lie in the image of $L$ | For support sizes $s=\lvert\operatorname{supp}z\rvert$ and $t=\lvert\operatorname{supp}b\rvert$, at most $1022(s+10t)+t$ terms | [Range.image_witness](Range.lean) |
| The cycle and diagonal witness of bounded support come from one abelian group | A common bound depending only on degree and input size, including after any group homomorphism | [AbelianGrowth.uniform_image](Abelian.lean) |
| Each group of surviving faces with the same normalized tuple has its heads in a bounded progression modulo a bounded finite subgroup | An explicit bound independent of the order of the progression step | [Coset.fill_progression](Coset.lean) |

The two uses of $m$ have different meanings. Large coefficients are allowed for rational support. The high-weight cutoff uses **integral mass**. Converting between the budgets changes them, often drastically.

### Four terms and the zero coefficient

The sum of the coefficients of the boundary of one even-dimensional simplex is one. A nonzero cycle therefore needs at least two terms. At least one of its tuples is nonconstant. The reduced diagonal of this tuple requires three distinct kinds of face, coming from the diagonal and the two factors. No other input tuple cancels those occurrences. If a single simplex supplied all three, each face would impose a condition on all but one of its vertices. The three faces have a common vertex in degree at least two. Translating this vertex to the identity, every vertex lies in at least two of the three subgroups, whose pairwise intersections are trivial. That would make the faces constant. Thus $a$ also needs at least two terms. [SmallBudget.lean](SmallBudget.lean) proves this with repeated vertices allowed.

The chain norm satisfies

$$
(|c|-1)\|z\|_1\ \le\ \|\partial b\|_1\ \le\ (d+2)\|b\|_1.
$$

Indeed $J$ is injective, $L$ can only combine terms, and each simplex of $b$ has $d+2$ faces. [Four.lean](Four.lean) proves both estimates. [Scalar.lean](Scalar.lean) proves $|c|\ge 2$ except at $q=4$, and $|c|-1>(d+2)m$ when $q\ge 2m+5$. The latter kills a nonzero integral cycle since its mass would be at least one.

With four terms a nonzero $z$ leaves no room for $b$. For $d=8$ we have $c=0$, so $L_\#z=0$. The kernel of exterior square has at most two elements by the minor identities in [WedgeKernel.lean](WedgeKernel.lean), including in characteristic two. The following construction handles the resulting chain cancellation.

### The finite-kernel prism

Let $f:G\to H$ have kernel $U$ of order at most $k$. For a vertex $v$ write $A_v$ for the average of the operations of prepending $uv$ over $u\in U$. On homogeneous chains, [KernelPrism.lean](KernelPrism.lean) defines

$$
P[v]=A_v[v],\qquad P[v,s]=A_v([v,s]-P[s]).
$$

The map $P$ commutes with simultaneous right translation. For the raw boundary $D$, the remainder $1-DP-PD$ depends on each tuple only through its image under $f$. One proves this first for a vertex and then by prepending the averaged vertex. Therefore it annihilates the kernel of the chain map. On a cycle $z$ with $f_\#z=0$, normalization kills $P D z$ and the normalized $P z$ fills $z$. The cost per simplex is at most $p_0=k$, $p_{d+1}=k(1+p_d)$. For $k=2$ this gives $p_8=1022$, and the exceptional four-term case has at most two terms in $z$.

If the image bounds on its own subgroup, lift each vertex of the witness separately, then apply the prism to the residual cycle. In general the exterior witness is allowed to use **all** matrices of the larger group. This is precisely where applying the lifting lemma without its image condition would fail.

### Small face transitions

Write $N$ for normalization by the first vertex. A homogeneous cycle lift $y$ with $Ny=z$ gives a filling of cost at most $|\operatorname{supp}y|$ by coning. Conversely a filling with $k$ terms gives such a lift of cost at most $(d+2)k$ by taking its raw boundary. [Cone.lean](Cone.lean) proves this and the finite averaging bounds.

Suppose that, in each fibre of $N$ on the support of $Dy$, the surviving first vertices have the form $p t^j$ with $0\le j\le L$. The origin $p$ may vary with the fibre. The step $t$ is shared. Telescoping writes $Dy=(T_t-1)v$ with at most $b=m(d+1)L$ terms in $v$ when $y$ has at most $m$ terms. Here $T_t$ is right translation. Thus $Dv$ is invariant under $T_t$. If $Dv=0$, cone $v$ to correct $y$. Otherwise the stabilizer of $Dv$ acts freely on a surviving tuple and has order at most $db$. Average $y$ over that stabilizer. [Progression.lean](Progression.lean) gives the bound

$$
\max\{m+2b,\ mdb\}.
$$

In particular two arbitrary heads always suffice with $L=1$. [Coset.lean](Coset.lean) allows right errors in a finite subgroup $U$ normalized by $t$, replacing $m$ by $m|U|$. The order of $t$ may be unbounded. [Threshold.lean](Threshold.lean) gives a direct sufficient test for variable costs $B$ as well, namely $(Bd)^2\le\log Q$ and $1<\log Q$.

## Equivalences and the open case

[Equivalence.uniform_iff_closed](Equivalence.lean) proves that a field-independent support bound at every budget, for one fixed weight, is equivalent to the following statement over every algebraically closed field. Every triple satisfying the three chain equations admits a filling at rank $d$. Neither direction assumes homology stability.

1. For the forward implication, [Restriction](Restriction.lean) descends the input to a subfield generated by finitely many entries. [Approximation](Approximation.lean) embeds its countable algebraic closure into an ultraproduct of finite fields by successively taking closed points of finitely generated integer subalgebras. [Residue](Residue.lean) lifts invertible matrices through the quotient. A fixed support bound lets a filling pass to the ultraproduct of the algebraic closures. [Specialize](Specialize.lean) brings the filling back without increasing support, using a closed point of the algebra generated by all output entries and their inverses.
2. In the reverse direction, a sequence with unbounded minimum support would give three bounded lists of input tuples. [PatternTransfer](PatternTransfer.lean) and [WitnessTransfer](WitnessTransfer.lean) transfer the collision patterns in all three equations simultaneously. [Closed](Closed.lean) verifies algebraic closedness of the ultraproduct of the closures. The boundaries on one fixed finite set form a finite-dimensional rational vector space. Fill a basis, then use the union of its supports. This supplies one common bound on an ultrafilter-large set of coordinates and contradicts the sequence. [Compact](Compact.lean) keeps all rational coefficients in $\mathbb Q$ throughout.
3. [Elimination](Elimination.lean) uses integer column elimination. Each pivot transforms a coefficient bound $D$ to $2D^2$. Write $P(m,D)$ for $m$ iterations and $H=\max(d+2,3,1+|c|)$. For a given finite field the bounds include $S_m\le mM_{P(m,H)}$ and $M_m\le P(S_m+1,\max(m,d+2))$. These suffice for equivalence of uniform boundedness. They do not preserve a sharp logarithmic rate.
4. [Simultaneous.shared_iff_support](Simultaneous.lean) proves that one mass bound at each budget, shared by **all weights and all finite fields**, is equivalent to weight-by-weight uniform support bounds at all budgets. For a fixed integral mass $m$, only $2\le q\le 2m+4$ can have a nonzero target. The proof takes a maximum over this finite range.

**The remaining assertion** is [Simultaneous.Remaining](Simultaneous.lean). For each $m$ and each $2\le q\le 2m+4$, give a field-independent rational filling bound for integral triples of mass at most $m$ whose collected support is at least five, with $\partial b\ne0$, outside [Growth.Restricted](Growth.lean). This excludes the specified short progressions, bounded subgroups of face ratios, and bounded abelian presentations. `shared_iff_remaining` proves equivalence with the simultaneous mass statement. `logarithmic_of_remaining` proves sufficiency for the exact all-weight logarithmic target. The unbounded quantifier over $m$ remains essential.

[Equivalence.uniform_iff_vanishing](Equivalence.lean) relates this fixed-rank test to the diagonal in the stable primitive model **assuming** the indicated stabilization bijectivity and injectivity. The quantitative reverse implication from a logarithmic rate by counting diagrams, the off-diagonal reduction and comparison with Quillen K-theory in [Stable](Stable.md) remain paper arguments. A compactness argument alone needs a constant support bound.

## What transferred from the three repositories

| Source rechecked | Use in this proof |
| --- | --- |
| [math, homogeneous chains](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Chains.lean) and [prism](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage/Slat/Homology.lean) | The pinned project already includes the chain model. The new prism averages its prepended vertex over the kernel and tracks support. |
| [gln, commuting-operator coinvariants](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/PeriodicComplexes/Coinvariants.lean) | The geometric sum and augmentation difference suggest the telescoping step. Here it is proved for actual right translations. The short-stabilizer argument bounds the cost when the order is unknown. |
| [zeta-23-lean, valuation pivots](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Common/ValuationPivotMatrix.lean) and [growth envelopes](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/ExceptionalZero/FilteredGrowthEnvelope.lean) | These provided elimination and finite-range proof strategies. A local valuation bound does not give an integral mass bound. The Lean proof uses cross multiplication on the actual bar equations and the exterior norm inequality for the tail. |

The extension uses the existing pinned project without adding any donor dependencies. Run `python -IB ongoing/six-point/audit.py` from the repository root. See the [verification record](../../checks/2027-01-01/README.md).
