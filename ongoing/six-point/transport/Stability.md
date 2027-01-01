# Fixed ranks for the two tests

**Smaller output.** A separate [polynomial calculation](Newton.md) cuts the size factor of the one-cycle test to $d^2$. The stability proof on this page is also used there.

All homology here has rational coefficients. The new results remove the unknown output rank, including from the finite-field formulation. The remaining support problem is open. The ordinary comparison with rational Quillen K-theory is still external to this development.

## Where to start

Let $q\ge2$ be the weight, $d\ge 2q$ the degree and $F$ an algebraic closure of a finitely generated field. The conclusions below are **equivalences** with the stable primitive formulation, each quantified over all the indicated data.

| Lean entry point | Input | What must be proved |
| --- | --- | --- |
| [SingleRanks.simple_iff](../SingleRanks.lean) | An ordinary rational $d$-cycle in $\mathrm{GL}_d(F)$ | Its [prescribed projection](../OneShort.lean) bounds in the stated output group. |
| [SingleRanks.all_iff](../SingleRanks.lean) | A [residual integral circuit](../SingleCircuits.lean) in $\mathrm{SL}_n(F)$ with $q\le n\le d$ | The same conclusion for the projection of its inclusion. |
| [FixedCircuits.all_iff](../FixedCircuits.lean) | A [residual triple](../PolarCircuits.lean) with $r=\max(7,d+1,2^{q-1}+2)$ and $N=\max(r,\binom r2)$ | The first entry already bounds in $\mathrm{GL}_r(F)$. |
| [ExactBounds.all_iff](../ExactResidue.lean) | Integral triple circuits over **finite fields** with $r=d+1$, $N=\max(r,\binom r2)$ and total support at most $m$ | For each $q,d,m$ there is a uniform support bound for a filling over the algebraic closure in rank $r$. |

The finite-field version needs no restrictions on separation or earlier weights. Its necessity even gives a uniform bound for all rational inputs over **all** fields, with a filling defined over the input field. No effective value for this bound follows.

## Why these ranks suffice

For an infinite field and $d>0$, [surjection](../FrameStability.lean) and [injection](../FramePadding.lean) prove that padding

$$H_d(\mathrm{GL}_n(F))\longrightarrow H_d(\mathrm{GL}_{n+1}(F))$$

is onto for $n\ge d$ and injective for $n>d$. These ranges suffice here. The classical stability theorem of [Nesterenko and Suslin](https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=1233&wshow=paper) gives sharper information. The proofs here are internal to Lean, using the repository's homogeneous chains.

Take independent lists of rows in $F^{n+1}$ as auxiliary marks. An equivariant cochain on marked chains has two commuting coboundaries, the ordinary bar coboundary $v$ and alternating deletion of marks $\delta$. To solve $v b=f$ for a fixed list, work on the stabilizer. A closed cochain on a list of length at least two which is skew under exchange of its first two marks kills every stabilizer cycle. Indeed the swap acts trivially on stabilizer homology by [shear removal](../FrameProjection.lean) and [exchange](../FrameExchange.lean). This gives a vertical primitive by linear extension on the coinvariants. Spread to the orbit and take half the difference with the transposed primitive.

For a finite family of lists of length below the ambient dimension, the complement of the union of their spans contains a common extra mark. [Generic evaluation](../FrameMean.lean) extends the value of functions constant on such complements to a linear functional. Transport it by the head of each bar tuple to keep equivariance. Inserting that mark [integrates](../FrameHorizontal.lean) horizontally closed cochains. This does not assume an invariant mean for the group.

Suppose $\delta f=0$ and $v b=f$. Integrate $\delta b$ vertically one mark further to find $t$ with $v t=\delta b$ and $\delta t=0$ by induction on the remaining bar degree. At degree zero an integrable cochain is zero. For $\delta u=t$, replace $b$ by $b-vu$. This preserves $v b=f$ and kills $\delta b$. [FrameDescent](../FrameDescent.lean) formalizes the induction. Starting with a class zero on a point stabilizer gives [surjectivity](../FrameSurjection.lean) by duality. Extending an arbitrary stabilizer class to single marks and applying the argument to its differences gives [injectivity](../FrameInject.lean) with one more available mark. The last row stabilizer retracts onto the smaller general linear group, with the shear invisible on homology.

At the endpoint $n=d$, the mixed components of a reduced diagonal have degrees $0<i,j<d$. Padding is injective there. [FrameMarginal](../FrameMarginal.lean) constructs simultaneous left inverses on those components. The [primitive argument](../FramePrimitive.lean) therefore lifts stable primitives to rank $d$ and confines their Adams weights to $1,\ldots,d$. For a primitive in rank $r>d$, a zero stable class is already a boundary. This also applies to the exterior defect in rank $N\ge r$. See [FrameEndpoint](../FrameEndpoint.lean).

## What the single-cycle test computes

In the [one-cycle construction](OneCycle.md), use only the factors indexed by $1,\ldots,d$ other than the desired exponent. The Adams sweep applies tensor square minus twice exterior square on chains, and the final primitive sweep applies block doubling. The order matters because the Adams identity is evaluated after primitive projection. For input rank $n\ge2$ the [shortened output](../OneFixed.lean) has rank $2^{d-1}n^{2^{d-1}}$ and support at most $6^{d-1}$ times input support. The rank exceeds $d$, so it is enough to test ordinary boundaries there. This is a bound on the projected cycle. Producing its filling is the unproved step.

## Why only support remains in finite characteristic

[ExactBounds](../ExactBounds.lean) applies the fixed-rank criterion to the residue field of a family of failures of any proposed support bound. Keeping the input supports fixed, the pattern transfer lemmas give a common bound for the residue boundaries on a large set of indices, contradicting the failures. Conversely [ExactResidue](../ExactResidue.lean) decomposes a finite-field triple of total support at most $m$ into at most $m$ circuits. A bound $B$ gives a filling of size at most $mB$ in the closures. This passes to the residue of the closures, then reflects through the field embedding using the existing specialization theorem and injectivity above degree $d$. Approximation of finitely generated fields and the previous reduction to them finish the equivalence.
