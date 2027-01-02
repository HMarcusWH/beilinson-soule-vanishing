# Local fillings and the degree of a boundary witness

[Manuscript](Local-fillings.pdf) · [TeX](Local-fillings.tex) · [Initial proposal](Universal-exclusion.md) · [Lean audit](../../../../checks/2027-01-01-transport/) · [Methods](../Sources.md)

One test of the conjecture uses a single closed point for each input. A second uses a presentation with a soluble linear system there. Both are equivalences. The universal existence of the required point or presentation is open.

## Input and target

Let $q\ge2$ and $d=2q$. Choose an integral finitely generated $\mathbb Z$-algebra $S$ and an ordinary rational degree-$d$ group cycle $x$ on $\mathrm{SL}_r(S)$. In degree four $r=2$ and the output is $z=16\rho_*x-(\rho\otimes\rho)_*x$, padded to rank five. For larger weights $r=d-1$ and the output is the prescribed [Newton expression](../Newton.md). The input needs no auxiliary homotopies.

At a maximal ideal $I$, let $m_N(I)$ count the fewest nonzero terms of an actual rational bar filling of the image of $z$ over $S/I^N$. Every group here is finite. Thus every $m_N$ is finite, and reduction gives $m_N\le m_{N+1}$.

**Question.** Does every input have one maximal ideal $I$ at which the sequence is bounded? The bound can depend on the input. The witnesses can be unrelated across precisions. No assumption on their denominators is needed.

## Proof map

| Assertion | Source |
| --- | --- |
| Cost at most $m$ along a sequence of maps detecting every nonzero coefficient eventually implies the same bound in an algebraically closed generic field | [Cofinal detection](../../JetCofinal.lean), [ultraproduct](../../JetProduct.lean), [prime ideal](../../JetPrime.lean) |
| Generic nonvanishing gives one nonzero coefficient killed by **every** specialization admitting the chosen budget | [Exclusion](../../JetExclusion.lean) |
| In the other direction a filling over the fraction field works on one principal open | [Clearing denominators](../../JetDenominator.lean), [spreading out](../../JetOpen.lean) |
| Equivalence with the stable primitive formulation | [One local tower](../../JetTest.lean), [all lower precisions](../../JetPowers.lean), [dense finite-field tests](../../JetFiniteTests.lean) |
| A generic Frobenius relation gives an upper bound linear in $\lceil\log_p N\rceil$ after shrinking | [Contraction](../../JetContraction.lean), [bound](../../JetLogBound.lean) |
| A finite presentation with equations $F$, a filling over the quotient, $BF=0$ and $JU+VB=1$ at a residue solution lifts to all precisions | [Taylor formula](../../IncidenceTaylor.lean), [iteration](../../IncidenceLift.lean), [generic cost](../../IncidenceChart.lean), [equivalence](../../IncidenceTest.lean) |

Here $J$ is the Jacobian in the new variables. A linear dependence among rows at one point alone does not give the polynomial identity $BF=0$. Conversely a generic filling may be spread using a single equation $bX-1=0$. Proving existence of a smooth presentation by invoking that generic filling would be circular.

## The curve calculation on paper

Minimizing transcendence degree over all weights and degrees in a putative failure gives a curve over an algebraically closed field with vanishing over the constants. The two Tate summands disappear. The remaining source is the degree-one motive of the Jacobian. Every restriction of the class to a finite jet at a good point is zero in rational $K$-theory. In characteristic zero this uses the Adams decomposition of the relative Goodwillie comparison and the Hodge bound for complete intersections. It does not imply a common bound for the sizes of witnesses.

The manuscript proves that nonvanishing at the generic point forces

$$
m_N(P)\ge \big(1/(2n^2)-o(1)\big)\log_2 N
$$

in fixed stable rank $n$, uniformly on a good open. A spanning forest of face identifications leaves one new vertex per filling term. Effective elimination bounds the order to which an impossible generic pattern can lift. In positive characteristic a Frobenius summation gives a matching order of growth at each fixed good point. The geometric, effective and $K$-theoretic comparisons are paper arguments. A single strictly smaller asymptotic slope for each input would suffice.

## Replay

From the repository root run

```sh
python -IB ongoing/six-point/transport/jets/contact.py
```

[contact.py](contact.py) replays [twelve exact solutions](contact.json) using only the Python standard library. The [full run](../../../../checks/2027-01-01-transport/README.md) provides native generation and independent RE2 replay, including twelve deliberate errors.

* The matrix example uses a formal arc on $y^2=x^3-x+1$ and the equations $XY=A$, $YZ=D$, $XD=AZ$. Their polynomial dependency is checked before solving for the splitting matrices. The fixed correction lifts through order 32. Delayed errors test whether each new layer is checked.
* Over $\mathbb F_2[t]/t^N$, the unnormalized degree-one bar chain $[1+t]$ needs exactly $1+\lceil\log_2 N\rceil$ terms to fill. The manuscript proves minimality. The replay verifies the upper witnesses. This control lies outside the conjectural degree range.

Neither example supplies a certificate for an arbitrary projected cycle.

## Build the paper

Run `tectonic --untrusted Local-fillings.tex` here with the standard TeX bundle available. The links to the Lean sources use revision [9e43303](https://github.com/HMarcusWH/beilinson-soule-vanishing/tree/9e43303236d37f4be3acb689668624cba1776c5d/ongoing/six-point). The supplied proposal is retained byte for byte with SHA-256 `3f4c25e441619574384f50c71e3801ef4573d421fddbaabdcc9dfe1dd291a8f5`.
