# Six-point support and stable Adams weights

[Research handover](../../HANDOVER.md) · [All 646 modules by topic](MODULES.md) · [Theorem index](../../checks/2027-01-01-transport/theorems.tsv) · [Reproduction](../../REPRODUCING.md#january-proof-extension)

**2 January 2027 · Research for review.** The signed-basis test covers all weights. Two complementary tests use projective configurations in degree four and ordinary group chains in all degrees. The general growth estimates in both arguments are open, including the step needed for the general elliptic case. The [uniform growth guide](Growth.md) gives the checked cases and the outstanding assertion in Lean.

**Latest companion.** [Word functions](transport/words/) investigates the [free-group criterion](../../foundation/source/roadmap/FREE-GROUPS.md). [Coefficient fillings](WordCone.lean) work for every normalized input. [Finite flags](WordFlag.lean) and [conjugacies](WordConjugacy.lean) give sufficient hypotheses for actual diagram boundaries. This companion and the signed-basis equivalence use different relations.

## Lean entry points

This directory extends the [WeightProof project](../../projects/lean-k-theory/). Run the audit from the repository root. Files stay in this directory so their imports and the manuscript links remain stable. For a guided route through the later comparisons, use the [transport guide](transport/README.md).

| Start here | Question left open |
| --- | --- |
| [Local fillings](transport/jets/) · [Jets.all_iff](JetTest.lean#L55) | Does each input have a single closed point with bounded cost at all precisions? |
| [Lifting a solution](IncidenceTest.lean) | Can one construct a finite presentation whose residue solution admits the required splitting? |
| [One degree per weight](EdgeTests.lean) | Does the prescribed image of every ordinary cycle bound? |
| [Signed bases](HornAllRanks.lean) | Can one enlarge the remaining matched pairs into the permitted subgroup cases? |

The first three are equivalent to the full stable primitive statement. In the last formulation one must also discharge the arithmetic case over the algebraic numbers. The [joint run](../../checks/2027-01-01-transport/) records the precise scope.

**[A specialization theorem for the trilogarithm](transport/trilogarithm/).** The 22-term relation specializes at arbitrary places. The induced map on the kernel of the Bloch differential splits extension along the rational line. The proof in Lean treats all residue characteristics. Injectivity of the retraction is the remaining weight-two test, using the external comparison of Kupers, Rudenko and Sierra.

**[Separately cancelling cycles](transport/Trades.md).** A nonzero class carried by such a chain needs at least 32 orbits in degree four by the Lean bound. The tensor argument on paper raises this to 36. Passing from an ordinary cycle to these representatives can enlarge support.

### Transport and comparison

- [The finite word test](transport/Spectra.md) excludes all paired ranks up to the degree and confines the remaining pairs to those with a short spectral witness for every matching, subject to the stated arithmetic case.
- [The signed-basis comparison](transport/Comparison.md) gives a [two-list criterion](transport/FiniteMoves.md).
- [Projection and subgroup detection](transport/Routes.md) permit infinite groups and arbitrary matched inputs.
- [Finite coefficient spaces and covers](transport/Colours.md) restrict the remaining representations.
- [One degree per weight](transport/Degrees.md) gives the current test, with no hypothesis at lower weights.
- [The index pairing](transport/Index.md) reads a kernel functional one degree higher.
- [Amplification](transport/amplification/) records the two supplied notes and further work on the cost of independent rows and moving labels.
- [The rank criterion](transport/Independent.md) allows one bounded relation among a list of projected cycles.
- [The finite-field criterion](transport/Finite.md) needs just one ordinary cycle, with one determinant-one input rank for each degree.
- [The two-term test](transport/Plane.md) reduces degree four to rank two with output in rank five.
- [Vector and projective configuration tests](transport/Configurations.md) now link a bar cycle to projective filling in rank two.
- Read the [paper](transport/paper/Bounded-rank-cycles.pdf) for the proof of the reduction.
- [The top input rank drops out](transport/Rank.md). The [quadratic support test](transport/Newton.md) needs just one cycle.
- [The fixed-rank tests](transport/Stability.md) remove the unknown output rank.
- [The one-cycle test](transport/OneCycle.md) needs only an ordinary cycle and gives a prescribed output.
- [The component test](transport/README.md) applies to arbitrary supports.
- [TorusCircuits](TorusCircuits.lean) uses the [Adams weight of the diagonal subgroup](transport/Torus.md).
- [Virtual vanishing](AnchorVirtual.lean) excludes a direction with only virtually free image groups.
- [Invariant flags](transport/Flags.md) also permit virtually triangularizable images in the same test.
- [Weight detection](transport/Weights.md) adds an exact first-weight test in all characteristics.
- [The control circuit](transport/Control.md) has two different embeddings from those in the conjecture.

## Results and dependencies

| Question | Result | Evidence and limits |
| --- | --- | --- |
| What if at most two signed pentads occur? | Their sum already vanishes in the alternating projective space if its deletion vanishes. Thus $B_1(q)=B_2(q)=0$. | [Single](Single.md), [Short](Short.md) and [243 polynomial systems](short/check.py). The case split is a written proof. |
| What if two distinct rows occur with arbitrary rational coefficients? | A nonzero cycle has coefficient ratio $5:1$ or $2:1$ and one base column suffices. | [Pairs](Pairs.md) uses the signed result and the [exception checks](pairs/check.py). |
| How far do the short input arguments extend? | For fixed characteristic, $B_3(p^a)\le3(p^8+1)$. Through five signed terms each surviving pentad has transcendence degree at most one. | [Short](Short.md) identifies the external field results and earlier computer-assisted arguments required for uniformity across all prime powers. |
| Can extra field elements shorten a filling? | Through cost two no extension is needed. Through cost three the quadratic extension suffices for finite base fields. For $q\le32$ the minima descend at **all costs**. | [Descent](Descent.md), [exact profiles](profiles.py) and [closure test through three columns](three.py). The test by row count fails at 41. |
| How many projective systems must be considered? | At most $\exp(m\log m+O_n(m))$ for $m$ six-tuples and $n$ signed input pentads. For each fixed $n$, an eventual upper bound of $\log q/\log\log q$ on the minimum in the worst case would suffice. | [Forest](Forest.md). The implication to $K_4^{(2)}$ still uses the [projective comparison](../../foundation/source/campaign6/Comparison.md). |
| How can all weights be tested? | A primitive of rank $r$ satisfies the weight-$w$ equation exactly when its exterior-square image equals $(r-2^{w-1})$ times its class after stabilization. | [Stable](Stable.md), [Lean proof](Tensor.lean) and [degree-four bar check](bar.py). Removing padding uses homology stability. Products, residues and comparison with Quillen K-theory are external. |
| What is equivalent to the entire stable primitive statement? | A bound on rank and support over finite fields for all degrees, or qualitative filling after padding on separated circuits. Both remain open. | [Proof guide](Full.md), [finite test](StableBounds.lean), [circuit test](FullCircuits.lean) |
| Which cases of uniform growth are proved? | All weights through total rational support 29, a growing range with weight, and structural cases of arbitrary support. The cycle is zero for $q\ge2m+5$ at integral mass $m$. | [Growth](Growth.md), [support cutoff](Survivors.lean) and [equivalences](Equivalence.lean). |
| What suffices for the unrestricted case? | Bound [surviving integral circuits](Circuits.md) beyond the [support bounds](AnchorSupport.lean), or prove existence for them over algebraic closures of finitely generated fields. | [Both tests](Survivors.lean) are open. Lean proves equivalence to uniform boundedness. |

For the all-weight route the targeted estimate takes a concrete form. Fix even $n\ge4$ and a total support budget $m$ for a cycle and its two boundary witnesses. For all sufficiently large prime powers $Q$, construct a rational filling of the original cycle in $\mathrm{GL}_n(\overline{\mathbb F}_Q)$ using at most $\log Q/(n\log\log Q)$ simplices. [Stable §§1–6](Stable.md) gives the quantifiers and an alternative using integral mass. In degree four the input ranks are 4 and 6. The finite-group average alone gives a polynomial bound in $Q$ and does not settle this question.

## Run the checks

Use Python 3.12 from the repository root. See the [run record](../../checks/2027-01-01-transport/README.md) for the Lean 4.35.0 setup.

```sh
python -IB tools/check.py --six-point
python -B ongoing/six-point/verify.py ongoing/six-point/certificates.jsonl
python -IB ongoing/six-point/audit.py --reports ../six-point-run
```

The first command checks the [theorem and source index](../../checks/2027-01-01-transport/theorems.tsv), recomputes all support profiles, regenerates and compares the 31 certificates, and runs the polynomial, orbit, group-chain, specialization, local and word checks including deliberate failures. The second checks just the positive certificates. The third needs a new report directory and uses [lean-k-theory](../../projects/lean-k-theory/README.md) as its Lake root. The [counting](Patterns.lean), [descent](Descent.lean), [exterior-witness](Tensor.lean) and [uniform growth](Growth.md) results are exported together, with 3,379 theorems across 646 files. They do not include the finite enumerations or the full geometric implications.

## Search one cycle

The [example input](example-25.json) is the three-term cycle over the field of order 25 from [Descent §3](Descent.md#3-exact-values-through-32). From the repository root, choose a fresh output path and run

```sh
python -B ongoing/six-point/solve.py ongoing/six-point/example-25.json 2 --output ../filling-25.json
python -B ongoing/six-point/verify.py ../filling-25.json
python -B ongoing/six-point/three.py ongoing/six-point/example-25.json
```

The verifier should report `3 signed pentads, 2 terms`. With budget `1` the search exits with `No filling within budget in the specified finite field`. The [replay](replay.py) checks this example against `q25-n3` and rejects a changed coefficient, an incorrect partition, a repeated point and an invalid root.

For your own input, copy [example-25.json](example-25.json) to a working directory and edit the field and the signed terms. Omit `--output` to print the certificate to standard output.

* [solve.py](solve.py) returns a shortest solution through the requested budget **in the specified field**. It reports failure for budget one on this example. For a fixed field the search is exhaustive, with exponential worst-case work. [three.py](three.py) ignores the extension and root fields and decides the algebraic-closure question through cost three under [Descent §6](Descent.md#6-a-complete-test-for-three-columns-over-the-algebraic-closure).
* [field.py](field.py) uses a monic irreducible modulus in increasing degree order, defaulting to $X$ for a prime field. In the power basis, encode $\sum a_i\alpha^i$ by $\sum a_ip^i$ with digits from $0$ to $p-1$. Infinity is $-1$. The root is the image of the base generator in the extension. The checker verifies this root and tests irreducibility by trial division. This format is intended for small fields.
* Input pairs consist of a sign and five distinct points. A filling pair consists of a nonzero rational string and six distinct points. Deletion starts with a plus. In the partition, list the input occurrences first, then all six faces of each output in order. Each record gives the least pair of normalized tail coordinates across all permutations, then the orientation relative to that representative, or zero for an odd stabilizer. Apply the input sign or the negative of the rational output weight times the deletion sign separately.
* [verify.py](verify.py) reconstructs the orbits using affine interpolation after moving the pole to infinity. The search uses determinants. They share field arithmetic. Verification checks the input cycle, all signs, and the full rational residual on the union of rows. A positive certificate alone gives an upper bound. Minimality uses exhaustion or a separate lower bound.

To regenerate the [stored certificates](certificates.jsonl) elsewhere run `python -B ongoing/six-point/replay.py --output fresh.jsonl`. The output path must be new.

## Why the support search is exhaustive

To test one column against at least two occupied rows, choose two of them. They must come from distinct faces of the same six-tuple. Choose the common four points in the first pentad, enumerate their ordered identification in the second, and normalize a common triple. The two remaining points are now determined. Test the full boundary for proportionality. This avoids scanning a large field even on the [common-chart example](../../contributions/one-prime/chart.py).

For larger budgets, let $A$ be the selected columns and $z$ the target. Row reduction over $\mathbb Q$ gives a solution or a separating row vector $w$ with $wA=0$, $wz\ne0$. Some column in any completion must pair nontrivially with $w$. For each row in the support of $w$, append every possible sixth point to its fixed representative. Every column touching this row occurs up to scale, by moving that face to the representative. Keep one column per direction. Branch on the first eligible direction used in a completion, excluding earlier siblings only. A nonzero pairing guarantees independence from the selected columns. More than six uncovered target rows per remaining column is impossible. Iterating budgets in increasing order gives the minimum in the chosen field. New rows may cancel across columns and are retained throughout elimination.

## How the donor sources enter

The three default branches checked on 1 January matched the revisions already recorded in the root guide.

* [HMarcusWH/math · RegImage](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/RegImage) supplies the primitive model through the project's existing vendored modules. [Stable §3](Stable.md#3-why-the-two-witnesses-suffice) links the tensor and homology identities.
* [constantterm/gln · MarkedLine](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/ProPGrothendieckConjecture/MarkedLine/CrossRatios.lean#L21-L43) illustrates determinant normalization. The signed pairing proof and the finite characteristic splits are separate calculations.
* [HMarcusWH/zeta-23-lean · ResidueQuantization](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23/Step4Compression/Weighted/S2/ResidueQuantization.lean#L49-L69) separates exact integer multiplicity from analytic estimates. [Forest §2](Forest.md#2-count-only-diagrams-that-can-occur) uses an integer subset-sum argument across characteristics and credits Nelson's theorem. No result on zeta zeros enters the proof.

## General budget over the algebraic closure

[closure.py](closure.py) decides whether **some** filling within a given budget exists, using the mathematical arguments in [Descent](Descent.md) and [Forest §4](Forest.md#4-a-finite-extension-bound-for-exact-searches). A positive answer is an independently checked upper bound. The first field with a solution need not contain the shortest one. Test smaller budgets separately to certify minimality.

```sh
python -B ongoing/six-point/closure.py input.json 2 --degree-limit 2
```

The program applies the base search first. For a negative result it uses descent through cost two, the three-cone test at cost three and the verified subspace criterion for fields through 32. In other cases it can enumerate all extension degrees through the finite cutoff. One embedding in each degree suffices since the embeddings of a finite field differ by Frobenius and its powers extend to the larger finite field. Rational coefficients are unchanged. The cutoff is exponential in the budget and even a single field can be too large for enumeration. Use a degree limit for practical experiments. Without a limit the search attempts the full cutoff. Exit codes are 0 for a certificate, 3 for an exclusion under the written bounds and 2 for an inconclusive cutoff or argument error. An interrupted or failed computation gives no exclusion.
