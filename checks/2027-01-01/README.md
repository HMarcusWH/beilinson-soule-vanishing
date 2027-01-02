# Six-point and stable primitive checks

1 January 2027 · Base revision `4faa6c6002895ad6aec7c4adcccb6ef2390dbceb`

**Historical record for [PR 1](https://github.com/HMarcusWH/beilinson-soule-vanishing/commit/dc235c8cbb22c42e3461cd88c4626012b677ba47).** To reproduce the 82-file scope, run the commands below from that revision in a separate checkout with Python 3.12. The current [extension audit](../2027-01-01-transport/README.md) includes these files and checks 646 modules. See the [current reproduction guide](../../REPRODUCING.md#january-proof-extension).

```sh
python -IB tools/check.py --six-point
python -IB tools/check.py --replay --enlargement
```

[Finite replay](finite.log) records the short-cycle computations, the two-row identities, all 18 prime powers through 32, the separate example over 41, the [31 signed certificates](../../ongoing/six-point/certificates.jsonl), the common-chart example, the degree-four bar example and negative controls. Each profile line gives the field order, number of nonzero pentad rows and first input lengths reaching successive support costs. [Descent](../../ongoing/six-point/Descent.md) gives the proof needed to pass from the base dictionaries to minima over the algebraic closure.

For the Lean audit use the pinned dependencies of [lean-k-theory](../../projects/lean-k-theory/README.md). In an installation with the Lean 4.35.0 tools available, run

```sh
(cd projects/lean-k-theory && lake exe cache get)
python -IB ongoing/six-point/audit.py
```

The first 82 files in the current index have 403 theorems. All 395 original theorem names and axiom lists remain, and [eight alternation lemmas](../../ongoing/six-point/Degenerate.lean#L285-L359) were added in the same file. The two counts refer to different revisions.

The cache command is optional. The PR 1 audit builds WeightProof and the direct mathlib imports, compiles all 82 extension files in dependency order in a temporary directory, compares theorem names with the queries, exports all 395 together and runs the existing [Nanoda and paranoid checks](../../ongoing/finite-enlargement/lean/check_enlargement.py). The [Lean log](lean.log) reports 41,428 declarations and 395 named endpoints. Only `propext`, `Quot.sound` and `Classical.choice` are permitted. Declaration counts and the export digest describe this run. They are not portability requirements.

[Survivors.log_twenty_one](../../ongoing/six-point/Survivors.lean#L253) gives the logarithmic estimate through total rational support 21 at every tested weight. [The circuit proofs](../../ongoing/six-point/Circuits.md) include an eight-term filling at $(4,13,1)$ and the two-term exterior argument. The [full stable equivalences](../../ongoing/six-point/Full.md) include [StableBounds.finite_iff](../../ongoing/six-point/StableBounds.lean#L189) and [FullCircuits.all_iff](../../ongoing/six-point/FullCircuits.lean#L175). Neither assumes homology stability. The unrestricted filling assertions on their right sides remain open.

The four [descent statements](../../ongoing/six-point/Descent.lean) take the frame and projected-row data as parameters. The four [counting statements](../../ongoing/six-point/Patterns.lean) concern polynomial patterns with potentially different witness fields. The eight [stable statements](../../ongoing/six-point/Tensor.lean) refer to the project's actual primitive model. No export contains a proof of the universal vanishing proposition. See [the scope table](../../ongoing/six-point/README.md) for the external arguments.
