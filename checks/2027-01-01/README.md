# Six-point and stable primitive checks

1 January 2027 · Base revision `4faa6c6002895ad6aec7c4adcccb6ef2390dbceb`

Run from the root with Python 3.12. The finite computations use the standard library.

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

The cache command is optional. The audit builds WeightProof and the direct mathlib imports, compiles all 54 extension files in dependency order in a temporary directory, compares theorem names with the queries, exports all 265 together and runs the existing [Nanoda and paranoid checks](../../ongoing/finite-enlargement/lean/check_enlargement.py). The [Lean log](lean.log) reports 40,282 declarations and 265 named endpoints. Only `propext`, `Quot.sound` and `Classical.choice` are permitted. Declaration counts and the export digest describe this run. They are not portability requirements.

The 249 statements on [uniform growth](../../ongoing/six-point/Growth.md) include [WitnessRange.log_seventeen](../../ongoing/six-point/WitnessRange.lean), which is unconditional at total rational support at most 17 for all tested weights. The [circuit guide](../../ongoing/six-point/Circuits.md) explains the two proofs at $(3,9,1)$, the equality case at $(4,12,1)$ and the arbitrary-support hypotheses. [Survivors.log_outside](../../ongoing/six-point/Survivors.lean) gives the growing range. The unrestricted logarithmic implications take either `Remaining` or `ClosedRemaining` as a hypothesis. [Equivalence.uniform_iff_closed](../../ongoing/six-point/Equivalence.lean) needs no stability assumption. The comparison with stable primitive vanishing in the same file uses `Comparison`.

The four [descent statements](../../ongoing/six-point/Descent.lean) take the frame and projected-row data as parameters. The four [counting statements](../../ongoing/six-point/Patterns.lean) concern polynomial patterns with potentially different witness fields. The eight [stable statements](../../ongoing/six-point/Tensor.lean) refer to the project's actual primitive model. No export contains a proof of the universal vanishing proposition. See [the scope table](../../ongoing/six-point/README.md) for the external arguments.
