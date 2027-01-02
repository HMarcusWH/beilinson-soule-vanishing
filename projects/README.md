# Lean and computational projects

The 19 projects are independent Lake roots. Some carry the same module names and different snapshots. Use a single root at a time. Each links to its own statement, dependencies and check commands. The number in the last column counts explicit axiom queries in the named audit file. Repeated statements occur in several projects. These numbers must not be added as a count of distinct results.

[Machine-readable list](../tools/lean-projects.csv) · [Reading guide](../papers/README.md) · [Reproduction guide](../REPRODUCING.md)

## January extension

Start at [the handover](../HANDOVER.md), [Lean entry points](../ongoing/six-point/README.md) or [the theorem index](../checks/2027-01-01-transport/theorems.tsv). The [joint extension](../ongoing/six-point/audit.py) uses the existing WeightProof root. Its 3379 theorems in 646 files were checked together in five batches. See [the audit procedure](../REPRODUCING.md#january-proof-extension) and [the run record](../checks/2027-01-01-transport/).

| Question | Lean entry |
| --- | --- |
| Which weight and rank must be tested? | [EdgeTests](../ongoing/six-point/EdgeTests.lean) |
| What if a filling can be lifted from a closed point? | [JetTest](../ongoing/six-point/JetTest.lean) and [IncidenceTest](../ongoing/six-point/IncidenceTest.lean) |
| Which comparison with stable primitives is formal? | [ConfigK](../ongoing/six-point/ConfigK.lean) on signed bases |
| How does specialization act on the differential kernel? | [TrilogLine](../ongoing/six-point/TrilogLine.lean) |
| Which pairs of word diagrams have fillings? | [WordFlag](../ongoing/six-point/WordFlag.lean) and [WordConjugacy](../ongoing/six-point/WordConjugacy.lean) |

## Independent Lake roots

| Project | Entry point | Axiom queries |
| --- | --- | ---: |
| [foundation](../foundation/README.md) | [BeilinsonSoule.lean](../foundation/source/lean/BeilinsonSoule.lean) | see guide |
| [lean-k-theory](../projects/lean-k-theory/README.md) | [WeightProof.lean](../projects/lean-k-theory/WeightProof.lean) | see guide |
| [cubic-bound](../projects/cubic-bound/README.md) | [CubicAudit.lean](../projects/cubic-bound/lean/CubicAudit.lean) | 67 |
| [fifty-six](../projects/fifty-six/README.md) | [IncidenceAudit.lean](../projects/fifty-six/lean/IncidenceAudit.lean) | 29 |
| [height-obstruction](../projects/height-obstruction/README.md) | [HeightAudit.lean](../projects/height-obstruction/lean/HeightAudit.lean) | 128 |
| [lean-incidence](../projects/lean-incidence/README.md) | [BeilinsonSoule.lean](../projects/lean-incidence/lean/BeilinsonSoule.lean) | see guide |
| [loop-gluing](../projects/loop-gluing/README.md) | [LoopAudit.lean](../projects/loop-gluing/lean/LoopAudit.lean) | 90 |
| [norm-one-symbols](../projects/norm-one-symbols/README.md) | [NormAudit.lean](../projects/norm-one-symbols/lean/NormAudit.lean) | 87 |
| [one-correspondence](../projects/one-correspondence/README.md) | [HeckeAudit.lean](../projects/one-correspondence/lean/HeckeAudit.lean) | 76 |
| [paired-configurations](../projects/paired-configurations/README.md) | [PentadAudit.lean](../projects/paired-configurations/lean/PentadAudit.lean) | 83 |
| [polynomial-flags](../projects/polynomial-flags/README.md) | [ProductAudit.lean](../projects/polynomial-flags/lean/ProductAudit.lean) | 46 |
| [six-tuples](../projects/six-tuples/README.md) | [SixAudit.lean](../projects/six-tuples/lean/SixAudit.lean) | 86 |
| [structural-replay](../projects/structural-replay/README.md) | [TransferAudit.lean](../projects/structural-replay/lean/TransferAudit.lean) | 47 |
| [structural-replay-ii](../projects/structural-replay-ii/README.md) | [SourceAudit.lean](../projects/structural-replay-ii/lean/SourceAudit.lean) | 67 |
| [structural-replay-iii](../projects/structural-replay-iii/README.md) | [GridAudit.lean](../projects/structural-replay-iii/lean/GridAudit.lean) | 101 |
| [symplectic-flags](../projects/symplectic-flags/README.md) | [StarAudit.lean](../projects/symplectic-flags/lean/StarAudit.lean) | 27 |
| [two-completions](../projects/two-completions/README.md) | [ExchangeAudit.lean](../projects/two-completions/lean/ExchangeAudit.lean) | 70 |
| [binary-pencils](../ongoing/binary-pencils/README.md) | [PencilAudit.lean](../ongoing/binary-pencils/lean/PencilAudit.lean) | 41 |
| [finite-enlargement](../ongoing/finite-enlargement/README.md) | [EnlargementAudit.lean](../ongoing/finite-enlargement/lean/EnlargementAudit.lean) | 21 |

## Which entry should I use?

* For the latest arithmetic work, read the [21 statements](../ongoing/finite-enlargement/statements.txt) on marked energy, prisms, transfer, exactness and integral labels. The concrete lattice actions, the one-prime argument and the quantitative bound remain outside this Lean project.
* For the original campaigns and mixed lifts, start at [foundation/source](../foundation/source/README.md). The [standalone incidence release](lean-incidence/README.md) is a smaller snapshot. The full foundation includes additional files.
* For the rational all-fields statement, start at [WeightProof](lean-k-theory/README.md). The universal proposition is defined. The paper explains the external comparison with Quillen K-theory.
* For the exact relation bound, start at [Fifty-six](fifty-six/README.md) and continue to [Five bridges](../contributions/five-bridges/README.md). For the geometric route see [Loop gluing](loop-gluing/README.md) and [Three-place descent](../contributions/three-place/BS-Three-Place-Descent.md). The two follow-ups add written arguments and computational checks. Neither adds a Lake root.
* The [binary pencil project](../ongoing/binary-pencils/README.md) is a separate investigation of higher weights.

## Computation-only packages

* [Boundary certificate](boundary-certificate/README.md) checks the explicit ordered lift on 1,440 configurations.
* [Exterior relations](exterior-relations/README.md) contains exact search data and a paper.
* The three [structural transfer](../notes/Structural-transfers.md), [second pass](../notes/Structural-transfers-II.md) and [third pass](../notes/Structural-transfers-III.md) notes identify techniques and the hypotheses needed to apply them. Each has a corresponding Lean and replay package in the table.

The standalone Lean files supplied with the [RE2 brief](../contributions/re2/README.md) and [transfer map](../contributions/transfer/BS-Transfer-Map.md) use the instructions in those directories. They are outside the 19 Lake roots.
