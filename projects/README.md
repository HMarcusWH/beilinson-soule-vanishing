# Lean and computational projects

The 19 projects are independent Lake roots. Some carry the same module names and different snapshots. Use a single root at a time. Each links to its own statement, dependencies and check commands. The number in the last column counts explicit axiom queries in the named audit file. Repeated statements occur in several projects. These numbers must not be added as a count of distinct results.

[Machine-readable list](../tools/lean-projects.csv) · [Reading guide](../papers/README.md) · [Reproduction guide](../REPRODUCING.md)

[Source coverage](#source-coverage) · [January extension](#january-extension) · [Project table](#independent-lake-roots) · [Archived companion links](#archived-companion-links) · [Computational packages](#computation-only-packages)

## Source coverage

The repository has **1,256 Lean files**. This count includes intentional copies. The same paths within different projects can refer to distinct definitions.

| Files | Location and scope | How to check |
| ---: | --- | --- |
| 600 | 586 under the 19 Lake roots, plus 14 imported campaign files outside those directories | [Build the roots](../REPRODUCING.md#other-builds) |
| 646 | [January extension](../ongoing/six-point/MODULES.md) using the existing WeightProof root | [Joint audit](../REPRODUCING.md#january-proof-extension) |
| 10 | Two supplied proofs and eight historical generated Lean inputs | [Standalone compiler checks](../REPRODUCING.md#standalone-lean-files) |

The two incidence projects share 180 byte-identical Lean sources, including seven campaign files in each copy. In [structural-replay-ii](structural-replay-ii/README.md), the build also selects the `OAI` library. Nine of its modules are outside the import graph of `SourceAudit` and match the corresponding [WeightProof inputs](lean-k-theory/OAI/) byte for byte. Their filenames and theorem counts overlap. A count of files or axiom queries cannot be used as a count of distinct results.

## January extension

Start at [the handover](../HANDOVER.md), [Lean entry points](../ongoing/six-point/README.md), [all modules by topic](../ongoing/six-point/MODULES.md) or [the theorem index](../checks/2027-01-01-transport/theorems.tsv). The [joint extension](../ongoing/six-point/audit.py) uses the existing WeightProof root. Its 3,379 indexed public theorems in 646 files were checked together in five batches. See [the audit procedure](../REPRODUCING.md#january-proof-extension) and [the run record](../checks/2027-01-01-transport/).

| Question | Lean entry |
| --- | --- |
| Which weight and rank must be tested? | [EdgeTests](../ongoing/six-point/EdgeTests.lean) |
| What if a filling can be lifted from a closed point? | [JetTest](../ongoing/six-point/JetTest.lean) and [IncidenceTest](../ongoing/six-point/IncidenceTest.lean) |
| Which comparison with stable primitives is formal? | [ConfigK](../ongoing/six-point/ConfigK.lean) on signed bases |
| How does specialization act on the differential kernel? | [TrilogLine](../ongoing/six-point/TrilogLine.lean) |
| Which pairs of word diagrams have fillings? | [WordFlag](../ongoing/six-point/WordFlag.lean) and [WordConjugacy](../ongoing/six-point/WordConjugacy.lean) |

## Independent Lake roots

From the repository root, `python -IB tools/lean_projects.py --list` checks the catalogue. To build one project use `python -IB tools/lean_projects.py --project fifty-six`. Add `--exports` to run both checkers. See [the build guide](../REPRODUCING.md#other-builds) before requesting all roots.

The foundation, lean-incidence and lean-k-theory use compiler inventories. Their entry files contain no explicit axiom queries. For structural-replay the library to build is `Research` and the entry file is `TransferAudit.lean`. The [runner](../tools/lean_projects.py) handles both cases.

| Project | Entry point | Axiom queries |
| --- | --- | ---: |
| [foundation](../foundation/README.md) | [BeilinsonSoule.lean](../foundation/source/lean/BeilinsonSoule.lean) | see guide |
| [lean-k-theory](lean-k-theory/README.md) | [WeightProof.lean](lean-k-theory/WeightProof.lean) | see guide |
| [cubic-bound](cubic-bound/README.md) | [CubicAudit.lean](cubic-bound/lean/CubicAudit.lean) | 67 |
| [fifty-six](fifty-six/README.md) | [IncidenceAudit.lean](fifty-six/lean/IncidenceAudit.lean) | 29 |
| [height-obstruction](height-obstruction/README.md) | [HeightAudit.lean](height-obstruction/lean/HeightAudit.lean) | 128 |
| [lean-incidence](lean-incidence/README.md) | [BeilinsonSoule.lean](lean-incidence/lean/BeilinsonSoule.lean) | see guide |
| [loop-gluing](loop-gluing/README.md) | [LoopAudit.lean](loop-gluing/lean/LoopAudit.lean) | 90 |
| [norm-one-symbols](norm-one-symbols/README.md) | [NormAudit.lean](norm-one-symbols/lean/NormAudit.lean) | 87 |
| [one-correspondence](one-correspondence/README.md) | [HeckeAudit.lean](one-correspondence/lean/HeckeAudit.lean) | 76 |
| [paired-configurations](paired-configurations/README.md) | [PentadAudit.lean](paired-configurations/lean/PentadAudit.lean) | 83 |
| [polynomial-flags](polynomial-flags/README.md) | [ProductAudit.lean](polynomial-flags/lean/ProductAudit.lean) | 46 |
| [six-tuples](six-tuples/README.md) | [SixAudit.lean](six-tuples/lean/SixAudit.lean) | 86 |
| [structural-replay](structural-replay/README.md) | [TransferAudit.lean](structural-replay/lean/TransferAudit.lean) | 47 |
| [structural-replay-ii](structural-replay-ii/README.md) | [SourceAudit.lean](structural-replay-ii/lean/SourceAudit.lean) | 67 |
| [structural-replay-iii](structural-replay-iii/README.md) | [GridAudit.lean](structural-replay-iii/lean/GridAudit.lean) | 101 |
| [symplectic-flags](symplectic-flags/README.md) | [StarAudit.lean](symplectic-flags/lean/StarAudit.lean) | 27 |
| [two-completions](two-completions/README.md) | [ExchangeAudit.lean](two-completions/lean/ExchangeAudit.lean) | 70 |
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

The standalone files supplied with the [RE2 brief](../contributions/re2/README.md) and [transfer map](../contributions/transfer/BS-Transfer-Map.md) use Lean 4.37.1. The [supplemental checks](../REPRODUCING.md#standalone-lean-files) cover both.

## Archived companion links

Several independent packages include verbatim excerpts of the foundation without the full surrounding directory. A relative link inside an excerpt may point to a file omitted from that package. Use the complete copies below to follow those links on GitHub.

| File in the package | Complete copy with working relative links |
| --- | --- |
| `companion/Comparison.md` | [Campaign 6 comparison](../foundation/source/campaign6/Comparison.md) |
| `companion/LOCAL-SYMBOLS.md` | [Local symbols](../foundation/source/roadmap/LOCAL-SYMBOLS.md) |
| `companion/TWO-POINTS.md` | [Two points](../foundation/source/roadmap/TWO-POINTS.md) |
| `loop-gluing/companion/TREES.md` | [Products of trees](../foundation/source/roadmap/TREES.md) |
| `exterior-relations/WEB-RIGIDITY.md` | [Web rigidity](../foundation/source/roadmap/WEB-RIGIDITY.md) |
| `lean-incidence/lean/README.md` | [Lean coverage guide](../foundation/source/lean/README.md) |

The [link audit](../tools/check_links.py) checks byte identity before using these locations. All 187 affected references in 23 excerpts resolve in their original context. The archived paths themselves are preserved for reproducibility.
