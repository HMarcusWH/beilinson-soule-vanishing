# Research directions

The [handover](../HANDOVER.md) gives the current open problems. The [January proof map](../JANUARY.md) connects the latest manuscripts to the formal statements. For the earlier projective and arithmetic work see the [background guide](../BACKGROUND.md).

## Stable homology and six-point support

Start in [six-point](six-point/README.md). The directory grew from a support calculation into the main Lean extension. It uses [WeightProof](../projects/lean-k-theory/README.md) as its Lake root. The [module map](six-point/MODULES.md) groups all 646 files and shows their imports.

| Question | Read | Check |
| --- | --- | --- |
| What would suffice for every weight? | [One degree per weight](six-point/transport/Degrees.md) | [EdgeTests.lean](six-point/EdgeTests.lean) |
| Can a single closed point detect a filling? | [Local fillings](six-point/transport/jets/) | [IncidenceTest.lean](six-point/IncidenceTest.lean) |
| What extends from coefficients to characters? | [Word functions](six-point/transport/words/) | [Flag](six-point/WordFlag.lean) and [conjugacy](six-point/WordConjugacy.lean) criteria |
| What happens under specialization? | [Trilogarithm](six-point/transport/trilogarithm/) | [TrilogLine.lean](six-point/TrilogLine.lean) |
| How can I try a specific input? | [Search one cycle](six-point/README.md#search-one-cycle) | [31 signed certificates](six-point/certificates.jsonl) |

## Earlier investigations

| Directory | Scope |
| --- | --- |
| [One prime](one-prime/README.md) | Review of the global-field argument and the quantitative problem for arbitrary fields |
| [Finite enlargement](finite-enlargement/README.md) | [Seven-column proof](finite-enlargement/Seven-columns.md), two exact signed programs and a separate Lean project |
| [Three places](three-places/README.md) | Review of the forest and collision criteria and the remaining graph kernel |
| [Binary pencils](binary-pencils/README.md) | Finite rank tests and a joint failure example, preserved in the original snapshot |

The [supplied packets](../contributions/README.md) contain the earlier inputs. Keep each package at its own Lake root. Use the [reproduction guide](../REPRODUCING.md) to choose between a calculation, a proof audit and a full regeneration.
