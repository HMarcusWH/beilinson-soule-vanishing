# Verification records

Read the evidence for the revision you are using. The [reproduction guide](../REPRODUCING.md) gives the current commands. The [handover](../HANDOVER.md) states the mathematical limitations.

| Record | What it covers |
| --- | --- |
| [Repository checkpoint](2027-01-02/README.md) | Rebuilds, independent replays, current verification scope and pending checks |
| [January extension](2027-01-01-transport/README.md) | 646 extension files, 3,379 named theorems, five exports, exact examples, RE2 checks, source comparisons and four manuscripts |
| [Initial six-point audit](2027-01-01/README.md) | The first 82 files and 395 theorems, included in the later extension |
| [Arithmetic enlargement](2026-12-30-enlargement/README.md) | Two quaternionic examples, nine Hecke calculations and the separate seven-column construction |
| [December snapshot and follow-ups](2026-12-30/README.md) | Independent clone tests, 56 relations, binary pencils, the three-place and five-bridge follow-ups |
| [Original foundation](../foundation/checks/summary-checks.txt) | Historical campaigns and [named theorem list](../foundation/checks/theorems.tsv) in the source snapshot |

## How to read an audit

1. **Find the statement.** The [module map](../ongoing/six-point/MODULES.md) groups the files by topic. The [theorem table](2027-01-01-transport/theorems.tsv) includes the source line, batch and printed axiom dependencies. Read the hypotheses in the linked Lean file.
2. **Check the recorded evidence.** Compare [source digests](2027-01-01-transport/sources.sha256), [axiom reports](2027-01-01-transport/axioms.txt) and the [joint log](2027-01-01-transport/lean.log) using `python -IB tools/transport_index.py`. This step reads existing evidence.
3. **Recheck the proofs.** The [fresh audit](../REPRODUCING.md#january-proof-extension) compiles the modules, exports the dependency closures and runs Nanoda and Lean paranoid. Shared dependencies appear in several exports. Counts across releases and independent projects overlap.
4. **Check finite examples separately.** The [Python and RE2 instructions](../REPRODUCING.md) cover calculations and deliberate failures. A successful example only establishes its stated finite scope.

The formal target is the project's stable primitive model. The geometric arguments and comparison with Quillen $K$-theory have separate proof obligations. The [provenance record](../PROVENANCE.md) explains what is preserved and which sources were imported.
