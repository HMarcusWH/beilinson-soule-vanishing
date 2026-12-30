# Provenance and attribution

This collection assembles a sequence of research drafts, exact calculations and formal developments. It is an independent repository. Upstream commit history is linked below. The full source snapshot is checked into this tree so earlier work can be studied without a dependency on a moving branch.

## Original research tree

The [upstream repository](https://github.com/HMarcusWH/beilinson-soule-encabulator) at [82de364c](https://github.com/HMarcusWH/beilinson-soule-encabulator/tree/82de364c52b31b5dee701f2e5e9312b6f3e7c33e) is the base. The extended source snapshot is [foundation/source](foundation/source/). The [patch](foundation/research.patch) records the changes and the [tree record](foundation/source-tree.txt) identifies both states. The Git tree identifier of the extended directory can be checked with

```sh
git rev-parse HEAD:foundation/source
```

The expected result is `8507ffecf562411c5c0383ee2fe365fef87a95e5`. It includes the original executable modes. The [Lean coverage guide](foundation/source/lean/README.md), [recorded checks](foundation/checks/summary-checks.txt) and [list of theorems](foundation/checks/theorems.tsv) give the verification scope.

## Extracted materials

[Archive metadata](tools/bundles.json) records the 27 input archives and their SHA-256 values. There are 5,417 extracted members. The [snapshot](tools/snapshot.sha256) additionally covers the reading PDFs, supplied notes, structural reviews and binary pencil materials. Deliberate overlaps keep the individual replay packages usable on their own. Identical PDFs in different directories are reading copies of the same draft.

Eight of the archives and their companion documents were supplied for this project. The [contribution index](contributions/README.md) records the progression. The supplied generator words and short solution underlie [the proof of the minimum](papers/Fifty-six.pdf). The independent verification distinguishes this input from the new group-ring calculation.

The follow-up packets add 61 archive files and four reading and contribution copies. Each separately supplied PDF has an additional embedded provenance record. Its bytes start with the entire archived PDF. Text and rendered pages matched for all 15 pages at the comparison resolution. The originals in [five-bridges](contributions/five-bridges/) and [three-place](contributions/three-place/) retain the SHA-256 digests in their supplied manifests. The [paper catalogue](papers/index.csv) points to the separately supplied copies in the contributions directory for these two reading copies. The [follow-up replay](tools/replay_contributions.py) checks the prefix relation, the input files and the reference table. All 5,409 previously recorded snapshot entries retain their original hashes.

The collection omits local development caches, downloaded toolchains, credentials, personal conversation records and unrelated or third-party literature PDFs. Technical documentation and research contributions are preserved. Citation links identify the external literature. No publication or endorsement by an external journal is implied.

## External dependencies

| Project | Revision or record | Use |
| --- | --- | --- |
| [zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81) | f2df1d93 | Rank arguments, finite certificates and verification |
| [math](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15) | 0364b3e0 | Stable homology model, group actions and relation chains |
| [gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) | 9924a353 | Coinvariants, filtrations and Fox derivatives |
| [RE2](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) | 9f10857a | Alpha.12 calculation and replay code for the recent packets |
| [RE2 release record](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/312cd70ce7b1c7e50c802fd6eb198ad41b45606b) | 312cd70c | Publication record and download information |

Earlier scripts may specify earlier revisions. Use each project's own metadata for its certificates. The original source includes its own [literature record](foundation/source/literature.md). The [source maps in the latest calculation](projects/fifty-six/README.md) show how the references were used.

The imported OAI Lean files retain their supplied Apache 2.0 licenses in [WeightProof](projects/lean-k-theory/LICENSE-OAI), [the first transfer package](projects/structural-replay/lean/LICENSE-OAI) and [the second transfer package](projects/structural-replay-ii/lean/LICENSE-OAI). The [WeightProof guide](projects/lean-k-theory/README.md) identifies adaptations and the upstream dependency closure. Keep those licenses and attribution with the files. This aggregate does not assign a new license to materials from different sources.
