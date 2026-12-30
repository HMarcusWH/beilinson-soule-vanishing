# Verification record for 30 December 2026

These runs tested the [initial public snapshot](https://github.com/HMarcusWH/beilinson-soule-vanishing/commit/e245eb0ed57de25286b24f2e2710d8b71ff0aee7). The [reproduction guide](../../REPRODUCING.md) gives commands. The later [three-place note](../../ongoing/three-places/README.md) is exploratory and outside the scope of these runs.

| Run | Evidence | Scope |
| --- | --- | --- |
| Anonymous GitHub clone | [Replay transcript](anonymous-replay.log) | Snapshot, manifests, reading copies, project catalogue, 56-relation certificate, input comparison, negative controls and pencil example |
| Same clone, Lean | [IncidenceAudit](public-IncidenceAudit.log) | 29 named statements, 1,240 Lake jobs including dependencies |
| Same clone, Lean | [PencilAudit](public-PencilAudit.log) | 41 named statements, 1,701 Lake jobs including dependencies |
| Assembled repository | [Foundation checks](publication-foundation.log) | Claim audit, workspace, roadmap, links, enumeration and plan tests |

The anonymous checkout matched the published commit. The two Lake builds used cached packages at the nine pinned revisions through local path overrides. These tests rebuilt the project modules and audit roots. They did not test a fresh dependency download. The machine-specific path override is omitted. Each named statement has an axiom report in its log. The job counts include shared dependencies and should not be added as a theorem count.

The original claim audit reports several dependencies on unverified citations. These warnings remain in the transcript. A passing run establishes consistency of the tracked checks, leaving the cited mathematical inputs for review. The [foundation summary](../../foundation/checks/summary-checks.txt) documents its earlier build separately. There was no simultaneous rebuild of all 18 Lake projects in this clone.

## Follow-up packets

The two additional supplied archives and their standalone PDFs were integrated after the initial public check. These tests use the same Python 3.12 environment family. The links below point to independent local runs on the supplied data.

* [Joint replay](followup-replay.log) verified the two manifests, all 15 earlier bridge inputs, the reference table and the graph and slab tests. It regenerated the five-bridge correction with 9,118 triangle terms, checked 478 boundary equations and 480 transport rows and compared the regenerated correction byte for byte with the supplied one. The count of 57 digits describes the longest unreduced letter count.
* [Boundary replay](three-place-boundary.log) rechecked 69 loop-packet files, the 90 earlier theorem names and their logged axioms, 15 companion digests, 27,472,200 ordered deletions, failure controls and rational-function samples. This run checked the earlier Lean records statically.
* [Source verification](followup-sources.log) reran the verification scripts for the loop and 56-relation projects, in that order. Each script matched 24 pinned source ranges in 13 files. The [RE2 run](three-place-re2.log) replayed 26 loop certificates with negative controls.
* The [supplied full transcript](../../contributions/five-bridges/logs/full.txt) covers all variants. The original driver on Windows produced a byte mismatch in the pretty-printed results after the first variant. The [cross-platform driver](../../tools/replay_contributions.py) uses LF for that one temporary writer and retains all byte comparisons.

See the [reproduction guide](../../REPRODUCING.md). The general section, graph and collision arguments have no new Lean formalization in these packets.

## Verification of the expanded checkout

An anonymous fetch of [the expanded public commit](https://github.com/HMarcusWH/beilinson-soule-vanishing/commit/1b99f818f3f6c5d104236e73c95f0156cc33e92a) reproduced the [joint replay](followup-replay.log) line for line. The foundation tree remained `8507ffecf562411c5c0383ee2fe365fef87a95e5`. The expanded inventory covers 5,474 snapshot files, 27 archives containing 5,417 files, 47 inner manifests with 5,735 entries, 29 manuscript reading copies and 18 Lake roots. The original 5,409 snapshot hashes are unchanged.

The [five-bridge corruption tests](five-bridge-controls.log) ran on a temporary copy containing the five new spellings and the regenerated correction. The checker rejected alterations to a conjugator, a spelling, a cycle, a coefficient and a triangle. This extends the original nine-bridge controls.

The [regeneration log](bridge-regeneration.log) comes from `python -IB tools/replay_contributions.py --full --bridges-only`. The 182 lines between the driver's three preliminary checks and its final status match the [supplied transcript](../../contributions/five-bridges/logs/full.txt) after newline normalization. The generated JSON comparisons themselves use raw bytes. The separately run [boundary test](three-place-boundary.log) covers the companion portion of the full command.

| Variant | Changed bridges | Digits in longest raw letter count | Closed triangle terms |
| --- | ---: | ---: | ---: |
| Original | 9 | 3,625 | 9,438 |
| Five replacements | 5 | 57 | 9,118 |
| Shorter spelling of original | 9 | 61 | 9,438 |

These checks concern a specific finite input. The [handover](../../HANDOVER.md) separates the fixed-matrix, enlarged-matrix and geometric statements.
