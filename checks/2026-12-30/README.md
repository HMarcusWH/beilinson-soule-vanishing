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
