# Supplied research and replays

These ten December packages record the original proposals and the subsequent extensions. The adjacent directories preserve the input files, scripts, citations, recorded results and controls. Each directory is an extraction of the corresponding supplied replay. The RE2 archive had an extra enclosing directory, which has been removed. See [the archive catalogue](../tools/bundles.json) for the original names and SHA-256 values.

| Supplied document | Replay | What it contributes |
| --- | --- | --- |
| [RE2 brief](RE2-Beilinson-Soule-Brief.pdf) | [RE2](re2/README.md) | The one-moving-variable reduction and the unpaired fixed faces |
| [Transfer map](BS-Transfer-Map.md) | [Transfer](transfer/BS-Transfer-Map.md) | Symbolic enlargement from 12 to 16 labels and marked lattice calculations |
| [Structural handoff](BS-Structural-Handoff.md) | [Structural](structural/README.md) | The nine-label repair, a failed family of affine lifts and nonlinear escapes |
| [Termination](BS-Termination.md) | [Termination](termination/README.md) | A terminating lift for the archived six-point boundary |
| [Loop fillings](BS-Loop-Fillings.md) | [Loop](loop/README.md) | Projective relations, infinite loop groups and the 192-pentad test |
| [Higher incidence](BS-Higher-Incidence.md) | [Higher incidence](higher-incidence/README.md) | A separating invariant and a short 57-relation repair |
| [Three places](BS-Three-Place-Descent.pdf) | [Three-place descent](three-place/README.md) | Forest and collision criteria, the cubical map and its kernel for the full outside stabilizer |
| [Five bridges](BS-Five-Bridges.pdf) | [Five bridges](five-bridges/README.md) | Five replacements at the minimum of 56 additions, virtually free transport groups and a Tor obstruction |
| [Finite enlargement](BS-Finite-Enlargement.pdf) | [Quaternionic lattices](finite-enlargement/README.md) | Prism and finite-cover arguments, two full-space checks and direct projective corrections |
| [One extra prime](BS-One-Prime.pdf) | [Split projective groups](one-prime/README.md) | A proposed one-prime theorem for global fields, nine noncompact examples, the commensurator obstruction and a quantitative test |

For the first six packets see [early replay instructions](../REPRODUCING.md#early-contributions), including the cross-platform runner and the original RE2 checker revision.

The [boundary certificate](../projects/boundary-certificate/README.md) and [loop paper](../papers/Loop-gluing.pdf) pursue the termination and loop arguments. The [56-relation proof](../projects/fifty-six/README.md) attains the unrestricted lower bound on the specified higher-incidence input. The 57-word minimum in its restricted class and the shorter practical solution remain useful.

For the next pair, start with the [longer three-place proof](three-place/BS-Three-Place-Descent.md) and [five-bridge source](five-bridges/paper.tex). Run the [joint replay](../REPRODUCING.md#three-places-and-five-bridges) to compare both against the earlier inputs. The general theorems are paper arguments awaiting formalization.

For the two enlargement packages run `python -IB tools/check.py --enlargement` from the repository root. Read the [current verification record](../checks/2026-12-30-enlargement/README.md) for scope and regeneration. The [seven-word programs and Lean companion](../ongoing/finite-enlargement/README.md) and [additional Hecke check](../tools/verify_hecke.py) are separate from the supplied inputs. The general growth estimate remains open.

## January inputs

The later [Frobenius and compression materials](../ongoing/six-point/transport/amplification/) and [curve proposal](../ongoing/six-point/transport/jets/Universal-exclusion.md) are stored with the work they inspired. See [the local fillings guide](../ongoing/six-point/transport/jets/), [provenance](../PROVENANCE.md#january-extension-and-inputs) and the [current handover](../HANDOVER.md) for the scope of the later results.

## Reading earlier claims

These are historical source documents. Estimates, open questions and recommendations refer to the stage at which each one was written. Consult the [current handover](../HANDOVER.md) for what changed. The scripts use their own imports and data files. Run them in their own directories. Some produce output beside their inputs, so use a separate working copy for regeneration. No complete Beilinson–Soulé proof is asserted.
