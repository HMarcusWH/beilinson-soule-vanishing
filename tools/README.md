# Verification tools

Run commands from the **repository root** with Python 3.12 and assertions enabled. Start with `python -IB tools/check.py`. The default is offline and uses only the standard library. See [reproduction](../REPRODUCING.md) for environments, full regeneration and the separate Lean and RE2 prerequisites.

## Choose a check

| Command | Scope |
| --- | --- |
| `python -IB tools/check.py` | [Snapshot](snapshot.sha256), [archive members](bundles.json), both manuscript catalogues, all Lake roots, local guide links, recorded theorem and reference indexes |
| `python -IB tools/check.py --six-point` | Support searches, bar chains, panels, projectors, local lifts, specialization and word examples |
| `python -IB tools/check.py --replay --enlargement` | The 56-relation proof, binary pencils, both quaternionic examples, signed programs and nine Hecke cases |
| `python -IB tools/replay_early.py --project loop` | [Portable replays](../REPRODUCING.md#early-contributions) of the transfer, structural, termination and loop packets, with generated files isolated from the originals |
| `python -IB tools/replay_contributions.py` | Three-place and five-bridge packets. Use [the full mode](../REPRODUCING.md#three-places-and-five-bridges) to regenerate all variants. |
| `python -IB tools/check.py --foundation` | Original campaign audits and exhaustive enumeration using the [pinned environment](requirements-foundation.txt) and a Git checkout |
| `python -IB tools/lean_projects.py --list` | Display the [19 Lake roots](lean-projects.csv), directories and entry files without starting Lean |
| `python -IB tools/lean_projects.py --project fifty-six --exports` | Build a selected project and run the independent checkers on its proof export. See [other builds](../REPRODUCING.md#other-builds). |
| `python -IB tools/lean_projects.py --standalone ../RE2` | [Compiler checks](../REPRODUCING.md#standalone-lean-files) for ten supplemental inputs with the specified RE2 checkout |
| `python -IB tools/transport_index.py --find WordConjugacy` | Search the [joint index](../checks/2027-01-01-transport/theorems.tsv) by declaration or filename |
| `python -IB tools/transport_sources.py` | Check the pinned reference list. [Supply four local Git checkouts](../checks/2027-01-01-transport/README.md#pinned-source-passages) to verify blob and line digests. |

The [646-file extension](../ongoing/six-point/MODULES.md) uses its own [proof audit](../REPRODUCING.md#january-proof-extension). Running all 19 Lake projects covers their own entry points. Run both procedures for full coverage of these separate development trees.

## Optional PDF inspection

[check_papers.py](check_papers.py) opens every tracked PDF, checks the January page counts and resolves manuscript links against local Git objects. See the [dependencies and command](../REPRODUCING.md#papers-and-historical-records). Add [`--rebuild`](../REPRODUCING.md#building-the-manuscripts) to typeset all 35 manuscripts and compare them with the published copies. The default check verifies the [six supporting files](january-inputs.sha256) and the [January manuscript digests](../papers/january.csv) without third-party packages.

## Maintenance

* Run `python -IB -m unittest discover -s tools/tests -v` to exercise the [regression controls](tests/test_audit.py). Tests deliberately break temporary inputs and leave the repository files in place.
* [check_links.py](check_links.py) checks local Markdown destinations with their exact case, section anchors, source line ranges and reachability of maintained guides. In the [preserved excerpts](../projects/README.md#archived-companion-links), it can resolve missing paths against a byte-identical copy in the foundation. It makes no requests to external sites.
* [verify_hecke.py](verify_hecke.py) independently recomputes the operators and checks altered-matrix controls. It also runs under `--enlargement`.
* [transport_index.py](transport_index.py) derives the theorem table and topic map from the reports and Lean sources. Use [the contributor procedure](../CONTRIBUTING.md#maintaining-the-january-extension) before regenerating either.
* Preserve the [archive provenance](../PROVENANCE.md) when adding a successor. A new run belongs alongside earlier evidence.
