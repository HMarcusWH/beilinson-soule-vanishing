# Reproducing the research

[Offline checks](#start-with-a-clean-checkout) · [Lean](#lean) · [RE2 and sources](#re2-and-the-three-source-repositories) · [Arithmetic examples](#finite-enlargement-and-one-extra-prime) · [Early packets](#early-contributions) · [Bridge packets](#three-places-and-five-bridges) · [Foundation](#the-original-research-checks) · [Papers](#papers-and-historical-records)

## Start with a clean checkout

Use a Git checkout and Python 3.12. Start each section at the repository root unless a directory change is shown. Keep Python assertions enabled. These commands work offline with the standard library.

```sh
python -IB tools/check.py
python -IB tools/check.py --six-point --replay --enlargement
python -IB tools/replay_contributions.py
```

| Check | What success means |
| --- | --- |
| Default | The frozen inputs, manuscript files, Lake catalogue, local links and recorded theorem and reference indexes agree. No compiler is started. |
| `--six-point` | The finite support, group chain, specialization, local and word tests have run, including negative controls. |
| `--replay` | The 56-relation proof and binary pencil example have been checked. |
| `--enlargement` | The quaternionic and one-prime packets, seven-column programs and Hecke computations have been checked. |
| `replay_contributions.py` | The three-place and five-bridge packets agree with the earlier inputs and their saved results. |

The options to `check.py` can be run separately. Each replay checks the original snapshot again at the end. A successful command ends with `PASS`. See [the tool index](tools/README.md) for individual scripts and [verification records](checks/README.md) for the scope of each run.

### What the default check reads

The [snapshot](tools/snapshot.sha256) identifies 5,537 files. The checker recomputes the member digest of each of the 29 extracted archives, checks the embedded checksum manifests, compares every PDF reading copy with its archived original and verifies the four PDF and TeX pairs in the [January catalogue](papers/january.csv). It checks local Markdown destinations and headings with exact case. The [companion guide](projects/README.md#archived-companion-links) explains how to follow references from the preserved excerpts.

The [supplementary manifest](tools/january-inputs.sha256) covers the five January inputs and the vector figure for the bounded-rank paper. Run `python -IB -m unittest discover -s tools/tests -v` for the [regression controls](tools/tests/test_audit.py), including the documented field-of-order-25 example and deliberate errors in temporary copies.

The `sha256` field in [bundles.json](tools/bundles.json) records the original ZIP. The `members` digest covers the sorted lines consisting of SHA-256, two spaces, member path and LF, after removing any enclosing RE2 directory. Git holds the extracted members. The original ZIP compression and timestamps are unnecessary for replay.

## Quick checks of the January results

```sh
python -IB tools/transport_index.py
python -IB tools/transport_sources.py
python -IB ongoing/six-point/transport/words/words.py
python -IB ongoing/six-point/transport/jets/contact.py
python -IB ongoing/six-point/transport/trilogarithm/differential.py
```

The [index checker](tools/transport_index.py) verifies the byte digests of the extension sources, import order, named theorem list, permitted axiom reports and export partition against the [recorded run](checks/2027-01-01-transport/). It runs in the default check. It reads the stored logs without starting either kernel checker. The second command checks the [pinned source references](checks/2027-01-01-transport/donors.tsv) without network access. To validate their contents against local Git objects see the [four-checkout replay](checks/2027-01-01-transport/README.md#pinned-source-passages). The other three commands use rational arithmetic and the checked-in certificates. The word test includes the rank-five sign twist, long flags, rank-eight comparison and the failure to preserve trace in degree one.

The `--six-point` option redoes the 243 polynomial systems, two-row tests, support profiles, 31 signed certificates and degree-four bar checks. It also checks the panel families, the four control circuits, 103 projector systems, stationary interpolation, the independent equation test, the matched-matrix examples, the trilogarithm differential, singular specializations, [local lifting and cost controls](ongoing/six-point/transport/jets/) and [word diagram fillings](ongoing/six-point/transport/words/). See [Six-point support](ongoing/six-point/README.md) for the search interface.

The `--replay` option checks exact projectivities and closed coefficients, the input recovered from the original pentads, both short counterexamples, five deliberately damaged inputs, the word decoder, both certificate generators and the binary pencil example.

## Lean

### January proof extension

Use Elan, Git, Python 3.12 and the [pinned Lean 4.35.0 toolchain](projects/lean-k-theory/lean-toolchain). Check that `leanexport`, `nanoda_bin` and `leanchecker-paranoid` are available inside the Lake environment. Downloading dependencies requires a network connection or a populated cache. The Mathlib cache command is optional. The audit builds the project and direct Mathlib imports itself.

```sh
cd projects/lean-k-theory
lake exe cache get
cd ../..
python -IB ongoing/six-point/audit.py --reports ../six-point-run
python -IB tools/transport_index.py --reports ../six-point-run
```

Use a **new directory** for each proof run. Paths are relative to the directory you run the command from. The first Python command builds every extension file from source in a fresh temporary directory. It treats warnings as errors, checks the printed axiom names, imports the files together and passes disjoint name lists to [the exporter](ongoing/finite-enlargement/lean/check_enlargement.py). Nanoda and Lean paranoid read each export. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The second command compares the generated evidence with the published index.

| Saved file | What to inspect |
| --- | --- |
| `lean.log` | All 646 completed modules and the five export batches. Expect `Checked all 3379 theorems across 5 exports` and `Joint audit complete`. |
| `axioms.txt` | One block per module, ordered by imports, with each named theorem and its axiom dependencies |
| `sources.sha256` | Exact source bytes used for each module, with repository-relative paths |

The 3,379 names split into 840, 850, 858, 828 and 3 to fit Windows command-line limits. Each closure can include shared declarations. The digest of an export can vary between runs. Read the [original record](checks/2027-01-01-transport/README.md) to compare the scope of the runs.

The default uses one compiler at a time. Add `--jobs 2` to compile independent modules concurrently if memory permits. Allow several hours for a clean run and space for Mathlib, compiled files and the largest temporary export. `--reports` is optional. Without it the script prints the reports and removes the temporary files. After an interrupted run, keep the partial log for diagnosis and choose a new directory before retrying.

For a quick lookup without Lean, use the [module map](ongoing/six-point/MODULES.md) or `python -IB tools/transport_index.py --find Jets.all_iff`. See [contributing](CONTRIBUTING.md#maintaining-the-january-extension) to stage new evidence.

### Other builds

There are [19 independent Lake roots](projects/README.md). Several use overlapping module names and different definitions. Keep each in its own directory. The [catalogue](tools/lean-projects.csv) names the build target, audit file and verifier. From the repository root, choose one of the following commands.

```sh
python -IB tools/lean_projects.py --list
python -IB tools/lean_projects.py --project finite-enlargement --exports
python -IB tools/lean_projects.py --project fifty-six --project binary-pencils
python -IB tools/lean_projects.py --all --exports
```

`--list` reads metadata. A project selection builds with Lake and checks any explicit entry-file axiom reports. `--exports` additionally runs Nanoda and Lean paranoid on proof exports. `--all` processes the roots in catalogue order. It may need substantial time and disk space if each project fetches its own Mathlib dependencies. The active extension requires the separate [joint audit](#january-proof-extension).

Most roots use their packaged verifier. Three use the packaged compiler inventory and batching functions with the shared exporter. These are `foundation`, `lean-incidence` and `lean-k-theory`. The runner explicitly passes each proof closure to `leanchecker-paranoid --from-export`. The original scripts also offer an unscoped replay that can require substantially more memory. The two incidence projects keep `BSCountermodel` in a separate export because it has incompatible definitions. For `structural-replay`, the runner builds `Research`, compiles `TransferAudit.lean` and uses the shared exporter on the 47 named queries. For `structural-replay-ii`, it builds `SourceAudit` and the full `OAI` library. Nine supplied OAI modules lie outside the imports of `SourceAudit`. Those nine receive a compiler check in that root. The proof export is for the 67 named queries.

To follow a small package by hand, start in the [enlargement project](ongoing/finite-enlargement/README.md).

```sh
cd ongoing/finite-enlargement/lean
lake exe cache get
lake build EnlargementAudit
lake env lean EnlargementAudit.lean
python -IB check_enlargement.py ../../../../enlargement-export
```

The last command leaves a large temporary export in the chosen directory. Compare the [21 statements](ongoing/finite-enlargement/statements.txt) with the [original audit](ongoing/finite-enlargement/audit.log). The [56-relation project](projects/fifty-six/README.md) has its own [statements](projects/fifty-six/statements.txt). Start again at the repository root.

```sh
cd projects/fifty-six/lean
lake exe cache get
lake build IncidenceAudit
lake env lean IncidenceAudit.lean
python -IB check_incidence.py ../scratch
```

The [foundation](foundation/README.md), [pencil test](ongoing/binary-pencils/README.md) and [stable weights model](projects/lean-k-theory/README.md) have distinct entry points. A successful build establishes the Lean statements as written, with their parameters, hypotheses and models. External comparisons and the Python computations require separate checks.

### Standalone Lean files

Ten files lie outside both the Lake builds and the extension. Use Elan with Lean 4.35.0 and 4.37.1 installed, and a checkout of [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c). Replace the path with that checkout.

```sh
python -IB tools/lean_projects.py --standalone ../Riemann-Encabulator-2
```

The command compiles three original panel files with Lean 4.35.0. It uses Lean 4.37.1 for the [reduction](contributions/re2/Reduction.lean), [transfer](contributions/transfer/Transfer.lean) and five [obstruction inputs](foundation/checks/bs-obstruction/). The required Boardman imports compile into a temporary directory. This is a compiler check. The joint extension and independent Lake exports have separate scopes.

## Finite enlargement and one extra prime

The `--enlargement` option checks the archived and standalone PDF pairs, the supplied [finite-enlargement replay](contributions/finite-enlargement/README.md) and [one-prime replay](contributions/one-prime/README.md), the seven-word generator, the independent signed identities and lower bounds, the marked corner and rank checks, and the [Hecke operators](tools/verify_hecke.py). It then rechecks the snapshot. See the [run record](checks/2026-12-30-enlargement/README.md).

For quick independent checks after `python -IB tools/check.py`, use

```sh
python -IB ongoing/finite-enlargement/verify_seven.py
python -IB tools/verify_hecke.py
```

The operator check uses [quotient.py](contributions/one-prime/quotient.py) for the action on marked cells. It sums all $q+1$ neighbours at the new place, compares the action on the basis with the stored matrix and checks the preimages in cell and basis coordinates. It recomputes the determinant of $(q+1)I-T$, the first zero layers, crossings and every primitive difference. A modified matrix must fail even when the primitive is unchanged. The separate quotient replay verifies both faces with stabilizer weights and checks rank and orbit deletion.

### Regeneration

For fresh basis and certificate generation use Python 3.12 and SymPy 1.14.0. On Windows replace `.venv-followup/bin/python` with `.venv-followup\Scripts\python.exe`.

```sh
python -m venv .venv-followup
.venv-followup/bin/python -m pip install sympy==1.14.0
.venv-followup/bin/python -IB contributions/finite-enlargement/run.py --rebuild
.venv-followup/bin/python -IB contributions/one-prime/run.py --full
```

The first replay uses temporary files. The second regenerates all nine JSON documents in memory. Both compare to the original files. The following optional expansion uses only the standard library. Use a fresh destination outside the repository. It creates about 160 MB of JSON and may require several GB of RAM. The [compact programs](ongoing/finite-enlargement/Seven-columns.md) suffice for checking the column identities.

```sh
python -IB ongoing/finite-enlargement/expand.py --out ../seven-output
```

For the additional source comparisons the parent directory must contain Git clones named `zeta-23-lean`, `math` and `gln` with the referenced commits. These checks use the local Git objects and compare file and line-range hashes. The BSD passages are checked against the pinned copy under `math`. See the [record of upstream objects](contributions/one-prime/github-blobs.json).

```sh
python -IB contributions/finite-enlargement/source_check.py /path/to/parent
python -IB contributions/one-prime/source_check.py /path/to/parent
```

## Early contributions

The [packet index](contributions/README.md) connects the supplied notes to their replays. Use Python 3.12 with SymPy 1.14.0. The [portable runner](tools/replay_early.py) checks the source snapshot first, then copies the programs and required inputs into fresh temporary directories. Choose one or more packets with `--project` or run all four with `--all`.

```sh
python -m venv .venv-followup
.venv-followup/bin/python -m pip install sympy==1.14.0
.venv-followup/bin/python -IB tools/replay_early.py --project structural --project loop
.venv-followup/bin/python -IB tools/replay_early.py --project transfer
.venv-followup/bin/python -IB tools/replay_early.py --project termination
```

On Windows use `.venv-followup\Scripts\python.exe`. The transfer replay includes the axiom log from Lean 4.37.1 through Elan. The termination replay uses a C++20 compiler and checks that changing one group weight produces a nonzero residue. The default compiler is `g++`. Set `CXX` or pass `--cxx` with the path to `g++` or `clang++` with the C++ standard library headers and runtime available. The runner compares CSV files byte for byte and converts CRLF to LF when comparing newly generated text, JSON and TSV files. The original Unix drivers and their inputs are preserved.

For the other two early packets, run

```sh
python -IB contributions/higher-incidence/run.py --variants
python -IB contributions/re2/anchor.py
python -IB contributions/re2/seam.py
python -IB contributions/re2/descent.py
```

The [higher-incidence driver](contributions/higher-incidence/run.py) regenerates the 57-word correction and checks the four gluing offsets. See the [later 56-word construction](projects/fifty-six/README.md) for the improvement. The three brief scripts test the elementary examples. For the linear certificates, finite receipts and two composed proofs follow the [original RE2 kit](contributions/re2/README.md) with its own [pinned revision](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/f90f802c2f7c275b2c979cc412bfe827d7e65563). The full review uses `ENCABULATOR_LEAN` set to the absolute path of the Lean 4.37.1 compiler.

For the optional source checks in `structural`, `termination`, `loop` and `higher-incidence`, run `python -IB check_sources.py /path/to/parent` **inside each packet directory**. The parent must contain the three Git clones named `zeta-23-lean`, `math` and `gln` with the pinned revisions available locally.

## Three places and five bridges

[The additional driver](tools/replay_contributions.py) verifies both supplied manifests, compares all 15 bridge inputs and the source table to [the earlier packet](projects/fifty-six/), runs the graph and formal slab tests, checks the earlier loop packet and regenerates the five-bridge correction in a temporary directory. It compares the result byte for byte, decodes the changed words and runs the five corruption tests on the revised construction. The default uses the standard library. The loop packet check compares names and logs, without invoking Lean.

For full regeneration use Python 3.12 with assertions enabled in a separate environment. On Windows use the corresponding executable under `.venv-followup\Scripts`.

```sh
python -m venv .venv-followup
.venv-followup/bin/python -m pip install numpy==2.3.5 sympy==1.14.0
.venv-followup/bin/python -IB tools/replay_contributions.py --full
```

The full run includes the 27,472,200 ordered deletions, the row-16 recovery, the original nine-bridge program, the five-bridge program and the shorter spelling of the original correction. To run just the bridge part add `--bridges-only`. The original inputs and expected files are never edited. For the Windows full replay the driver specifies LF in the text-mode JSON writer in a temporary copy. This avoids CRLF differences in byte comparisons. It leaves the mathematical calculations and expected digests intact.

For the optional source and RE2 checks use the pinned checkouts in [provenance](PROVENANCE.md). The three source arguments below are local Git working directories. The companion dependencies must be available to the Python interpreter running the last command.

```sh
python -IB projects/loop-gluing/verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
python -IB projects/fifty-six/verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
python -X utf8 -B contributions/three-place/check_packet.py projects/loop-gluing --engine path/to/RE2
```

See the [three-place methods](contributions/three-place/README.md), [five-bridge methods](contributions/five-bridges/README.md) and [record of checks](checks/2026-12-30/README.md). The graph solver requires orbit data. Formal examples do not decide equivalence under an arbitrary arithmetic group.

## The original research checks

For the foundation use the versions in [the pinned requirements](tools/requirements-foundation.txt). Create a separate environment. On Windows replace `.venv/bin/python` with `.venv\Scripts\python.exe`.

```sh
python -m venv .venv
.venv/bin/python -m pip install -r tools/requirements-foundation.txt
.venv/bin/python -IB tools/check.py --foundation
git diff --exit-code
```

The last Python command runs the four foundation audits, exhaustive enumeration and the plan checks in [foundation/source](foundation/source/). It includes a tracked Markdown link check, so run from a Git clone. See [the original workflow](foundation/source/.github/workflows/research.yml) and [the historical check list](foundation/checks/summary-checks.txt) for the detailed commands. The nested workflow is part of the source snapshot. It does not register a workflow at the repository root.

### Foundation evidence and campaign regressions

The registry replay uses the [original RE2 checker tree at d6bd63f7](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/d6bd63f748196c6728807f4a00d954a2ed86b5ff). Set `ENGINE` to the **absolute** path of that checkout. With the foundation environment active, run

```sh
cd foundation/source
python -IB tests/audit_evidence.py --engine "$ENGINE" --python-only --require-recheck
python -IB tests/test_evidence.py "$ENGINE"
python -IB tests/test_campaign2.py
python -IB tests/test_campaign3.py
```

The last command runs additional polynomial cycle regressions when `Singular` is on `PATH`. Its output states whether those ran. These are separate from `tools/check.py --foundation`. The [archived workflow](foundation/source/.github/workflows/research.yml) lists 43 further `roadmap` commands for the same checkout. In those commands replace `--engine engine` with `--engine "$ENGINE"` and retain the five `--full` flags. The `four_patterns.py --full` step invokes `g++` with C++17 support. Run them in a scratch copy to keep generated files separate. Return to the repository root for the following sections.

## RE2 and the three source repositories

For January use [RE2 Alpha 15](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/516c0ddca8cbd3c64a26b61930420b1e7869f54f). The [run record](checks/2027-01-01-transport/README.md#python-312-and-re2) contains the native build command and all eight script invocations, including independent verification and deliberate errors. The [source map](ongoing/six-point/transport/Sources.md) links to the specific math, gln and zeta passages consulted. The [amplification packet](ongoing/six-point/transport/amplification/) records the earlier checker checksum discrepancy and its replay separately.

The 56-relation and three-place certificates use [RE2 alpha.12 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c). Follow its instructions for the Python companion dependencies. Older packets specify their own revisions. For the 56-relation proof, from the root run the following with the actual paths to the four checkouts.

```sh
cd projects/fifty-six
python -IB verify_sources.py /path/to/zeta-23-lean /path/to/math /path/to/gln
python -IB ranks.py --engine /path/to/RE2 --out proofs --replay
python -IB verify_files.py
```

The source audit requires the commits pinned in [references.csv](projects/fifty-six/references.csv) to be present in the local Git clones. It reads them without checking out different branches. The RE2 replay checks 15 certificates with altered-input controls. The exact group-ring identity has its own check in [check56.py](projects/fifty-six/check56.py). See [the project guide](projects/fifty-six/README.md) for native regeneration.

## Papers and historical records

The optional [PDF check](tools/check_papers.py) needs the Git commits cited by the January papers. A shallow clone may omit them. In a separate environment, run

```sh
python -m venv .venv-papers
.venv-papers/bin/python -m pip install pypdf==6.21.4 fonttools==4.60.1
.venv-papers/bin/python -IB tools/check_papers.py
```

On Windows use `.venv-papers\Scripts\python.exe`. The check inventories all 102 tracked PDFs and opens each distinct file, including figures and supplied inputs. It checks for page content and local file links. For the January papers it also checks the catalogue page counts, unresolved reference markers and 101 distinct links to pinned Git blobs. Visual review of mathematical typesetting and independent review of the arguments remain separate.

### Building the manuscripts

To rebuild and compare **all 35** catalogued manuscripts, install [Tectonic](https://tectonic-typesetting.github.io/) and Poppler's `pdftoppm` on `PATH`, set up the fonts described below and extend the same environment.

```sh
.venv-papers/bin/python -m pip install reportlab==4.4.9
.venv-papers/bin/python -IB tools/check_papers.py --rebuild
```

This optional command typesets each paper in a new temporary directory and compares page counts. It renders each pair with the longest edge set to 920 pixels and reports how many match exactly. For different renders it compares extracted body text page by page after normalizing Unicode, whitespace and end-of-line hyphenation within words. It separates the four overlaid headers and checks their numbering. A text match leaves the mathematical notation and layout for visual review.

To work on a single title, use a **scratch copy of the source directory**. Copy the whole directory so that TeX can find any subsidiary files. For most titles run `tectonic --untrusted` followed by the TeX filename in the [reading guide](papers/README.md). Tectonic may need its TeX bundle on the first run. For example, from a copy of the [bounded-rank source directory](ongoing/six-point/transport/paper/) run

```sh
tectonic --untrusted Bounded-rank-cycles.tex
```

| Manuscripts | Files and extra steps |
| --- | --- |
| [Bounded-rank cycles](ongoing/six-point/transport/paper/) | Include the [vector figure](ongoing/six-point/transport/paper/corner.pdf) beside the TeX file. |
| [Quartic fillings](papers/Quartic-fillings.pdf) | In a copy of [mixed-paper](foundation/source/roadmap/mixed-paper/), install `reportlab==4.4.9` in a Python environment, run `python -IB draw_path.py` to create `path.pdf`, then `tectonic --untrusted main.tex`. The separate TeX inputs are required. |
| [Three places](contributions/three-place/), [Five bridges](contributions/five-bridges/), [Finite enlargement](contributions/finite-enlargement/), [One prime](contributions/one-prime/) | Use XeLaTeX or Tectonic with Latin Modern Roman and Latin Modern Sans available by family name. Compile the listed source for the body. The supplied PDFs have a separate running header and page number. |

If `fontspec` cannot find Latin Modern, check that the OpenType fonts from the [Latin Modern package](https://ctan.org/pkg/lm) are visible to your TeX engine. For Tectonic with Fontconfig, a private `fonts.conf` pointing to the font directory and a writable cache can be selected with `FONTCONFIG_FILE`. The TeX bundle alone may only resolve fonts by filename.

The [finite-enlargement](contributions/finite-enlargement/finish.py) and [one-prime](contributions/one-prime/finish.py) packets include optional header scripts that read `paper.pdf` and use PyMuPDF and ReportLab. The three-place and five-bridge packets supply the typeset bodies and finished PDFs. Expect differences in metadata, font rendering and line breaks between engines. Use the original PDFs for digest checks. Keep generated files outside the preserved tree.

For new calculations, record the command, dependencies, exact input, output and a failing control in a new directory. The repository uses byte-preserving Git attributes because even a line-ending conversion changes stored checksums.
