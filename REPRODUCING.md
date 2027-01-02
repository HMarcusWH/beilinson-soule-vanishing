# Reproducing the research

## Start with a clean checkout

Use Git and Python 3.12. Run commands from the repository root unless a directory change is shown. All five commands use the standard library. Run them with assertions enabled. They check the preserved files, the arithmetic enlargements, the six-point and bar calculations, the original 56-word calculation and the three-place and five-bridge contributions, respectively.

```sh
python -IB tools/check.py
python -IB tools/check.py --enlargement
python -IB tools/check.py --six-point
python -IB tools/check.py --replay
python -IB tools/replay_contributions.py
```

The `--six-point` option redoes the 243 polynomial systems, two-row tests, support profiles, 31 signed certificates and degree-four bar checks. It also checks the panel families, the four control circuits, 103 projector systems, stationary interpolation, the independent equation test, the matched-matrix examples, the trilogarithm differential, singular specializations, [local lifting and cost controls](ongoing/six-point/transport/jets/) and [word diagram fillings](ongoing/six-point/transport/words/). See [Six-point support](ongoing/six-point/README.md) for the search interface. For the separate Lean checks, install the pinned dependencies in `projects/lean-k-theory` and run `python -IB ongoing/six-point/audit.py` from the repository root. The audit builds WeightProof and the direct mathlib imports of the 646 extension files, checks each file with warnings as errors, then exports all 3379 theorems for the independent checkers. This reuses that project without changing its sources. See the [run record](checks/2027-01-01-transport/README.md).

The checker verifies the frozen files against [the snapshot](tools/snapshot.sha256). It recomputes the digest of each of the 29 extracted archives, checks the embedded checksum manifests, compares every PDF reading copy with its archived original and checks the paths in the paper and Lean catalogues. It also checks the PDF and TeX digests in the [January catalogue](papers/january.csv) independently of the frozen set. The archive digest in [bundles.json](tools/bundles.json) called `sha256` records the original ZIP. The `members` digest covers the sorted lines consisting of SHA-256, two spaces, member path and LF, after removing any enclosing RE2 directory. Files in Git are extracted members. The original ZIP compression and timestamps are not required for replay.

The `--replay` option checks exact projectivities and closed coefficients, the input recovered from the original pentads, both short counterexamples, five deliberately damaged inputs, the word decoder, both certificate generators and the binary pencil example. It rechecks all snapshot hashes afterwards. It does not install dependencies, access the network, run Lean or verify the general conjecture.

## Quick checks of the January results

```sh
python -IB tools/transport_index.py
python -IB tools/transport_sources.py
python -IB ongoing/six-point/transport/words/words.py
python -IB ongoing/six-point/transport/jets/contact.py
python -IB ongoing/six-point/transport/trilogarithm/differential.py
```

The [index checker](tools/transport_index.py) verifies the byte digests of the extension sources, import order, named theorem list, permitted axiom reports and export partition against the [recorded run](checks/2027-01-01-transport/). It runs as part of `--six-point`. It reads the stored logs without starting either kernel checker. The second command checks the [pinned source references](checks/2027-01-01-transport/donors.tsv) without network access. To validate their contents against local Git objects see the [four-checkout replay](checks/2027-01-01-transport/README.md#pinned-source-passages). The other three commands use rational arithmetic and the checked-in certificates. The word test includes the rank-five sign twist, long flags, rank-eight comparison and the failure to preserve trace in degree one.

## Finite enlargement and one extra prime

The `--enlargement` option checks the archived and standalone PDF pairs, the supplied [finite-enlargement replay](contributions/finite-enlargement/README.md) and [one-prime replay](contributions/one-prime/README.md), the seven-word generator, the independent signed identities and lower bounds, the marked corner and rank checks, and the [Hecke operators](tools/verify_hecke.py). It then rechecks the snapshot. See the [run record](checks/2026-12-30-enlargement/README.md).

For quick independent checks after `python -IB tools/check.py`, use

```sh
python -IB ongoing/finite-enlargement/verify_seven.py
python -IB tools/verify_hecke.py
```

The operator check uses [quotient.py](contributions/one-prime/quotient.py) for the action on marked cells. It sums all $q+1$ neighbours at the new place, compares the action on the basis with the stored matrix and checks the preimages in cell and basis coordinates. It recomputes the determinant of $(q+1)I-T$, the first zero layers, crossings and every primitive difference. A modified matrix must fail even when the primitive is unchanged. The separate quotient replay verifies both faces with stabilizer weights and checks rank and orbit deletion.

### Regeneration

For fresh basis and certificate generation use Python 3.12 and SymPy 1.14.0. The Python interpreter under a Windows virtual environment is `.venv-followup\Scripts\python.exe`. A clean environment can be prepared with `python -m venv .venv-followup`.

```sh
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

## Lean

### January proof extension

Use Elan, Git, Python 3.12 and the toolchain pinned in [lean-toolchain](projects/lean-k-theory/lean-toolchain). Run from the repository root. The independent audit requires `leanexport`, `nanoda_bin` and `leanchecker-paranoid` in the Lake environment. The first dependency download needs network access or a populated cache.

```sh
cd projects/lean-k-theory
lake exe cache get
lake build WeightProof
cd ../..
python -IB ongoing/six-point/audit.py
```

The [audit driver](ongoing/six-point/audit.py) builds each extension file with warnings as errors in a temporary directory, imports all modules together and passes disjoint lists of names to the [export and checker routine](ongoing/finite-enlargement/lean/check_enlargement.py). The names are split to fit Windows command-line limits. Each exported closure can contain shared dependencies. Expect five batches and a final line `Checked all 3379 theorems across 5 exports`. The [published log](checks/2027-01-01-transport/lean.log) also records local build-driver messages. Compiler caches and exports are omitted from this repository. Leave sufficient disk space for the mathlib cache and the temporary exports.

For a new run, preserve the per-module axiom output as well as the batch summaries. The [contributor instructions](CONTRIBUTING.md) explain how the recorded index is refreshed. To locate a theorem without building, search the [tab-separated index](checks/2027-01-01-transport/theorems.tsv). Its line numbers refer to the sources in the same revision.

### Other builds

Pick a project in [the project index](projects/README.md). Each Lake root has a toolchain and a dependency file. The primary roots use Lean 4.35.0. With Elan, Git, Lake and the required network or cached dependencies available, the [enlargement audit](ongoing/finite-enlargement/README.md) builds as follows.

```sh
cd ongoing/finite-enlargement/lean
lake exe cache get
lake build EnlargementAudit
lake env lean EnlargementAudit.lean
```

From that same directory, `python -IB check_enlargement.py ../../../../enlargement-export` also checks the closed export with the three tools listed below. See the [21 statements](ongoing/finite-enlargement/statements.txt) and [results](ongoing/finite-enlargement/audit.log). The exported dependencies use only `propext`, `Classical.choice` and `Quot.sound` as permitted axioms. The earlier incidence audit is a separate build. Start again at the repository root.

```sh
cd projects/fifty-six/lean
lake exe cache get
lake build IncidenceAudit
lake env lean IncidenceAudit.lean
```

The [recorded theorem statements](projects/fifty-six/statements.txt) show each hypothesis. If `leanexport`, `nanoda_bin` and `leanchecker-paranoid` are available on the Lake path, the following command checks the closed export as well.

```sh
python -IB check_incidence.py ../scratch
```

Use the [foundation build instructions](foundation/README.md) for the larger project. The scripts for special topics and the [pencil test](ongoing/binary-pencils/README.md) have distinct entry points. The upstream model under `projects/lean-k-theory` uses its own [audit procedure](projects/lean-k-theory/README.md). A successful build establishes the Lean statements as written, with their parameters, hypotheses and models. It does not certify external comparisons or the Python computations automatically.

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

The [January manuscripts](papers/README.md#january-manuscripts) include their TeX sources. Run `tectonic --untrusted` with the corresponding source filename in a scratch copy of its directory, including the vector figure for the bounded-rank paper. The first run may download a TeX bundle. A local rebuild can vary in PDF metadata. The digest check uses the exact copies supplied by this repository. Kernel verification and the rational replays are independent of typesetting.

The [reading guide](papers/README.md) links to the correct TeX working directory for each manuscript. Run a TeX engine from that directory with the source file indicated in the guide, using a scratch copy when the PDF is kept beside its source. The snapshot uses byte-preserving Git attributes because even a line-ending conversion changes stored checksums. Retain the original evidence when repairing or extending a calculation. Record the command, dependencies, exact input, output and a failing control in a new directory.
