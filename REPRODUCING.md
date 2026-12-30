# Reproducing the research

## Start with a clean checkout

Use Git and Python 3.12. Run commands from the repository root unless a directory change is shown. The first command is read-only and requires only the standard library. The second runs the newest exact calculations and their controls.

```sh
python -IB tools/check.py
python -IB tools/check.py --replay
```

The checker verifies the frozen files against [the snapshot](tools/snapshot.sha256). It recomputes the digest of each of the 25 extracted archives, checks the embedded checksum manifests, compares every PDF reading copy with its archived original and checks the paths in both catalogues. The archive digest in [bundles.json](tools/bundles.json) called `sha256` records the original ZIP. The `members` digest covers the sorted lines consisting of SHA-256, two spaces, member path and LF, after removing any enclosing RE2 directory. Files in Git are extracted members. The original ZIP compression and timestamps are not required for replay.

The replay option checks exact projectivities and closed coefficients, the input recovered from the original pentads, both short counterexamples, five deliberately damaged inputs, the word decoder, both certificate generators and the binary pencil example. It rechecks all snapshot hashes afterwards. It does not install dependencies, access the network, run Lean or verify the general conjecture.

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

Pick a project in [the project index](projects/README.md). Each Lake root has a toolchain and a dependency file. The primary roots use Lean 4.35.0. With Elan, Git, Lake and the required network or cached dependencies available, the latest audit is built as follows.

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

The latest certificates use [RE2 alpha.12 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c). Follow its instructions for the Python companion dependencies. Older packets specify their own revisions. For the latest work, from the root run the following with the actual paths to the four checkouts.

```sh
cd projects/fifty-six
python -IB verify_sources.py /path/to/zeta-23-lean /path/to/math /path/to/gln
python -IB ranks.py --engine /path/to/RE2 --out proofs --replay
python -IB verify_files.py
```

The source audit requires the commits pinned in [references.csv](projects/fifty-six/references.csv) to be present in the local Git clones. It reads them without checking out different branches. The RE2 replay checks 15 certificates with altered-input controls. The exact group-ring identity has its own check in [check56.py](projects/fifty-six/check56.py). See [the project guide](projects/fifty-six/README.md) for native regeneration.

## Papers and historical records

The [reading guide](papers/README.md) links to the correct TeX working directory for each manuscript. Run a TeX engine from that directory with the source file indicated in the guide, using a scratch copy when the PDF is kept beside its source. The snapshot uses byte-preserving Git attributes because even a line-ending conversion changes stored checksums. Retain the original evidence when repairing or extending a calculation. Record the command, dependencies, exact input, output and a failing control in a new directory.
