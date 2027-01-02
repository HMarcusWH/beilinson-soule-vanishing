# Contributing to the proof

Start with the [open questions](HANDOVER.md), the [reproduction guide](REPRODUCING.md) and the [project index](projects/README.md).

## Proposing a result

* Give the field, coefficients, weight, degree, model and all comparison hypotheses. State whether the conclusion holds for a particular input, a class of inputs, or all inputs.
* Separate a written proof from an exact finite verification and a Lean theorem. When a result is conditional, identify each condition and where it is used.
* For a finite certificate, include a small independent checker, the input, generation instructions, an expected output and a deliberate failure. Keep the unprojected equations and use rational arithmetic where exactness matters.
* For Lean, identify the root, toolchain, theorem name and statement. Include the build command and inspect axiom dependencies. State what is supplied as a parameter. Do not equate an interface for a comparison theorem with a proof of that comparison.
* Keep failed approaches that rule out an actual implication. A counterexample to a proposed repair on a restricted matrix has a different scope from a nonzero motivic class.

## Layout for new work

Use a focused branch and a new subdirectory under `ongoing/` for an investigation. Link any new paper to its TeX source and evidence. The [snapshot checksums](tools/snapshot.sha256) and [input packages](tools/bundles.json) preserve the starting materials. Add a dated successor for a correction or new replay and explain what changed. Run `python -IB tools/check.py --replay` and the checks for whichever project the change concerns.

The [historic instructions](foundation/source/AGENTS.md), [claim records](foundation/source/claims.json) and nested workflow pertain to the source snapshot. Work extending a foundation claim should also follow its reporting and reproducibility conventions. The aggregate repository has its own handover and maps. Avoid centralizing the Lake files under one namespace without checking duplicate modules and version pinning.

## Maintaining the January extension

1. Put new modules in [ongoing/six-point](ongoing/six-point/). Give each file one namespace. Declare named theorems at the start of a line and include the corresponding `#print axioms` queries in declaration order. List each module after its imports in [audit.py](ongoing/six-point/audit.py) and update `ENDPOINTS`. For a new topic, give its first module and guide in [transport_index.py](tools/transport_index.py).
2. Run the [joint proof audit](REPRODUCING.md#january-proof-extension). Choose a fresh directory outside the repository. The following commands stage the reports, theorem table and module map together. The checked-in files remain intact.

```sh
python -IB ongoing/six-point/audit.py --reports ../candidate-audit
python -IB tools/transport_index.py --reports ../candidate-audit --write
```

3. Read the log through the final batch and check the axiom reports. Check source hashes, theorem names, line numbers and export coverage. Review the differences against the [previous evidence](checks/2027-01-01-transport/). A recheck of unchanged sources should also pass `python -IB tools/transport_index.py --reports ../candidate-audit`.
4. For a new proof release, preserve the earlier evidence. Put the reviewed `lean.log`, `axioms.txt`, `sources.sha256` and `theorems.tsv` together under a dated directory in `checks/`. Publish `MODULES.md` under `ongoing/six-point/`. Update the record path and links in the index tool, the [verification directory](checks/README.md) and the guides. Remove machine-specific paths from public logs. Never update source hashes to make an older proof log appear current.
5. For a navigation-only change to the topic map, `python -IB tools/transport_index.py --write` derives both indexes using the existing evidence and requires the recorded source hashes to match. Review the diff, then run `python -IB tools/check.py --six-point`. The structural check by itself cannot establish that a log came from a particular compiler invocation.
6. Refresh the [handover](HANDOVER.md), [proof map](JANUARY.md) and examples, including deliberate failures. When revising a manuscript, pin its source links to commits containing the declarations. Update the PDF and TeX digests and page count in the [January catalogue](papers/january.csv) after checking the rendered pages.

## Maintaining the guides

Link a new guide from an existing page so that readers can reach it from the root. Use exact filename case and stable headings. For a qualified theorem or definition, link its name to the declaration line in the Lean file. The link checker reports stale labels and line numbers. Run `python -IB tools/check.py` and `python -IB -m unittest discover -s tools/tests -v` from a clean checkout. For a paper revision, add the [PDF check](REPRODUCING.md#papers-and-historical-records). For a new Lake root, update [the project table](projects/README.md) and [the catalogue](tools/lean-projects.csv) together. The current roots share one toolchain and dependency set. Document any deliberate change to that convention and the matching check.

## Sources and reuse

Cite original authors and exact revisions. Include the applicable license and attribution for any source that is copied. Link to third-party papers. This collection retains licenses supplied with individual projects. The repository does not introduce a blanket license for the combined materials.
