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

1. Put new modules in [ongoing/six-point](ongoing/six-point/). Give each file one namespace, declare named theorems at the start of a line and include the corresponding `#print axioms` queries in declaration order. Add modules after their imports in [audit.py](ongoing/six-point/audit.py) and update its endpoint count.
2. Run the [joint proof audit](REPRODUCING.md#january-proof-extension). Preserve the per-module reports and batch summaries. Remove machine-specific paths from public logs. The recorded [axiom report](checks/2027-01-01-transport/axioms.txt) uses the filename on its own line followed by the printed reports in source order.
3. After the reviewed proof run, update the matching `lean.log` and `axioms.txt` together. Run `python -IB tools/transport_index.py --write` to derive the index and digests, then `python -IB tools/transport_index.py` to compare them. This indexing step cannot establish that a log came from a particular compiler invocation. Keep the actual audit evidence.
4. Update examples and deliberate failures, run `python -IB tools/check.py --six-point` and refresh the [handover](HANDOVER.md), [proof map](JANUARY.md) and [run record](checks/2027-01-01-transport/). If the paper depends on new declarations, point its source links at a commit containing them. When publishing a revised January manuscript, update its PDF and TeX digests and page count in [the January catalogue](papers/january.csv) after checking the rendered pages.

## Sources and reuse

Cite original authors and exact revisions. Include the applicable license and attribution for any source that is copied. Link to third-party papers. This collection retains licenses supplied with individual projects. The repository does not introduce a blanket license for the combined materials.
