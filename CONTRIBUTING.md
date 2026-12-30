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

## Sources and reuse

Cite original authors and exact revisions. Include the applicable license and attribution for any source that is copied. Link to third-party papers. This collection retains licenses supplied with individual projects. The repository does not introduce a blanket license for the combined materials.
