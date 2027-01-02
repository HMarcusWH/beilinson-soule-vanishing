# Support, loop groups and fixed-rank tests

1–2 January 2027 · Built on [PR 1](https://github.com/HMarcusWH/beilinson-soule-vanishing/commit/dc235c8cbb22c42e3461cd88c4626012b677ba47).

## Lean 4.35.0

From the repository root with the [pinned Lean toolchain and external checkers](../../projects/lean-k-theory/README.md) available, run

```sh
python -IB ongoing/six-point/audit.py
```

The [joint run](lean.log) covered 629 extension modules and 3296 named theorems, including the 395 from PR 1. The operating system limits command-line length, so the joint module was exported in four disjoint batches of theorem names. Nanoda checked 42,613, 38,262, 39,507 and 45,431 declarations respectively, including shared dependencies across batches. Lean paranoid accepted all four exports. See the [axiom reports](axioms.txt). The export digests describe this run only.

For this run a local driver used a populated Lake cache and verified byte identity for the vendored project's Lean sources. It compiled the extension with warnings as errors, tracked source digests and dependency times and invoked the repository export routine inside Lake's environment. The 104-module pass built from scratch, followed by 525 more modules and fresh exports of the joint module. The documented audit builds in a temporary directory. Neither procedure verifies the external comparison with Quillen K-theory or the finite Python computations.

The [finite-index bounds](../../ongoing/six-point/HornGrowth.lean), [coefficient descent](../../ongoing/six-point/CoefficientDescend.lean) and [primitive lift](../../ongoing/six-point/SheetSigned.lean) cover the stated subgroups. The arithmetic assumption is explicit. The [subgroup lift](../../ongoing/six-point/HornSubgroup.lean) and [weaker group test](../../ongoing/six-point/HornRoutes.lean) include the finite-index and triangular cases. The [signed-basis comparison](../../ongoing/six-point/ConfigK.lean) and [two-list criterion](../../ongoing/six-point/HornCriterion.lean) are included. The [single-degree test](../../ongoing/six-point/EdgeTests.lean) is an equivalence with a remaining open condition. The [index pairing](../../ongoing/six-point/SlotIndex.lean) is a conditional evaluation formula. The [rank criterion](../../ongoing/six-point/SpreadRank.lean) leaves its right side open. [Virtual vanishing](../../ongoing/six-point/AnchorVirtual.lean) is a sufficient criterion. No claim is made that every remaining input meets it.

## Python 3.12 and RE2

```sh
python -IB tools/check.py --six-point
```

The [finite checks](finite.log) include the previous six-point suite, the panel enumeration and all four [control cases](../../ongoing/six-point/transport/Control.md). The standard-library panel pass computes ranks with rational elimination and compares the stated ranks. To check the actual minor and kernel certificates, set `RE2` to a checkout of [Alpha 15 at 516c0dd](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/516c0ddca8cbd3c64a26b61930420b1e7869f54f), then run

```sh
cargo build --manifest-path "$RE2/companions/mcp/native/Cargo.toml" --locked --release --bin encabulator-linear --target-dir "$RE2/target"
LINEAR="$RE2/target/release/encabulator-linear"
CHECK="$RE2/verification/check_linear.py"
python -IB ongoing/six-point/transport/jets/contact.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/panels.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/interpolation.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/trilogarithm/differential.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/spectra.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/newton.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/check_control.py --native "$LINEAR" --checker "$CHECK"
```

Use the executable with the `.exe` suffix on Windows. The [panel log](panels.log) covers 34 regenerated certificates and 34 deliberate failures. There are 202 closed families among all 32,767 nonempty families of four-sets on six vertices. A triangulation of the real projective plane and its suspension test the distinction between no free ridges and nonzero rational top homology.

The [projector log](newton.log) records 103 native solves of linear systems in degrees 4 through 10. The alternate exterior matrix uses coefficients of $(1+t)^m(t\,d/dt)^{k-1}(t/(1+t))$ for each weight $k$. A direct rational calculation agrees with each solve, and the independent checker rejects 103 sign changes. See the [recipe](../../ongoing/six-point/transport/Newton.md).

The [control log](control.log) gives two rank checks. Direct native generation on the full matrix exhausted the work budget. Instead the generator uses successful two-slot contractions to nominate a minor and supplies the kernel vector independently. RE2's Python checker verifies the complete 12,648 by 4,644 matrix with that minor. The native solver also solves the 336 by 15 system after the first contraction. A duplicate pivot is rejected.

Separately, [RE2's own Lean replay](RE2-lean.log) used Lean 4.37.1 on its projective support test. Its 23 results are independent of the extension count.

[Interpolation](interpolation.log) includes six exact solves on formal simplicial boundaries and six deliberate sign changes. The [amplification notes](../../ongoing/six-point/transport/amplification/) explain the original checksums, the independent row test and the limits of these computations.

[Short spectral witnesses](spectra.log) records four solves for matched lists in degrees 2, 4, 6 and 8. The verifier rejects four modified signs. See the [examples](../../ongoing/six-point/transport/Spectra.md) for what a transcendental eigenvalue can detect. The exact [coefficient criterion](../../ongoing/six-point/TraceIntegral.lean) and [remaining test](../../ongoing/six-point/HornAllRanks.lean) are Lean results.

[Trilogarithm differential](trilog.log) records the six native solutions in the rank-nine span of the twelve five-term columns. The checker rejected six altered signs. The separate standard-library tests included 5,000 specializations of rational functions, 375 of them with leading cancellation. The [Lean proof](../../ongoing/six-point/TrilogIdentity.lean) treats every place and the [specialization retraction](../../ongoing/six-point/TrilogLine.lean) treats every field.

[Local fillings](contact.log) records the split Jacobian on the elliptic arc and eleven degree-one systems. All twelve native solutions passed and the independent checker rejected twelve sign changes. The [replay](../../ongoing/six-point/transport/jets/contact.py) checks the correction through precision 32. The [local equivalence](../../ongoing/six-point/JetTest.lean) and [finite certificate](../../ongoing/six-point/IncidenceTest.lean) leave the existence of a suitable witness for every input open.
