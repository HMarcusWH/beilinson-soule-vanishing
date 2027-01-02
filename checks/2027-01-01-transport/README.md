# January verification record

1–2 January 2027 · Built on [PR 1](https://github.com/HMarcusWH/beilinson-soule-vanishing/commit/dc235c8cbb22c42e3461cd88c4626012b677ba47).

[Current handover](../../HANDOVER.md) · [January proof map](../../JANUARY.md) · [Module map](../../ongoing/six-point/MODULES.md) · [Theorem index](theorems.tsv) · [Source digests](sources.sha256)

## Lean 4.35.0

From the repository root with the [pinned Lean toolchain and external checkers](../../projects/lean-k-theory/README.md) available, run

```sh
python -IB ongoing/six-point/audit.py --reports ../six-point-run
python -IB tools/transport_index.py --reports ../six-point-run
```

Use a fresh output directory. The second command compares the new reports with the published evidence. See [the procedure](../../REPRODUCING.md#january-proof-extension) for options.

The [original joint run](lean.log) covered 646 extension modules and 3,379 named theorems, including the 395 from PR 1. The operating system limits command-line length, so the joint module was exported in five disjoint batches of theorem names. Nanoda checked 42,613, 38,262, 39,507, 45,657 and 7,210 declarations respectively, including shared dependencies across batches. Lean paranoid accepted all five exports. See the [axiom reports](axioms.txt). The export digests describe this run only.

For the recorded run a local driver used a populated Lake cache and verified byte identity for the vendored project's Lean sources. It compiled the extension with warnings as errors, tracked source digests and dependency times and invoked the repository export routine inside Lake's environment. The 104-module pass built from scratch, followed by 542 more modules and fresh exports of the joint module. The documented audit builds in a temporary directory. Neither procedure verifies the external comparison with Quillen K-theory or the finite Python computations.

Use `python -IB tools/transport_index.py` for a quick consistency check of the stored records. It compares all extension source digests, declared theorem names, axiom queries, the [per-module report](axioms.txt) and the [export partitions](lean.log). The only reported dependencies on axioms are drawn from `propext`, `Classical.choice` and `Quot.sound`. The table lists the 3,379 public theorem declarations selected by the audit. Lean also compiles 369 private theorems. A private helper can occur in an exported dependency closure without being selected as a separate endpoint. To check the actual proofs use `audit.py` above.

### What the audit includes

The [word extension](../../ongoing/six-point/WordCone.lean) and [boundary](../../ongoing/six-point/WordBoundary.lean) treat separate faces over arbitrary fields. The [smaller construction](../../ongoing/six-point/WordSwitch.lean) uses at most one pair per arrow. [Shared flags](../../ongoing/six-point/WordFlag.lean) and [compatible conjugacies](../../ongoing/six-point/WordConjugacy.lean) give sufficient hypotheses. These 17 modules add 83 named theorems. The passage to the exact category of all finite-dimensional representations, the identification with characters and simplicial normalization in the [paper](../../ongoing/six-point/transport/words/) are outside the audit.

The [finite-index bounds](../../ongoing/six-point/HornGrowth.lean), [coefficient descent](../../ongoing/six-point/CoefficientDescend.lean) and [primitive lift](../../ongoing/six-point/SheetSigned.lean) cover the stated subgroups. The arithmetic assumption is explicit. The [subgroup lift](../../ongoing/six-point/HornSubgroup.lean) and [weaker group test](../../ongoing/six-point/HornRoutes.lean) include the finite-index and triangular cases. The [signed-basis comparison](../../ongoing/six-point/ConfigK.lean) and [two-list criterion](../../ongoing/six-point/HornCriterion.lean) are included. The [single-degree test](../../ongoing/six-point/EdgeTests.lean) is an equivalence with a remaining open condition. The [index pairing](../../ongoing/six-point/SlotIndex.lean) is a conditional evaluation formula. The [rank criterion](../../ongoing/six-point/SpreadRank.lean) leaves its right side open. [Virtual vanishing](../../ongoing/six-point/AnchorVirtual.lean) is a sufficient criterion. No claim is made that every remaining input meets it.

## Python 3.12 and RE2

```sh
python -IB tools/check.py --six-point
```

The [finite checks](finite.log) include the previous six-point suite, the panel enumeration, all four [control cases](../../ongoing/six-point/transport/Control.md), local and word tests and the theorem-index consistency check. The standard-library panel pass computes ranks with rational elimination and compares the stated ranks. To check the actual minor and kernel certificates, set `RE2` to a checkout of [Alpha 15 at 516c0dd](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/516c0ddca8cbd3c64a26b61930420b1e7869f54f), then run

```sh
cargo build --manifest-path "$RE2/companions/mcp/native/Cargo.toml" --locked --release --bin encabulator-linear --target-dir "$RE2/target"
LINEAR="$RE2/target/release/encabulator-linear"
CHECK="$RE2/verification/check_linear.py"
python -IB ongoing/six-point/transport/words/words.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/jets/contact.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/panels.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/interpolation.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/trilogarithm/differential.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/spectra.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/newton.py --native "$LINEAR" --checker "$CHECK"
python -IB ongoing/six-point/transport/check_control.py --native "$LINEAR" --checker "$CHECK"
```

Use the executable with the `.exe` suffix on Windows. The [panel log](panels.log) covers 34 regenerated certificates and 34 deliberate failures. There are 202 closed families among all 32,767 nonempty families of four-sets on six vertices. A triangulation of the real projective plane and its suspension test the distinction between no free ridges and nonzero rational top homology.

[Word functions](words.log) records eight native solves in the five-arrow example and eight rejected sign changes. The independent Python pass also checks 328 filtered switch sides for the longer flags, five irreducible deletions in rank five, all 20 two-step conditions in rank eight, the 256-dimensional cube and the rank-eight switch construction. The matrix-unit solves are distinct from the full-algebra rank tests. See [the proof map](../../ongoing/six-point/transport/words/).

The [projector log](newton.log) records 103 native solves of linear systems in degrees 4 through 10. The alternate exterior matrix uses coefficients of $(1+t)^m(t\,d/dt)^{k-1}(t/(1+t))$ for each weight $k$. A direct rational calculation agrees with each solve, and the independent checker rejects 103 sign changes. See the [recipe](../../ongoing/six-point/transport/Newton.md).

The [control log](control.log) gives two rank checks. Direct native generation on the full matrix exhausted the work budget. Instead the generator uses successful two-slot contractions to nominate a minor and supplies the kernel vector independently. RE2's Python checker verifies the complete 12,648 by 4,644 matrix with that minor. The native solver also solves the 336 by 15 system after the first contraction. A duplicate pivot is rejected.

Separately, [RE2's own Lean replay](RE2-lean.log) used Lean 4.37.1 on its projective support test. Its 23 results are independent of the extension count.

[Interpolation](interpolation.log) includes six exact solves on formal simplicial boundaries and six deliberate sign changes. The [amplification notes](../../ongoing/six-point/transport/amplification/) explain the original checksums, the independent row test and the limits of these computations.

[Short spectral witnesses](spectra.log) records four solves for matched lists in degrees 2, 4, 6 and 8. The verifier rejects four modified signs. See the [examples](../../ongoing/six-point/transport/Spectra.md) for what a transcendental eigenvalue can detect. The exact [coefficient criterion](../../ongoing/six-point/TraceIntegral.lean) and [remaining test](../../ongoing/six-point/HornAllRanks.lean) are Lean results.

[Trilogarithm differential](trilog.log) records the six native solutions in the rank-nine span of the twelve five-term columns. The checker rejected six altered signs. The separate standard-library tests included 5,000 specializations of rational functions, 375 of them with leading cancellation. The [Lean proof](../../ongoing/six-point/TrilogIdentity.lean) treats every place and the [specialization retraction](../../ongoing/six-point/TrilogLine.lean) treats every field.

[Local fillings](contact.log) records the split Jacobian on the elliptic arc and eleven degree-one systems. All twelve native solutions passed and the independent checker rejected twelve sign changes. The [replay](../../ongoing/six-point/transport/jets/contact.py) checks the correction through precision 32. The [local equivalence](../../ongoing/six-point/JetTest.lean) and [finite certificate](../../ongoing/six-point/IncidenceTest.lean) leave the existence of a suitable witness for every input open.

## Manuscripts

All four January papers have [PDF and TeX digests](../../papers/january.csv). The 88 pages were rendered for review. The 101 distinct in-repository blob links in those PDFs were checked against the pinned Git objects. After replacing the remaining branch links with immutable revisions, the 73 pages of the two affected papers had identical rendered pixels at a 920-pixel long edge. The checks concern the files and references. Independent review of the paper arguments remains necessary.

## Pinned source passages

[Sources.md](../../ongoing/six-point/transport/Sources.md) records the proof techniques and their limits. [donors.tsv](donors.tsv) binds each distinct reference to a Git blob and to the SHA-256 digest of the lines as stored, including line endings. There are 95 distinct references in 91 files from math, 98 in 89 files from gln, 85 in 64 files from zeta-23-lean, plus four complete RE2 files. The source check verified all 282 against Git objects. This verifies attribution and line ranges. The logical transfers still require their own proofs.

```sh
python -IB tools/transport_sources.py
python -IB tools/transport_sources.py --math ../math --gln ../gln --zeta ../zeta-23-lean --re2 ../Riemann-Encabulator-2
```

The first command compares the links to the recorded index. The second reads all four local Git object databases at the pinned revisions. It leaves branches and working trees untouched. Substitute the actual directories and ensure the cited Git blobs are available. For a reviewed change of sources, add `--write` to the second command to regenerate the index.

## Earlier material rechecked

The [foundation run](foundation.log) used the three Python packages pinned in [requirements-foundation.txt](../../tools/requirements-foundation.txt) and `python -IB tools/check.py --foundation`. It includes the claim and link audits, the exhaustive enumeration and the plan checks. The claim audit explicitly records unverified citations in the inherited arguments. A successful replay leaves those citations for review.

The [enlargement and earlier relation replay](historical.log) ran `python -IB tools/check.py --replay --enlargement`. It includes the 56-word correction, binary pencils, both quaternionic lattices and all nine Hecke calculations. The checker rejected each altered Hecke matrix.

The [three-place and five-bridge run](contributions.log) used `python -IB tools/replay_contributions.py` with its standard-library settings. It reproduced the correction byte for byte and rejected the five deliberate changes. The included check of earlier Lean names is a static consistency check. It is separate from the joint export above.
