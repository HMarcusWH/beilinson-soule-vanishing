# Beilinson–Soulé with RE2

This kit accompanies the 27-page brief. Begin with pages 19–23 for the constructive calculations. The source of the brief is in `brief.tex`. The inputs and scripts here test finite statements. The geometry on pages 20–23 and the comparison to motivic cohomology require mathematical review.

## Quick review

Check the archive integrity from the directory with this README. Use Python 3.12 without optimization. The first three mathematical scripts only use the standard library. The descent stress case is the largest of the three.

```bash
sha256sum -c SHA256SUMS
python -IB anchor.py
python -IB seam.py
python -IB descent.py
```

With the matching RE2 wheel installed, the next command uses the bundled evidence and disables the native producer. It checks 56 linear certificates and 32 finite receipts. The optional second command also recompiles both composed proofs using Lean 4.37.1.

```bash
python -IB review.py
python -IB review.py --lean
"$ENCABULATOR_LEAN" Reduction.lean
```

No source archive is required for those checks. To verify the original geometry generators separately, follow the regeneration instructions below. The matrices are the premises of the linear checks.

## Reproducing the environment

Use the [merged RE2 revision](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/f90f802c2f7c275b2c979cc412bfe827d7e65563) or its identical tree `a1d55d5d9df6c1ec203ea6ba86372a99016f2878`. The tested source checkout was `c5e55acc052a2ae784d5f9670467ea243c3a50bc`. The test used the full 0.10.0.dev0 wheel, Python 3.12.16 on Linux, SymPy 1.14.0, native release binaries and the official Lean 4.37.1 compiler. The earlier alpha.11 wheel does not cover this workflow.

The following commands assume a matching clean checkout and installed build prerequisites. Set the first two paths for the installation. Use a fresh virtual environment. The [build guide](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/f90f802c2f7c275b2c979cc412bfe827d7e65563/INTEGRATED-BUILD.md) describes the project dependencies.

```bash
export RE2_ROOT=/absolute/path/to/Riemann-Encabulator-2
export ENCABULATOR_LEAN=/absolute/path/to/lean-4.37.1-linux/bin/lean
export CARGO_TARGET_DIR="$PWD/re2-target"
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install "$RE2_ROOT[full]"
cargo build --manifest-path "$RE2_ROOT/companions/mcp/native/Cargo.toml" --bins --release --locked
export ENCABULATOR_NATIVE="$CARGO_TARGET_DIR/release/encabulator-mcp-native"
export ENCABULATOR_LINEAR="$CARGO_TARGET_DIR/release/encabulator-linear"
export SOLVER="$CARGO_TARGET_DIR/release/encabulator-solver"
```

## Full regeneration

Use the two original supplied ZIPs, `Research-source-and-certificates(6).zip` and `Lean-incidence(6).zip`, in the same input directory under their supplied names. Choose a new output directory. The script checks their SHA-256 values before running the relevant research scripts in temporary storage. It never writes to the original files. The full command also checks the matrices and compiled proofs generated in that run.

```bash
python -IB regenerate.py /absolute/path/to/inputs /absolute/path/to/new-results
```

The two code packages have separate Lean toolchains. The source archives record Lean and mathlib 4.35.0. Their existing check log is evidence from the authors. Regeneration compares both manifests and all 140 Lean source files, without attempting to rebuild the authors’ project. The compiled RE2 joins and `Reduction.lean` use the separate 4.37.1 compiler.

## Interpreting each file

| Script | Saved result under results/ | Scope |
|---|---|---|
| check_archive.py | archive.json | Manifest hashes, identical Lean sources, objectives and canonical evidence for 63 archived requests. Rejects a modified proof in each case. |
| anchor.py | anchor.json | Five-cube and periodic torus orientation, double deletion and residual accounting. The symbols use the stated five-term rewrites. |
| seam.py | seam.json | Checks the signed cap correction on two punctured tori and nonzero loop periods. The fixed-point reasoning is in the brief. |
| cube_solve.py | cube.json | The exact 1,600-row cube matrix, full primal, 479-column separator and an independent three-row witness. |
| descent.py | descent.json | Four simultaneous replacements with formal transported point names. Checks the full boundaries at every stage. |
| bridge.py | bridge.json | Signed 20-row cancellation on the elliptic example. The prohibited pure face cancels before any patch is admitted. |
| pentads.py | pentads.json | Rank proofs for two original atlases, their two-move control, and two overlapping extensions. Requires the extracted research source directory as its argument. |
| relative.py | relative.json | Reads pentads.json to verify the root, whole and fresh ranks. The raw first ten switches are the overlap. |
| web.py | web.json | Independent exact Taylor reconstruction from Exterior §9. Generates 20 rank proofs and two extension decisions. |
| pages.py | pages.json | 28 integral block cases, 28 altered bit rejections, four page transports and two composed reviews. The rational chart derivation remains a separate input. |
| Reduction.lean | lean.txt | The five-list deletion identity, the paired elliptic bypass signs, the conditional residual accounting, the abstract attachment implication and the numerical rank gate. No field geometry or general vanishing is asserted. |
| review.py | review.txt | Producer-disabled replay of the retained operands and certificates. Use the optional Lean flag for the composed receipts. |

The logs `mixed.txt` and `reflect.txt` come from the supplied source scripts. The hash list `results/inputs.sha256` names the ten original inputs. A second regeneration on the same host reproduced all ten JSON outputs byte for byte. All the source code needed to regenerate the extra experiments is included here except for the two original archives, the external toolchains and RE2 itself.

## Reading a failed test

An inconsistent result means that the specified finite columns cannot meet the specified target. An uncovered case, failed chart precondition, or resource refusal must stay unresolved. Keep the two kinds of negative outcomes separate. For geometric use, additionally verify rationality, the symbols on each intersection, all signs and the comparison with the desired homology.

The draft PDF can be rebuilt with Tectonic, e.g. `tectonic --untrusted brief.tex`, with Lato, IBM Plex Sans and DejaVu Sans Mono installed. Font and TeX versions may affect line breaks.

