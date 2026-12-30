# Structural transfer replay

30 December 2026. Start with **Structural-transfers.md**. This archive tests a particular family of projective configurations and several abstract transfer statements. It contains no claim of general Beilinson–Soulé vanishing.

## Source checks

The 44 rows of references.csv record immutable Git revisions and SHA-256 digests of the full files and of the indicated line ranges. The latter use UTF-8, LF line separators and no final newline. With local Git clones on hand, run

```text
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

This reads the named revisions using Git. It does not modify any clone or fetch anything. The name counts in the note describe the search that identified these files. Rechecking the excerpts requires only Git and the Python standard library.

## Reconstruct the projective lifts

Use a checkout of HMarcusWH/Riemann-Encabulator-2 at 9f10857a158088fe0bf6ec92f1fdf58dbdb9749c with its companion Python dependencies available. The tested interpreter was Python 3.12. From this directory run

```text
python -X utf8 -IB secant_blocks.py --engine path/to/RE2 --out proofs --replay
python -X utf8 -IB support.py
```

The first command rebuilds the exact matrices, replays the 49 original requests using the Python checker, tests 49 one-sign changes and reconstructs 268 signed lifts. It compares all certificates and the explicit witness file with the supplied bytes. The second command constructs the 54 labels from the formulas in the note and verifies that the two additional cubic representatives are independent modulo the secant targets and the cubic boundaries. To regenerate certificates separately, choose a fresh directory and use

```text
python -X utf8 -IB secant_blocks.py --engine path/to/RE2 --native path/to/encabulator-mcp-native --out fresh
```

The original 24 labels are indexed from 0. Infinity and zero have indices 0 and 1, the numbers 1 and −1 have indices 2 and 3, and 2 and 1/2 have indices 4 and 5. The remaining labels occur in reciprocal pairs. For each of x, y and u, use r, r+1 and −r, each followed immediately by its inverse. Each label in proofs/lifts.data is a numerator and denominator with sparse coefficients. Exponent i+64j represents x^i y^j with j in {0,1}. Each signed chain row contains the sorted label indices followed by the coefficient. The field twice_lift stores a lift with boundary twice the cycle. This clears the universal factor of two. The 12 such corrections are enough in addition to the original simultaneous boundaries. The full reduction matrix and its certificate are in proofs/lift.json.

## Lean

The lean directory is a source project for Lean 4.35.0 with mathlib pinned. It contains the base stable primitive modules including the 16 unchanged OAI files, the Apache license, and four new modules under Research. The base modules are included to keep the project independent of other archives. From the lean directory run

```text
lake exe cache get
lake build Research
lake env lean TransferAudit.lean
```

The four new modules were compiled individually in the shared project. The final command reports the dependencies on axioms of all 47 new theorems. Compare against lean.log. RelativeImages covers the algebra of specialization, rank descent and simultaneous conjugation. Local, Shear and Grade cover the locally finite chain correction, one rectangular shear, and arbitrary finite filtrations. No formalization of the entire cubic computation or the final comparison with Quillen K-theory is claimed.

Finally use `python -X utf8 -IB verify_files.py` from the directory of this README to check the archive contents. SHA256SUMS covers all files except itself.
