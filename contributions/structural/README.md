# Beilinson–Soulé structural replay

Start with **BS-Structural-Handoff.md**. Sections 2–3a address the six remaining positions. Sections 4 and 6–8 cover higher degrees, Adams projection and the formal comparison. **Sources.md** is the annotated repository map. **sources.csv** records immutable paths, line ranges, Git blob IDs and passage digests. The ZIP does not contain copies of the donor repositories.

## Reproduce

Tested with Python 3.12 and SymPy 1.14.0 on Linux. Use a standard Python environment with the pinned dependency. Keep assertions enabled.

```bash
python -m pip install -r requirements.txt
python run.py
```

The runner uses a fresh temporary directory. It compares nine program logs and all four generated CSVs with the included results. It makes no network calls. To check a single negative certificate with just the Python standard library, run `python verify_frames.py` from this folder. This uses the two included tables and does not import the generating program. To regenerate all of the data, use the full runner.

To check the 41 selected passages independently, use the following command with a parent folder containing Git repositories named zeta-23-lean, math and gln. The pinned revisions in sources.csv must exist in the object stores. The working trees may be at other revisions.

```bash
python check_sources.py /path/to/parent
```

## Handoff for the next session

1. Read the proof of the relative repair and verify the convention for the nine edges against the live code. Both cubic patterns on six vertices are supported. If the convention is different, check it before applying this code.
2. Run `python verify_frames.py`. Use the 150 orbit totals as a regression test for any claim about affine interpolation. In particular do not search only over more signed copies of the same affine columns.
3. Run `python escape.py`. Take a private row and generate a nonlinear correction with a prescribed endpoint fiber. Retain every new row. The open problem is to close the enlarged support or prove the universal dual functional statement.
4. For the actual current chains, use `solve.solve(start, moves, nine)`. It returns an exact solution or a separator for that finite list. Reapply the map to the returned chain and verify both sub-sums and the ordered endpoint. A separator is useful for choosing new moves. It does not show the class survives arbitrary enlargement.
5. For the all-weight route use `projectors.block(d)` and `projectors.project(R,q)`. The first list starts with one copy. The second starts with the first exterior power, includes the determinant coefficient, and omits the exterior power of order zero. Drop the determinant contribution in stable homology only under the degree and primitive hypotheses in the note.

### File guide

| Program | Role |
|---|---|
| paired.py | Generate the six-deletion two-permutation test. The omitted scalar normalization is common to all terms. |
| residual.py | Keep rational functions as products of normalized linear factors, and check specialization against the endpoint formulas. |
| obstructions.py | Test the initial 540 distinct columns, before expanding the frames. |
| allframes.py | Enumerate the 150 orbits and the 720 orderings up to two harmless within-pair swaps. |
| verify_frames.py | Visit all 108,000 orderings explicitly, invert the coordinate change, and check all 13,500 private rows by root divisors. |
| escape.py | Generate the move of Section 3a over the rationals. Accepts two distinct labels with equal endpoint and a finite forbidden set of nonzero rational residues. |
| replay.py | Check the symbolic identities, both graph repairs and the six-deletion solve with an enlargement. |
| solve.py | Exact small-system solver over rational functions with rational coefficients. The row dictionaries are sparse. The final SymPy solve is dense, so use the direct private-row checker for the large example. |
| projectors.py | Check the scalar block and Adams identities and the binary-slot box counts. |
| check_sources.py | Verify pinned passages in local Git object stores. |

### Data conventions

- **paired-endpoints.csv** contains the source coefficients and the two pairs of residues. Source indices start at zero after the header. The permutation words are zero-based. The endpoint class is computed projectively by dividing by each possible entry and sorting, considering global inversion with its sign.
- **paired-residual.csv** records each oriented label as a minus-sign bit and a product of factors with integer exponents. A parameter c stands for the ratio of 1−T+cT to its image under T ↦ 1−T. Coefficients already incorporate inversion signs.
- **affine-pivots.csv** is the smaller test before frame expansion. The orientation in this file follows the factor-exponent convention of residual.py.
- **frame-pivots.csv** lists one globally private row per distinct full column. Frames here use digits 1 through 6. The orient column says whether to invert the source before applying the frame. The factors in row_factors form a product, with repeats allowed. An inverse factor is recorded by the reciprocal parameter. The verifier checks the signed entry relative to this orientation.

The computations concern exact examples over the rationals, formal coefficient identities and a finite slot model. They do not execute Lean or prove the general vanishing statement. The projective boundary in the large example is deliberately chosen as a boundary. This makes the failure of the restricted lift family informative without suggesting a counterexample to the conjecture.
