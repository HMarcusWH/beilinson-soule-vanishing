# Projective loop filling replay

Read **BS-Loop-Fillings.md** first. Its §§2–4 deal with loop transport and §§5–7 with individual positions. **BS-Termination.md** is the preceding construction used on six-point boundaries.

## Quick independent check

Run in the unzipped directory with Python 3.12 and assertions enabled.

```bash
python check.py
```

This uses only the standard library, files.py, pentads.csv, filling.csv and moves.json. It checks the signed equality of actual chains, the genericity and mixed cross-ratio tests, then rejects a sign mutation. A nonzero residual is an error.

## Reproduce the search and tests

```bash
python run.py --core
python -m pip install -r requirements.txt
python run.py
```

The core run uses only the standard library. The full replay uses SymPy 1.14.0 for stars.py and lift.py. The replay makes no network calls. It checks the archive hashes, regenerates the data in a temporary directory, removes the fixture generator before solving, checks the recovered CSV and JSON files byte for byte and compares each test log. Run check_sources.py with the parent of Git trees named zeta-23-lean, math and gln for an optional verification of the pinned passages. These Git trees are external.

## Files and scope

| File | Purpose |
|---|---|
| fixture.py | Build a rational example by triangulated prisms. The benchmark was engineered to have a relation. |
| pentads.csv | Input chain. The first column is its coefficient. The following columns are the ordered points. |
| loop.py, gluing.py | Actual exterior chains, projective maps, Fox matrix and reverse assembly. |
| scan.py, relators.py, solve.py | Identify repeated maps, form the triple flow and recover the six-point filling. The map search assumes generic shapes occurring twice in this test. |
| filling.csv, moves.json | The explicit output six-tuples and the four arrays of transported pentads in the actual equality. |
| stress.py, extend.py | Change the map choices deliberately. Recover all failed rows by appending relations derived from the successful witness. |
| universal.py | Verify the fifteen signed distribution identities on formal brackets and count the cubic graphs. |
| endpoints.py | Evaluate all 46,080 ordered input configurations over the rationals. |
| stars.py, rectangles.py | Verify two exact vertex corrections and the finite rectangle basis. |
| termination.py, triangles.py, split.py | Adapted previous one-cell formulas. The second residue and first residue are kept distinct. |
| lift.py, decode.py | Stream and inspect rational summands of the designated nine/six lift. The replay samples the large lift. |
| Sources.md, sources.csv | Pinned code locations and hashes, including the conditions limiting each transfer. |
| SHA256SUMS | Hashes of all included files other than the manifest itself. |

## Inspect one rational summand

```python
from lift import stream
from decode import decode, validate
g = stream()
try:
    coefficient, entries, K = next(decode(next(g)))
    validate(entries, K)
    print(coefficient, entries, K)
finally:
    g.close()
```

Use a single iterator at a time. The stream changes the active six-point frame and restores it on close. It is intentionally lazy. The compact filling and the general identity in the note avoid storing billions of terms.

## Apply the loop calculation to another chain

For a finite set of rational projectivities G and actual four-chains F with d(C) equal to delta(G,F), call recover(G,F) from relators.py. It returns the list of relator words, triangle coefficients, arc count and circuit count. In loop.py, build D with fox(G,words), then call support_rule(D,T). If the second output has only empty dictionaries, assemble(C,G,F,D,T,Qlift,x,y) constructs and checks the actual filling. The arguments x and y are points used to cone. A failed support average is limited to this rule and choice of data. Do not drop rows or assume every finite presentation admits a successful enlargement.

All checks concern the stated finite constructions. The homological-dimension and general distribution theorems are paper arguments. A kernel-checked Lean proof and unrestricted Beilinson–Soulé vanishing are outside what is established here.
