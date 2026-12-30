# Replay for finite six-label cancellation

Start with **BS-Termination.md**. This kit is a reproducible certificate for the archived two-permutation boundary and a test of the finite-orbit criterion on rational inputs. It does not require the other replay ZIP or a Lean installation.

## Run

Tested on Linux with Python 3.12, g++ in C++20 mode and SymPy 1.14.0. Use a standard environment with assertions enabled. The replay itself uses no network access. The full command runs the checks from a fresh temporary directory, regenerates the tables and compares every program log. The core option skips the small symbolic decoder sample and needs only the Python standard library and the C++ compiler.

```bash
python -m pip install -r requirements.txt
python run.py
# Or, without the SymPy spot checks
python run.py --core
```

Set CXX to a C++20 compiler executable if needed. SHA256SUMS covers all bundled files except itself. The final deliberate perturbation is supposed to fail the C++ check. The runner verifies that it fails for the expected reason.

## Read the certificate

| File | Role |
|---|---|
| paired-endpoints.csv | Input from the earlier BS-Structural-Replay, retained byte for byte |
| termination.py | Generate the signed difference boxes, lower and ordered corrections, and the full lift |
| verify.py | Check the archived input, admissibility, seven-class matrix, faces, endpoint expansion and transposition repair |
| obstruction.py | Compute the two ranks on 120 independent weights and verify the dual identity on every basis vector |
| frames.py, frames.tsv, points.tsv | Exact point names and templates of every signed box |
| expand.cpp | Expand every virtual face using exact ordered tuples. Hash collisions are resolved by full tuple equality |
| triangles.py | Factor norm-one words and construct the transposition telescope |
| split.py | Check the whole relative nine-label correction and generate the separate nine/six lift |
| decode.py | Convert any generated record to explicit rational functions in the SymPy fraction field. Includes small direct tests |
| gluing.py | Match rational faces and decide the finite-orbit criterion for each component of a specified pairing |
| face_probe.py | Negative test of the fixed auxiliary choice for a projectively reframed four-face |
| Sources.md, sources.csv, check_sources.py | Theorem locations, revision and line digests, optional source recheck |

Each corresponding .txt contains the expected output. To recheck the 13 ranges, point the following command at a parent of Git trees named zeta-23-lean, math and gln. The pinned commits must exist in the object stores. The trees are not in the ZIP.

```bash
python check_sources.py /path/to/parent
```

## Generate explicit summands

Run from the extracted directory. The full witness is deliberately lazy. Use the grouped verifier above for a complete check. Fully expanding the large rational functions is unnecessary.

```python
from split import solution
from decode import decode
stream = solution()
first_macro = next(stream)
coefficient, entries, K = next(decode(first_macro))
print(coefficient, entries, K)
```

A pentad macro encodes the two ends of the five moving points. A triangle macro encodes two multiplicative words. A four-cut macro encodes the coefficient, the ratio h, labels a and b, and the auxiliary residue c of Section 6. The tag J expands to ten terms, 1-J to eleven, and four to four. A word (s, factors) represents a sign (-1)^s times the indicated powers of the ratios of 1-T+cT to its conjugate. All large checks use finite products and exact rational coefficients.

## Use on another cycle

An ordered occurrence has sign +1 or -1 and five distinct points given by Python integers, Fraction values or None for infinity. Clear rational coefficients first. If the cycle only cancels after alternation, call ordered_average on a list of integer coefficients and pentads first. To supply another pairing, pass a list of pairs of (vertex, deletion slot), positive incidence first. Both indices start at zero.

```python
from gluing import analyze, X, omit
cycle = [((-1)**i, omit(X, i)) for i in range(6)]
for component in analyze(cycle):
    print(component['orbit'], component['loops'])
```

An orbit of None means no finite rational orbit for that component and pairing. A set containing None means a certificate using the point at infinity. Test genericity separately before applying the path construction. The general orbit code tests the sufficient condition. The actual lift generators and point tables are specialized to the archived input. A failed test provides no evidence of a nonzero K-class.
