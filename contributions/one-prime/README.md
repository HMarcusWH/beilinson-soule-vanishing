# One extra prime for split projective groups

The paper BS-One-Prime.pdf describes a one-correspondence proof for global fields, a limitation in higher dimension, and an arithmetic growth test for arbitrary fields. Neither a proof of the required growth bound nor an end-to-end Lean proof is claimed. The replay verifies nine explicit noncompact examples and the common-distribution counterexample.

## Replay

From this directory, with Python 3.12 and assertions enabled, run

    python3 -B run.py

This uses only the standard library. The script checks the manifest, verifies every primitive on unmarked cell orbits and tests the normalization example. For a fresh exact solve with SymPy 1.14.0, run

    python3 -B run.py --full

The full command also rebuilds the data in memory and compares all nine JSON files byte for byte. It does not import candidate solutions into the solver. Logs are included. Optional document rebuild uses XeLaTeX with Latin Modern on paper.tex followed by finish.py with PyMuPDF and ReportLab.

## Mathematical conventions

The group is GL₂(R)/R×, with R the ring regular away from 0,1,2,3 on the rational projective line over the indicated prime field. The new place is 4. The projectivity added is diag((t−4)/t,1). The old torus has rank three. The group homology computations use rational coefficients. These particular classes live in the old arithmetic group and map to zero under enlargement. They are not counterexamples over the ambient field.

Each q*.json stores a simultaneous solution for a full basis. Rows old_cells and new_cells encode pairs [degree difference n, tuple of lines] in increasing place order. The integer q inside a tuple represents infinity. The permutations of roots of cubes have already been accounted for by the sign equations. The basis columns are old marked weights. Divide T_numerator by T_denominator for the neighbor matrix on this basis. The integer arrays old_preimage and primitive have common divisor recorded in denominator, meaning that the actual rational chains are the arrays divided by that number. The replay checks that the boundary of each integer primitive is denominator times the corresponding old column on the old slice, with zero elsewhere. To get ordinary cellular coefficients also divide the marked weight by the full setwise stabilizer order, as in the paper. All five types of faces are included.

- cusp.py constructs canonical marked orbits and their elementary modifications.
- replay.py uses exact linear algebra to compute the full old cycle space, invert the end operator and construct the five-chains. The infinite tail vanishes by a recurrence proved on page 8. The first zero layer and all its crossings are tested.
- quotient.py uses an independent Lagrange normalization, both endpoints of every unmarked cube and exact rational stabilizer denominators. It uses no functions from the solver. It verifies old rank by complementary modular bounds and exact identities. Deleting a complete signed orbit must cause an error in all five face types.
- chart.py enumerates the 720 normalized pentad records for one six-point boundary, computes all exceptional primes by exact gcds and checks four prime-field orbits. This is a lower bound only on a particular common-distribution rule.

## Repository comparisons

donors.csv records 14 ranges with paths, immutable revisions, GitHub links, SHA-256 file and range hashes, and the role of each input. To compare against local clones containing the indicated commits, use

    python3 -B source_check.py /path/to/parent

The parent must contain zeta-23-lean, math and gln. The two BSD source ranges use the pinned HMarcusWH/math copy. github-blobs.json stores four direct GitHub checks as arrays of repository, path, ref, Git blob ID and agreement with the local pinned object. At the time of this comparison the TeX file on openai/math matched Git blob 04e0b4a41be2fdc88596c83f35bddeaec91e2a3f exactly. Its upstream URL is

https://github.com/openai/math/tree/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026

The repository lemmas are methodological references. They are not invoked as black boxes to assert the one-prime theorem. The paper states the global-field, cohomological and elimination inputs separately.
