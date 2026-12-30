# Projective Fox rows and simultaneous cancellation

Read BS-Higher-Incidence.md for the argument and its limits. The example is the engineered 192-pentad test from the earlier loop replay. All new checks run with Python's standard library. Tested under CPython 3.12.16 on Linux. Use a normal interpreter with assertions enabled.

## Reproduce

From the extracted directory run

```sh
python3 run.py --variants
```

Omit --variants to skip the three additional offsets. The replay verifies the manifest, makes a temporary directory, copies just the six solver modules and the signed pentads, and runs the solver before copying the test modules. It checks the generated correction and valuation columns against the supplied versions. The calculation can take a few minutes. The reference transcript is replay.txt.

## Files and conventions

- pentads.csv contains the entire mathematical input. Its row order sets the indexing of paired faces.
- stress.py and relators.py reconstruct the projective face identifications and extract the old words and coefficients. gluing.py, files.py and loop.py handle exact projectivities, rational chains and the Fox action.
- solve.py computes a correction. Running it directly regenerates solution.json. The file contains the 57 added words, all 479 components of Q, 36 pivot pairs and the four retained rows. A triangle entry is an array of coefficient and three point strings in increasing projective order, with inf for infinity. The old 422 words come first and are recovered from the input. Row and column indices are zero-based. Word letters use signed one-based generator numbers.
- obstruction.py verifies the two scalar contradictions, the trivalent splitting, the projected operator identity and exact rational rank bounds. It generates minor.csv. Its first column identifies the row and labels p/q name the valuation coordinates indexed by p and q. check_rank.py independently checks the lower bounds by reduction modulo 1009.
- verify.py reconstructs the original system, then checks the result by moving actual points letter by letter. The direct evaluator uses its own boundary and orientation code. It shares the input reconstruction with the solver. It tests the 56-word truncation and the extra equation, then constructs a filling downstream.
- all_choices.py verifies the local alternatives and the common four-row problem. variants.py reruns the positive construction on three additional offsets.
- Sources.md and sources.csv give pinned references and usage limits. With Git clones named zeta-23-lean, math and gln in a common folder, run `python3 check_sources.py /path/to/parent` to check the selected ranges. No network or repository checkout is needed for the mathematical replay.

## Scope

This is a finite certificate with paper proofs. The original matrix cannot admit a lift. An enlargement can. The 57-word minimum is proved under the stated projected factorization. The example does not settle universal Beilinson–Soulé vanishing. No Lean compilation is claimed.
