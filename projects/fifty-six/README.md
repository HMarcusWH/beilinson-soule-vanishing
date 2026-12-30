# Fifty-six relations suffice

[Paper](main.pdf) · [TeX source](main.tex) · [Checker](check56.py) · [Lean audit](lean/IncidenceAudit.lean) · [Statement list](statements.txt)

The **minimum number of new relations is 56** for the supplied 192-pentad test with offset zero. The result retains all 480 slots and the 422 original words. It optimizes the number of words. Nine words have lengths whose decimal representations have thousands of digits, so use the original 57-word solution for an economical short filling. The case of arbitrary cycles and the full Beilinson–Soulé conjecture remain open.

## Check the result

Run from the folder containing this file with Python 3.12 and assertions enabled. These commands use only the standard library.

```text
python -IB verify_files.py
python -IB check56.py
python -B controls.py
python -IB decode.py
python -IB decode.py --word 11 --start -16 --count 16
```

* `check56.py` reconstructs the pairing from `pentads.csv`, checks the initial data in `stress.json`, proves the rank lower bound by rational elimination and verifies the 57-word starting solution. It checks the program values and all 8,505 terms of the group-ring certificate on 390 symbols. The proof in Sections 3 and 4 uses the resulting identity to verify the compressed operator on 480 rows. The new correction in `correction56.json` has 478 entries. Each entry is an oriented triangle chain. Each nonzero term is an array containing a rational coefficient and three points, with infinity recorded as `inf`.
* `controls.py` verifies explicit fillings for a five-slot example, its fifteen-slot version with three terms per row, and a separate 93-word extension on the main instance. Five deliberate changes must be rejected.
* `decode.py` returns chronological signed slot numbers. Its word and position options start at zero. Length includes every letter of the unreduced word. Append `--length` to print the exact length. Running without options tests two complete small substitutions and samples all 56 words.
* `central.py` and `programs.py` reconstruct `changes.json` and `programs.json`. Run each with `python -B` in that order. Each compares the result byte for byte with the stored file. The checker imports neither generator. The compressed equality is proved in the paper and checked through exact arithmetic. No expansion of the full long words is claimed.

The data `pentads.csv` and `solution.json` come verbatim from the supplied **BS-Higher-Incidence-Replay**. With that replay extracted, run `python -B compare_input.py path/to/extracted-replay` to recover and compare every original slot, word and triangle coefficient. In the complete research repository the argument is `../../contributions/higher-incidence`. For the earlier examples, copy the two Python files under `construction/` into a fresh extraction of **BS-Loop-Replay** and run both with Python 3.12 and `-B`. They write the three input JSON files under `data/`.

## Checks in the three repositories

These 24 passages in 13 Lean files informed the construction. The original hypotheses in the cited projects do not imply the theorem here. No rebuild of the three donors is claimed.

### zeta-23-lean

* [A finite rank budget for an indexed family](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean#L21-L35)
* [Isolating the identity coordinate in a pairing](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M33ActualArrow.lean#L50-L68)
* [Restricting to the useful part of a representation](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean#L17-L34)
* [Transferring a bound to the actual row space](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualRowRank.lean#L53-L69)
* [Charging rank against a scalar inequality](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M31OccupationScalar.lean#L16-L28)
* [A scalar obstruction to a prescribed rank bound](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M31OccupationScalar.lean#L49-L62)
* [Measuring successive deficits](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/S3/ProjectedCoverage.lean#L7-L19)
* [Comparing the target rank with the part already supplied](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/S3/ProjectedCoverage.lean#L29-L31)

We use the rank of the target modulo the existing image. A lower bound based only on the number of old columns would miss the deficit.

### math

* [Reindexing relator chains](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/EilenbergGanea/PresentationAlignment.lean#L898-L918)
* [Words lifted to loops in a presentation](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/LoopSphere.lean#L374-L398)
* [Quotient matrices for extra relators](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/EilenbergGanea/PresentationComparison.lean#L749-L765)
* [Path spellings and exponent counts](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Topology/EilenbergGanea/PresentationComparison.lean#L791-L804)
* [Multiplication and inversion of Fox columns](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/CellModule.lean#L37-L48)
* [Boundary of a translated word](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/CellModule.lean#L59-L76)
* [Loop multiplication and additive area](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/RelationSplit.lean#L18-L35)
* [Translated derivatives of relations](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/GroupRing/RelationSplit.lean#L46-L64)

The words must represent genuine relations. We use a right-module convention, so transport in a product is by the suffix. The group-ring equality is checked on a temporary alphabet and transported by substitution to the original letters.

### gln

* [Generators of the augmentation ideal](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/AllFieldsProofs/BlockStep/StageGroupRings/Presentation.lean#L234-L245)
* [Functoriality of augmentation differences](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/ClassicalTheorems/Foundations/ClassFieldTheory/Part22.lean#L339-L353)
* [A boundary cocycle under conjugation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ArtinConjecture/SolubleLayers/ClassicalTheorems/Foundations/ClassFieldTheory/Part22.lean#L385-L405)
* [Relations as a span of translated differences](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/CompactSupports/QuotientCoinvariants.lean#L43-L61)
* [Zero in a quotient of coinvariants](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/HomologicalAlgebra/CompactSupports/QuotientCoinvariants.lean#L73-L89)
* [Separate coordinates of the Fox map](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/ReciprocityLaw/LObject/FoxCocycles.lean#L121-L139)
* [Pairing a Fox derivative against an invariant](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/ReciprocityLaw/LObject/FoxCocycles.lean#L156-L165)
* [The range and invariant subspace for a surface presentation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/ReciprocityLaw/LObject/FoxCocycles.lean#L311-L322)

An invariant pairing gives a necessary rank test. The additional obstruction lies in the coinvariants of the space of cycles of the Cayley graph. Translated differences provide the input to the involution construction.

## Reproduction


Use Python 3.12 with Git and local clones of the indicated revisions. Run from the directory containing this file.

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The 24 rows in references.csv pin the Git revisions, paths, line ranges and hashes. SHA256SUMS covers all files in this archive except itself. The source checker reads the specified revisions without changing the clones.

Use [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB ranks.py --engine path/to/RE2 --out proofs --replay
```

The native producer generated 15 certificates covering rank and solvability checks. The Python verifier checks them with native production disabled and rejects a modified matrix each time. For a fresh production use a new directory and replace --replay with --native followed by the path to the release encabulator-mcp-native executable. The two logs should be identical. The full group-ring identity is checked separately by check56.py.

## Lean


In the lean directory, with Lean 4.35.0 and the pinned mathlib, run

```text
lake exe cache get
lake build IncidenceAudit
lake env lean IncidenceAudit.lean
python -X utf8 -IB check_incidence.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 29 named statements using a closed export. The permitted axioms are propext, Classical.choice and Quot.sound. See build.log, lean.log, audit.log and statements.txt. The portable manifest restores the standard Lake packages directory.

The theorem `BeilinsonSoule.Relations.compress_certificate` combines the prefix identity with the complementary eigenspace calculation. The statement assumes the group-ring factorization after evaluation and compatibility of the operators. The numerical instance, the comparison with motivic cohomology and Quillen K-theory remain outside this Lean project.
