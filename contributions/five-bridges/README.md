# Five changes suffice for fifty-six relations

Read BS-Five-Bridges.pdf first. Page 2 is the general fixed-matrix theorem, page 3 gives two terminating algorithms, pages 4–5 treat the specific offset-zero example, page 6 describes arbitrary enlargement, and the appendix gives the merge formulas. The TeX source omits the decorative running header added to the PDF.

## Reproduce

Use Python 3.12 with assertions enabled, NumPy and SymPy. The recorded run used NumPy 2.3.5 and SymPy 1.14.0. No external repository or engine is required to reproduce the new calculations.

    python -B run.py --full

Omitting --full uses the prebuilt programs and changes table. Both runs use temporary directories and do exact matrix, relation, correction, and length checks. The full command regenerates the group-ring identity and all three spellings as well. See logs/full.txt for the transcript. The modular tests detect an obstruction only. The proof of the positive result uses exact rational arithmetic and a finite group-ring equality.

## What to inspect

- derive/row.py begins with the earlier pentad reduction from derive/solve.py. It replaces the final circulation search by a bounded search of balanced words and a finite parabolic inverse. It receives no correction, six-tuple filling or word file. The temporary directory initially contains only the earlier source modules, a copy of this script at execution and pentads.csv. The other solver is run separately. Both recover the same solution.json. The statement about reading no filling refers to these derivations.
- derive/cyclic.py is the worked example of Smith reduction with known diagonal factors. The diagonal is 1−z, 1+z, and a free column. It has three repeated generator slots. This example tests the formula and is separate from the 15 distinct generators in input/trivalent.json.
- input/ contains the relevant unmodified subset of the supplied Fifty-six.zip. Its stress.json includes an older correction and filling. The compressed checker takes only the prescribed initial block for its input. The older data are exercised separately in controls.py. The replay verifies that the solver-generated starting solution matches the given one before compression.
- checks/five.py generates variants/five.json. Its matching correction is variants/correction5.json. In a separate working copy use those files as programs.json and correction56.json, respectively. Their exact substitution uses unchanged input/changes.json. The supplied checker hard-codes nine twice. run.py changes just those cardinality assertions to five in this working copy. It deletes any stored correction before regenerating it for the byte comparison.
- checks/shorten.py generates variants/short.json. This version retains the old nine conjugator values and original correction56.json. Despite the smaller unreduced lengths, the grammars take more storage. The new words need not equal the original words in the free group.
- The supplied input/decode.py runs unchanged with each variant. Word indices are zero-based. Signed original generator indices are one-based. The 56 decoded words follow the 422 original words. The five-index version changes 53, 11, 42, 47, 12 among the 56. This gives five changed words out of 56 total additions. Minimality is proved only for the 56. The lower bound of three applies to the specific group-ring merge method and target word.
- checks/extra.py recomputes the determinant classes, two parabolic requirements, independent suffix-based length checks, signed power controls, and all modular determinants. The exact raw lengths and complete modular rows are in variants/*-results.json. checks/detect.py treats a product as a permutation and an evaluated Fox row. Inverting a shift reverses the positive involution spelling. A negative cycle symbol is an actual inverse. The program checks the prefix telescoping sum, all old and starting columns, and the replacement derivative using both the word and the module formula. Finite tests do not certify a general vanishing theorem.
- logs/source-audit.txt and logs/source-commands.txt record the separate replay of the original upload against the pinned donor clones, earlier replay and RE2 engine. These source commands document the original working layout, not the standalone replay entry point. logs/uploads.txt identifies the two uploads by SHA-256. No new Lean build is included.

## What the repository checks contributed

The 24 entries in logs/references.csv pin paths, revisions, hashes and source URLs. The methods transfer under new hypotheses proved in the note.

* In zeta-23-lean, M47ActualRowRank.lean transfers a bound to a concrete space. ProjectedCoverage.lean assumes a quantitative step before deriving geometric decay. Here the rank comparison is made on the actual rows, and parabolic prefix sums have an explicit last index. There is no assumed contraction on the chain space.
* In math, CellModule.lean commutes the boundary with translation. RelationSplit.lean tracks derivatives at translated positions. Here a separate equivariant section is proved for virtually free groups. A relation retract for arbitrary presentations is never assumed.
* In gln, QuotientCoinvariants.lean uses spans of translated differences. FoxCocycles.lean pairs Fox coordinates and uses a surface-presentation hypothesis for a range complement. Here the gL projection supplies a necessary test, while the actual group-ring table supplies sufficiency. A finite permutation detector can refute the common factor but cannot supply the chain correction.

For reference, the conventions on tensor products and Tor in the note follow A. Touzé, group homology notes, §10, available at https://pro.univ-lille.fr/fileadmin/user_upload/pages_pros/antoine_touze/CoursHomologieGroupesvf.pdf#page=47.
