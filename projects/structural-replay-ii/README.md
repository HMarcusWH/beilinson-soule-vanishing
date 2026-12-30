# Second structural transfer replay

30 December 2026. Start with **Structural-transfers-II.md**. The two manuscripts under papers provide the elliptic calculation and the exterior rank proof. The full rational Beilinson–Soulé conjecture and the general elliptic weight-two case are open here.

## Sources and integrity

The 58 rows of references.csv record immutable Git revisions and SHA-256 digests of the full files and of the indicated line ranges. The latter use UTF-8, LF line separators and no final newline. From the directory of this README, using local Git clones, run

```text
python -X utf8 -IB verify_files.py
python -X utf8 -IB verify_sources.py path/to/zeta-23-lean path/to/math path/to/gln
```

The second script checks the named revisions using Git without modifying the clones. The search counts describe the source-finding process. Rechecking the excerpts requires Git and the Python standard library. The table links are pinned, so a change of branch head does not alter any checked passage.

## Elliptic plane calculations

Use Python 3.11 or later with assertions enabled. The tested interpreter was Python 3.12. To reproduce the polynomial and lattice steps of the nine-point example and the complete enumeration through seven blowups run

```text
python -X utf8 -IB pencil.py
python -X utf8 -IB transporters.py
```

The second command regenerates the data from lattice reflections and compares the serialized output against transporters.json. The enumeration uses every candidate subset with positive pairwise intersections through seven blowups. It includes diagonal ordered pairs. For empty subsets only the identity witness is needed. The nonempty cases enumerate the transporter set, partition it under the common stabilizer, and check a minimizing transporter via its centralizer.

For the certificate check use a checkout of [RE2 at 9f10857a](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) with the Python companion dependencies installed.

```text
python -X utf8 -IB degrees.py --out certificates --engine path/to/RE2 --replay
```

This checks 88 Smith forms and 88 rational linear systems with the Python checker. Both producers are disabled for the replay. It also checks rejection of all 176 one-sign changes. To regenerate from scratch, pass a fresh output directory instead of certificates and replace --replay with --native followed by the path to the release encabulator-mcp-native executable. The native engine and donor repositories are external dependencies.

## Lean

The lean directory is a source project for Lean 4.35.0 with mathlib pinned. It includes the same 16 unchanged OAI modules, their license and hashes, the finite-stage chain helpers from the stable primitive project, and the six new research modules. The active root imports Research files through SourceAudit.lean. Run the following in the lean directory.

```text
lake exe cache get
lake build SourceAudit
lake env lean SourceAudit.lean
python -X utf8 -IB check_research.py ../scratch
```

The last command needs leanexport, nanoda_bin and leanchecker-paranoid on the Lake path. It checks all 67 new theorems using one closed NDJSON export. The permitted axioms are propext, Classical.choice and Quot.sound. See lean.log for the axiom audit, audit.log for the two kernel checks and statements.txt for the theorem statements reconstructed by Nanoda. Generated export hashes may depend on the precise build.

The six modules were compiled individually in the shared project and the combined source audit was compiled with the same toolchain. The Lean part covers the linear splitting formula, the rank arguments from their stated hypotheses, the abstract homology criteria and the Noetherian uniformity lemma. It does not formalize the pencil geometry, the valuation argument, the geometric jet estimates or the comparisons with Quillen K-theory.

SHA256SUMS covers the archive contents except itself.
