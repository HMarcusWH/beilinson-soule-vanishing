# Repository verification checkpoint · 2 January 2027

[Handover](../../HANDOVER.md) · [Reproduction guide](../../REPRODUCING.md) · [Last complete joint Lean audit](../2027-01-01-transport/README.md)

This checkpoint covers the research tree at [c00a996](https://github.com/HMarcusWH/beilinson-soule-vanishing/commit/c00a99645ee52a364fbe2027eb2fcb6761fb4186) and the revised verification tools. No Lean statement or manuscript was changed. The universal filling problem remains open.

## Completed checks

* All 5,537 frozen files and 29 archive inventories passed. The ten supplied ZIPs, 294 members and 15 companion documents and January inputs matched the supplied bytes. Applying and reversing the foundation patch reproduced both recorded Git trees.
* The [regression controls](tests.log) passed. The guide audit checked exact case, headings, Lean declarations and source lines. For the 187 inherited references in isolated excerpts use the [complete companion copies](../../projects/README.md#archived-companion-links).
* All 102 tracked PDFs opened. The [manuscript rebuild](papers.log) covered 35 papers and 524 pages. At 920 pixels on the long edge 31 papers matched exactly. The four notes with separately overlaid headers matched by normalized body text. The one-prime note had five line-break hyphen changes. Poppler reported fallback font warnings on the overlaid PDFs. These comparisons do not verify mathematical correctness.
* The full six-point, relation and enlargement options, foundation checks, three-place and five-bridge regeneration, both quaternionic rebuilds and nine one-prime cases passed. Expanding both seven-column corrections reproduced the [published log](../2026-12-30-enlargement/expanded.log), including the altered-input controls.
* All eight [January RE2 comparisons](native.log) matched the earlier logs. The original brief passed 56 linear checks, 32 receipts and two Lean joins. Both pinned Frobenius checkers reproduced the twelve certificate files. See the [original checksum caveat](../../ongoing/six-point/transport/amplification/).
* The 282 January source references were checked against pinned Git objects. The portable transfer, structural and loop replays passed, as did all four higher-incidence offsets.

## Resume verification

The new joint Lean audit and the full 19-project pass were still running at publication. The [previous complete record](../2027-01-01-transport/README.md) remains the evidence for the 3,379 indexed public theorems. Fresh exports passed for the foundation, stable weights, cubic-bound, fifty-six and structural-replay-ii roots. All ten [supplemental files](standalone.log) passed the compiler. See [Lean reproduction](../../REPRODUCING.md#lean) to rerun from a fresh checkout with the pinned tools.

```sh
python -IB tools/check.py
python -IB tools/lean_projects.py --all --exports
python -IB ongoing/six-point/audit.py --jobs 2 --reports ../fresh-audit
python -IB tools/transport_index.py --reports ../fresh-audit
```

The [foundation registry](../../REPRODUCING.md#foundation-evidence-and-campaign-regressions) passed 51 certificate checks. Of the 43 additional roadmap commands, 42 passed. Recheck `four_patterns.py --full` with a complete C++17 toolchain and the [termination replay](../../REPRODUCING.md#early-contributions) with C++20. The local compiler setup failed to locate a standard header. Campaign 3 passed ten basic tests. Its optional cycle checks require the archived Singular interface. The older 4.0.2 package returned a list where the adapter expects an ideal. Use the [recorded 4.3.2 version](../../foundation/source/proofs/P8-campaign3-cycles.md).
