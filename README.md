# Beilinson–Soulé vanishing

**Open research problem.** This repository collects work toward strong rational Beilinson–Soulé vanishing for fields. The full conjecture and the general elliptic weight-two case remain open here. The papers are drafts for review. The Lean projects verify specified results and conditional reductions.

The target is

$$
K_n(F)^{(q)}_{\mathbb Q}=0
\qquad\text{for every field } F,\quad q>0,\quad n\ge 2q .
$$

[Current handover](HANDOVER.md) · [27 manuscripts and TeX sources](papers/README.md) · [18 Lean projects](projects/README.md) · [Reproduction guide](REPRODUCING.md) · [Contributing](CONTRIBUTING.md)

[Latest working note on three places](ongoing/three-places/README.md) · [Verification logs from the public checkout](checks/2026-12-30/README.md)

## Latest result

**Exactly 56 additional relations suffice for the specified 192-pentad test.** The lower bound comes from a rational rank defect. The upper bound absorbs one relation into nine others using involutions. The construction retains all 480 generator slots and 422 starting relations. It settles the unrestricted minimum for the offset-zero input. The [57-relation solution](contributions/BS-Higher-Incidence.md) is much shorter in total word length.

[Read the nine-page proof](papers/Fifty-six.pdf) · [Check the construction](projects/fifty-six/README.md) · [Inspect the Lean statements](projects/fifty-six/statements.txt)

The exact computation and the written argument play different roles. Python verifies a group-ring identity, rational ranks and the numerical instance. The 29 named Lean statements cover the algebra used for compression and the invariant, with explicit hypotheses. A uniform construction for arbitrary cycles remains open.

## Start in two commands

With Python 3.12, from a clean checkout run

```sh
python -IB tools/check.py
python -IB tools/check.py --replay
```

The first checks the preserved files, their manifests, the reading copies and the project guides. The second runs the 56-relation verification, its failure tests and the independent binary pencil example. Both use the standard library. See [reproduction](REPRODUCING.md) for Lake, RE2, original campaign checks and native verification.

## Routes through the material

| If you want to work on… | Start here | Outstanding question |
| --- | --- | --- |
| General projective cycles | [Relation proof](papers/Fifty-six.pdf) and [loop fillings](contributions/BS-Loop-Fillings.md) | How can a correction be constructed without assuming an initial filling? |
| Geometry of curve fields | [Products of trees](papers/Loop-gluing.pdf) | Is the apartment map onto in degree four? |
| Mixed elliptic pencils | [Quartic fillings](papers/Quartic-fillings.pdf) and [mixed lifts](foundation/source/roadmap/MIXED-LIFTS.md) | Can one pass from special supports to arbitrary mixed cycles? |
| Arbitrary fields and weights | [Stable weights](projects/lean-k-theory/README.md) and [binary pencils](ongoing/binary-pencils/README.md) | Can the remaining classes be reduced to the established tests? |
| Verification | [Theorem index](foundation/checks/theorems.tsv) and [Lean entry points](projects/README.md) | Which comparisons, arithmetic checks and geometric maps still need formal proofs? |

## Repository map

* [foundation](foundation/README.md) preserves the full research tree, its earlier manuscripts, patch and checks. All 2,541 files in [the source snapshot](foundation/source/) are included, with 180 Lean files and [1,500 named endpoints in the recorded audit](foundation/checks/nanoda.log). The [base commit](https://github.com/HMarcusWH/beilinson-soule-encabulator/tree/82de364c52b31b5dee701f2e5e9312b6f3e7c33e) has 2,234 files. [The tree record](foundation/source-tree.txt) identifies the extended snapshot.
* [projects](projects/README.md) contains focused, independently reproducible packages. Several reuse names from other packages. Choose one Lake root at a time.
* [papers](papers/README.md) indexes the reading copies and links to the source and evidence for each. The [notes](notes/) record three detailed reviews of the donor repositories.
* [contributions](contributions/README.md) contains the six supplied research packets with their replay code, including the RE2 brief, transfer, structural, termination, loop and higher-incidence materials.
* [ongoing](ongoing/) contains independent investigations. The [binary pencil project](ongoing/binary-pencils/README.md) includes a verified finite rank test and an example where three tests fail together.
* [tools](tools/) contains the cross-project checker, [archive provenance](tools/bundles.json), [file digests](tools/snapshot.sha256), [Lean catalogue](tools/lean-projects.csv) and [Python pins](tools/requirements-foundation.txt).

## Research dependencies

The source-level reviews use [zeta-23-lean](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81), [math](https://github.com/HMarcusWH/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15) and [gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). They identify techniques and, in selected cases, include a local dependency closure. They do not import every result from those three repositories. Computation packages pin the relevant [Riemann Encabulator 2](https://github.com/HMarcusWH/Riemann-Encabulator-2) revisions. The latest [source table](projects/fifty-six/references.csv) records 24 checked passages.

Historical guides describe the state at their date. Use the root [handover](HANDOVER.md) for current scope, limitations and the next proof obligations. See [provenance and attribution](PROVENANCE.md) for source revisions and licensing.
