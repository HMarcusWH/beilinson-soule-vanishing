# Tests with the integrated Encabulator

29 December 2026 · [Release change](https://github.com/HMarcusWH/Riemann-Encabulator-2/pull/76) · [Integration index](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/f90f802c2f7c275b2c979cc412bfe827d7e65563/docs/INTEGRATED-48.md) · [Reconstruction and replay](checked_panels.py)

## 1. Two project applications

**Marked cubic fibres.** [The signed graph](PENCIL-NETWORK.md) derives a decoder problem from all 450 rows. The new recovery operation checks optimality, ambiguity, costs, and resilience to deletion. The application measures individual rows or specified sums of rows. These two normalizations give different squared norms. The replay verifies the change of coordinates, every original incidence, and the expansions of the eight selected measurements. All 1,888 subset entries are checked. Separately, the upstream signed elliptic test uses its own three-source example. The replay compares 10,800 signed terms on 9,600 labels with 600 shared triples and 17,332 rank certificates. Those labels and lifts are distinct from the test on $y^2=x^3-x+1$.

**Five directions.** Use the exact chart of [the order-four test](WEB-OBSTRUCTION.md). After rational basis changes and splitting off the certified complement the remaining displayed integral model is
$$
 D_n=\begin{pmatrix}1&36-2n\\0&n\end{pmatrix},\qquad b=(0,1)^t.
$$
Only this model with this choice of lattices is used. It has weights $(e,0)$ in the source and $(e,e)$ in the target. Splitting off the leading unit leaves the multiplication map by $n$ across a gap $e$. The perturbation parameter in that chart is $n/36$.

The upgraded operation for centered moments checks the five doubled slopes $0,2,-4,-2,-1$ through degrees three and four, including a change of center. The ranks are $1,2,3,4$ and then $5$. The remaining twenty questions concern $n=0,1,2,36$. For each of these four values the checks give the following conclusions.

* In the selected integral block the cokernel is infinite cyclic at zero and cyclic of order $n$ at positive $n$. The specified right hand side is in the image only at one. For $n>1$ an intervening surjection $\mathbb Z\to\mathbb Z/n$ has no section. The finite answer explicitly leaves assembly convergence unspecified.
* At $e=3$ we check inclusion and projection on pages 2, 3 and 4 and each successor. Both have full rank on the page. The only possible positive differential is on page 3, with rank one exactly when $n\ne0$. At zero the two rational classes survive.
* One source is evaluated on blocks $(1,3,-3,3,5)$. At block $i$ the common translation of weights is $i$ and the extra gap is $|i|$. The repeated block is checked against the same witness. The two opposite blocks at distance three remain distinct entries. The objective evaluator tests stabilization by page four, integral membership, and a requested formal schedule on the same input. A finite answer alone leaves the formal criterion unresolved. With the composed proof for $n=36$ it succeeds at all five indices.

The three compositions for $n=36$ have two, two and eight schedule checks, respectively. Their premises are met and the outstanding lists are empty for these finite requests. Verification takes the original question as input and rebuilds the child requests, including their proof levels. The outer worker is disabled in review. Lean checks the supplied formal subproblems and schedules. The source-to-chart derivation and the joins use separate exact computational checks. No passage to an unbounded family is built into these conclusions.

## 2. Upstream and local checks

Use the [pinned source](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/f90f802c2f7c275b2c979cc412bfe827d7e65563), revision f90f802c2f7c275b2c979cc412bfe827d7e65563, Git tree a1d55d5d9df6c1ec203ea6ba86372a99016f2878. The working tree must preserve the repository bytes, including LF endings. We used the Python adapter in process with the matching release worker, Lean 4.37.1 for the upstream obligations, and the project's separate Lean 4.35.0 for the incidence results. We did not make an installed-server or cross-platform test.

[The catalogue test](engine_catalogue.py) plans, solves and verifies every one of the fifty operations. It checks each result again with the native worker unavailable. It changes the input digest and then separately empties the result, requiring rejection in both cases. It invokes composition and review on the fifteen examples with a proof handoff or a schedule. Some reference results retain the external theorem 8.2 obligation. The open obligations are part of the output.

Other controls are the upstream research kit, the ten Lean source checks with 163 named declarations in total, the four native test suites for geometry, applications, bridges and advanced operations, the flag test, and the paired adaptive holdout. The latter is a comparison on its 72 specified cases. The result is confined to that collection.

## 3. Commands

Use Python 3.12 with the project requirements (SymPy 1.14.0, mpmath 1.3.0 and python-flint 0.9.0), Pydantic 2 (tested with 2.14.2), the pinned engine tree and the matching native and Lean executables. In an engine checkout the following commands build the worker and run the reference checks. Substitute actual executable paths for NATIVE, LEAN and SOLVER. On Windows the release worker is named encabulator-mcp-native.exe.

~~~sh
cargo build --locked --release --manifest-path companions/mcp/native/Cargo.toml
cargo build --locked --release --manifest-path companions/solver/Cargo.toml
python -X utf8 -IBS research/kits/shtuka/run.py --re2 .
python -X utf8 -IBS research/kits/shtuka/checks/check_elliptic.py --re2 .
python -X utf8 -IB companions/solver/tests/test_lean.py LEAN
python -X utf8 -IBS companions/solver/tests/test_shtuka_geometry.py --native NATIVE
python -X utf8 -IBS companions/solver/tests/test_shtuka_applications.py --native NATIVE
python -X utf8 -IBS companions/solver/tests/test_shtuka_bridges.py --native NATIVE
python -X utf8 -IBS companions/solver/tests/test_shtuka_advanced.py --native NATIVE
python -X utf8 -IBS companions/solver/tests/test_flag_ranks.py --solver SOLVER
python -X utf8 -IBS companions/solver/tests/adaptive_holdout.py SOLVER
~~~

From the Beilinson–Soulé checkout, with the engine in ../RE2-76 and new output directories, run

~~~sh
python -X utf8 -IB roadmap/engine_catalogue.py --engine ../RE2-76 --native NATIVE --lean LEAN
python -X utf8 -IB roadmap/checked_panels.py pencils --engine ../RE2-76 --native NATIVE --out ../cs-pencils
python -X utf8 -IB roadmap/checked_panels.py web --engine ../RE2-76 --native NATIVE --lean LEAN --out ../cs-web2
python -X utf8 -IB roadmap/checked_panels.py pencils --engine ../RE2-76 --replay --out ../cs-pencils
python -X utf8 -IB roadmap/checked_panels.py web --engine ../RE2-76 --replay --lean LEAN --out ../cs-web2
~~~

In the distributed archive use the two existing data directories under checks for the last two commands. Each question is regenerated and checked against its stored input. An answer coordinate is deliberately corrupted on each replay. All 32 changed project answers are rejected. The older archive and different release revisions used in [earlier work](ALPHA11.md) can be kept side by side.

## 4. Recheck for the alpha.12 release preparation

30 December 2026 · [Release preparation](https://github.com/HMarcusWH/Riemann-Encabulator-2/pull/77) · [Version notes](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c/docs/ALPHA12.md)

The second checkout is commit 9f10857a158088fe0bf6ec92f1fdf58dbdb9749c, Git tree 607fd89a741feb6d2c576e540e3da3b396fd8574. It carries the 2.0.0-alpha.12 preparation and MCP 0.10.0. This pin denotes source code. It does not assert publication of packages. Build the matching release worker from that checkout with the first Cargo command of §3. We used the Python adapter from that same checkout. The release change touched the guide, protocol, profile contracts, recovery paths, registry and packaging. There were no Rust or Lean source changes in that comparison.

The profile manifest check passed for the twelve package locks. Eight applicable release-contract tests passed, including profile guidance and preservation of failed proof obligations. The installation-only test for a full server was skipped. In the engine checkout the source checks use

~~~sh
python -X utf8 -B verification/replay_profile_packages.py --check-manifest
python -X utf8 -B -m unittest discover -s companions/mcp/tests -p test_release_contracts.py -v
~~~

For the second command put companions/mcp/src on the Python path along with Pydantic and jsonschema (tested with jsonschema 4.25.1). We ran the suite in process. There was no installed-server test.

In the project checkout run the five Python commands of §3 with ../RE2-77 in place of ../RE2-76, its own NATIVE, and fresh locations for production. The same 50 direct references, 100 altered examples and 15 composition reviews passed. We then replayed [the planes](PLANE-SWITCHES.md#9-reproduction-and-formal-scope), [the ruling resolution](RULING-RESOLUTION.md#9-verification-and-background) and [the common-reflection tests](RELATIVE-CENTRES.md#8-formal-scope-and-replay) by the same substitutions, both production and review. For every application compare the two directory trees by relative file name and raw content. Counts of identical files were 10 for the pencil calculation, 23 for the web, 10 for the planes, 3 for the ruling resolution and 80 for the reflection test. All 126 compared files agreed byte for byte.

A new application of this revision is [the two deletion operators](INERTIA.md#10-exact-arithmetic-and-formal-scope). When the list of dual witnesses for one comparison was too large for inline delivery, the calculation split it into ranks of the two integer matrices after verifying their composition. Both ranks must have independent certificates. An omitted reply is never used as evidence for a rank.
