# Exterior relations on curve fields

30 December 2026 · Research companion

The proof in `main.pdf` is on paper. Its TeX source is `main.tex`. The bound applies to any finite irreducible sum of alternating tensors on multiplicative groups of curve fields modulo constants in characteristic zero. It gives a constraint on projective cycles. The remaining vanishing assertion is open here, even in transcendence degree one.

## Cross-checks against the three repositories

* [math proves the rank formula for rectangular blocks](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MatrixApprox/Factor.lean#L416-L436) with two-sided factorizations. [gln proves the square-block version](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/LinearAlgebra/JordanTypes/BlockKroneckerRanks.lean#L15-L53) by identifying the kernel, then using rank-nullity. We use a rectangular diagonal presentation twice, including when its tensor summands become zero after a projection. The additional estimate on a sum with common source and target is Lemma 2.1.
* [zeta-23-lean splits a residual space by strict dimension drop](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/Zeta23Arithmetic/Research/Step4Compression/Continuation/M35InvariantSplit.lean#L68-L122) under unitarity. The decomposition needed here works over arbitrary fields without a Hermitian form. Lemma 2.2 uses supports in a tensor basis and accounts for the dimension loss at each merger.
* [math uses connected occurrences in a tree of bags](https://github.com/HMarcusWH/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/TreewidthL1/Anchors.lean#L342-L405). [gln obtains an image-kernel equality at a system of vertices](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/AbsoluteGrothendieckConjecture/ProPTrees/RankCount/RankChain.lean#L107-L126) using its own hypotheses on a pro-p tree and surface groups. In Theorem 6.1 a cut is defined by the signed sum of the actual four-faces. Two branches with the same cut have opposite signs. The point that needs a proof is existence of a five-chain with that boundary over a small field. We specialize a finite identity over the algebraic closure of the cut field.
* [The crossing rule in zeta-23-lean is an interface](https://github.com/HMarcusWH/zeta-23-lean/blob/f2df1d937f1da73bd216174cf21344da90aeea81/research/S5Transfer/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean#L66-L82). It is a proposition about modular approximations. It does not assert an exact crossing replacement in this complex. In particular we do not assume any bound on the width of all projective cycles.

## Independent finite checks

The replay takes 33 instances of Section 5 with dimensions from 2 through 20. It checks five ranks on each. It uses [Riemann-Encabulator-2 alpha.12](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/9f10857a158088fe0bf6ec92f1fdf58dbdb9749c) at commit `9f10857a158088fe0bf6ec92f1fdf58dbdb9749c`. Production used the native executable. Review disables it and the external linear solver, reconstructs all matrices, verifies the certificates with the Python checker, and tests rejection after a sign change in every input. Both paths use exact rational numbers. The proof of Theorem 1.1 uses no finite computation.

For the first variable the divisor basis is given by the classes of x and 1−x. On introducing an independent y to expand the symbol at x, append y, 1−y and x−y. These three classes are independent modulo the older field, by the orders at 0, 1 and x on the y-line. Thus the array used by the script encodes the full exterior relation. The tangent line is represented by d log x at the selected point. Before computing a power, we scale each tangent vector to relatively prime integral coordinates. All coordinate monomials of the given degree are retained, omitting only zero rows. The ranks are unchanged.

Each line of `make.log` and `recheck.log` gives the expansion rule, transcendence degree d, number of symbols, rank of the exterior columns, and ranks of the first four powers of the tangent lines. The expected row after the rule and d is

```text
3d−1    3d−2    d    2d−1    3d−2    3d−1
```

The rule `line` continues at the last new variable. The rule `breadth` expands the earliest term still available, `nested` the newly inserted product, and `varied` a deterministic index. Nested examples stop at d = 8. The other three rules reach d = 20.

## Reproduction

Use an environment with the Python requirements of the pinned RE2 companion. From the directory of this file, replace the path to the checkout in these commands. The first run uses the supplied certificates. Production requires a new output directory.

```sh
python -X utf8 -IB extremal.py --engine ../RE2-77 --out certificates --replay
python -X utf8 -IB extremal.py --engine ../RE2-77 --out fresh --native /path/to/encabulator-mcp-native
tectonic --untrusted main.tex
```

The optional identification of D with the weight-two K-group on the last page uses the external comparison cited there. The arguments on the space of relations and the splitting of projective cycles are independent of this identification. The companion note `WEB-RIGIDITY.md` is included to explain the earlier two-variable argument. Its relative repository links refer to the larger research archive.
