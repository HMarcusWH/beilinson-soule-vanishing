# Finite enlargement, verification and reduction to seven words

Read the [eleven-page manuscript](../../papers/BS-Finite-Enlargement.pdf) and the [supplied replay guide](../../contributions/finite-enlargement/README.md) first. This directory adds a method for replacing words, two executable certificates, extra checks on marked cubes and a Lean companion. The [run record](../../checks/2026-12-30-enlargement/README.md) separates these checks from the [one-prime experiments](../../contributions/one-prime/README.md).

## What the two tests show

Here $Z_2$ means closed alternating pairs of projective points with rational coefficients. For the two lattices in the manuscript the old four-dimensional cycle spaces have dimensions 80 and 134. One new generator suffices in each example to kill the entire old image. The homological interpretation uses the paper's action and comparison arguments. Independent projective checks concern the particular nonzero inputs encoded in the two files named `square.json`.

| Test | Function field | Gaussian |
| --- | ---: | ---: |
| Splitting field | $\mathbb F_{49}(t)$ | $\mathbb Q(i)$ |
| Old slots / added slot code | 16 / 9 | 22 / 45 |
| Old four-cells / boundary rank | 256 / 176 | 480 / 346 |
| Marked rows / maximum search depth | 4,096 / 6 | 7,680 / 4 |
| Old relations | 312 | 1,705 |
| Supplied circuit words / square words | 672 / 157 | 5,154 / 417 |
| Retained square words | **7** | **7** |
| Total boundary equations after substitution | 319 | 1,712 |
| Transport rows including the added slot | 17 | 23 |

[Seven columns suffice](Seven-columns.md) proves optimality **for integral generation of all supplied square columns relative to the old words and fixed slots**. The two programs [functions.json](functions.json) and [gaussian.json](gaussian.json) let the verifier check these identities without expanding millions of coefficients. The minimum for solving one rational input is a different question. The [56-relation example](../../papers/Fifty-six.pdf) uses another group and another optimization problem.

## From the marked calculation to a filling

Write $i$ for inclusion of old cells. The signed prism satisfies $\partial P_4=P_3\partial-iL_4$. On the finite marked set, $L_4$ is the sum of identity minus permutation operators. If $L_4x=0$, the sum of squared displacement norms is zero, so every permutation fixes $x$. A path to a mark of opposite sign forces the value at the initial mark to vanish. [check_markings.py](check_markings.py) checks the marked action against the signed operator, follows the paths and tests the corner signs. The independent [whole-space check](../../contributions/finite-enlargement/whole.py) and [Gaussian check](../../contributions/finite-enlargement/rational/whole.py) use exact ranks and integer images.

Once $L_4$ preserves the old finite-dimensional cycle space and is injective there, solve $L_4x=z$ in that space. Then $\partial(-P_4x)=iz$. [solve.py](../../contributions/finite-enlargement/solve.py) starts from old cycle data. It also accepts a custom sparse cycle in the specified enumeration. The default tests took 23 and 44 iterations. This operation differs from rewriting an existing Fox solution, which is what the seven-word substitution does.

## Reproduce from the repository root

Use Python 3.12 with assertions enabled. These commands use the standard library.

```sh
python -IB contributions/finite-enlargement/run.py
python -IB ongoing/finite-enlargement/check_markings.py
python -IB ongoing/finite-enlargement/derive.py
python -IB ongoing/finite-enlargement/verify_seven.py
```

The generator compares both programs byte for byte. The independent verifier reconstructs the exchanges from projective matrices via [direct.py](../../contributions/finite-enlargement/direct.py). It rejects a changed sign and dropping any of the seven seeds. To materialize and verify the full replacements, run the following command using a fresh output directory. Without `--out` it uses a temporary directory. Add `--case functions` or `--case gaussian` to restrict the run.

```sh
python -IB ongoing/finite-enlargement/expand.py --out ../seven-output
```

The two expanded JSON files total about 160 MB. Allow several GB of memory and additional time for direct projective verification. The repository stores the programs and [expected digests](../../checks/2026-12-30-enlargement/expanded.log). Regeneration of the original bases and all original certificates uses `python -IB contributions/finite-enlargement/run.py --rebuild` with SymPy 1.14.0.

## Lean scope

[EnlargementAudit.lean](lean/EnlargementAudit.lean) names the 21 checked theorems. Read the [printed statements](statements.txt), [axiom report](lean.log), [build output](build.log) and [export checks](audit.log) together.

| Module | What is proved, given the listed hypotheses |
| --- | --- |
| [MarkedEnergy](lean/Research/MarkedEnergy.lean) | The energy identity, invariance, propagation along paths and injectivity with a sign reversal |
| [CyclePrism](lean/Research/CyclePrism.lean) and [PrismFill](lean/Research/PrismFill.lean) | Preimages on cycles, the prism boundary, its scaled form, closed corrections and column replacement |
| [ConnectingPairs](lean/Research/ConnectingPairs.lean) | Surjectivity, a kernel description and vanishing using given exactness data |
| [TransferEnergy](lean/Research/TransferEnergy.lean) | The norm calculation and vanishing under a supplied reversal condition |
| [ColumnLabels](lean/Research/ColumnLabels.lean) | An additive translation-invariant label bounds the number of additional generators from below |

From the [Lean project root](lean/) use Lean 4.35.0 and the pinned Lake manifest.

```sh
lake exe cache get
lake build EnlargementAudit
lake env lean EnlargementAudit.lean
python -IB check_enlargement.py ../../../../enlargement-export
```

The last command needs `leanexport`, `nanoda_bin` and `leanchecker-paranoid` on the path. See the [tool notes](../../REPRODUCING.md). The Lean files do not construct the arithmetic tree actions, the comparison exact sequences or the parity labels for the two specific groups. The concrete ranks, the seven-word programs and the finite actions are checked by Python. The quaternionic theorem and the split one-prime theorem remain paper arguments for review.
