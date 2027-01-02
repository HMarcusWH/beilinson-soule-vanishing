# Reading guide

The 35 manuscripts span 524 pages. These are research drafts for review. The conjecture remains open. The [handover](../HANDOVER.md) distinguishes paper arguments, formal theorems, exact examples and open implications.

[January papers](#january-manuscripts) · [Arithmetic and projective cycles](#arithmetic-and-projective-cycles) · [Rational configurations](#rational-configurations) · [Flags](#flags-and-correspondences) · [Elliptic geometry](#elliptic-geometry) · [Stable algebra](#stable-algebra-and-higher-weights)

## January manuscripts

The four manuscripts total 88 pages. The [PDF inspection](../REPRODUCING.md#papers-and-historical-records) checks their page counts and pinned repository links. The [January catalogue](january.csv) records the PDF and TeX digests, page counts and companion guides. The [joint proof record](../checks/2027-01-01-transport/) identifies the Lean statements checked for this release.

| Manuscript | Main result | Files |
| --- | --- | --- |
| [Filling word functions on parallel arrows](../ongoing/six-point/transport/words/Filling-word-functions.pdf) | Coefficient extension, flag and conjugacy criteria for diagram pairs | [TeX](../ongoing/six-point/transport/words/Filling-word-functions.tex) · [Guide](../ongoing/six-point/transport/words/) |
| [Local fillings](../ongoing/six-point/transport/jets/Local-fillings.pdf) | One local tower per input, lifting by syzygies, logarithmic obstruction on curves | [TeX](../ongoing/six-point/transport/jets/Local-fillings.tex) · [Guide](../ongoing/six-point/transport/jets/) |
| [Trilogarithm specialization](../ongoing/six-point/transport/trilogarithm/Specialization.pdf) | The 22-term relation specializes at all places, giving a retraction on the differential kernel | [TeX](../ongoing/six-point/transport/trilogarithm/Specialization.tex) · [Guide](../ongoing/six-point/transport/trilogarithm/) |
| [Bounded-rank cycles](../ongoing/six-point/transport/paper/Bounded-rank-cycles.pdf) | One ordinary cycle test per weight, signed bases and support bounds | [TeX](../ongoing/six-point/transport/paper/Bounded-rank-cycles.tex) · [Section map](../ongoing/six-point/transport/paper/) |

Start with the [January proof map](../JANUARY.md) for what is formalized and the [module index](../ongoing/six-point/MODULES.md) for individual Lean files. [Typesetting instructions](../REPRODUCING.md#building-the-manuscripts) cover the figures, required fonts and separate headers. The supplied [amplification materials](../ongoing/six-point/transport/amplification/) and [curve brief](../ongoing/six-point/transport/jets/Universal-exclusion.md) are separate research inputs. These files live with the active work and do not affect the frozen reading copies below.

## Earlier reading copies

There are 31 archived reading copies in this directory. The entries link to reading copies, the TeX source and the project that records the evidence. The separate [bibliographic table](index.csv) gives repository-relative paths and the locations of the identical archived PDFs. For the ten supplied notes and replays see [contributions](../contributions/README.md).

For the inherited weight-two manuscript and its source see [the foundation paper](../foundation/source/paper/weight-two.pdf) and [the original TeX](../foundation/source/paper/weight-two.tex). The foundation also includes the [campaign reports](../foundation/source/CAMPAIGNS.md).

## Arithmetic and projective cycles

For a review of the December proofs, see [the one-prime argument and support estimate](../ongoing/one-prime/README.md) and [the seven-column reduction](../ongoing/finite-enlargement/Seven-columns.md). The [replay record](../checks/2026-12-30-enlargement/README.md) lists the exact tests and their limits.

| Manuscript | Files |
| --- | --- |
| [One extra prime for split projective groups](BS-One-Prime.pdf) | [TeX](../contributions/one-prime/paper.tex) · [Supplied replay](../contributions/one-prime/README.md) |
| [Killing projective classes by adjoining one generator](BS-Finite-Enlargement.pdf) | [TeX](../contributions/finite-enlargement/paper.tex) · [Supplied replay](../contributions/finite-enlargement/README.md) |
| [Five changes suffice for fifty-six relations](BS-Five-Bridges.pdf) | [TeX](../contributions/five-bridges/paper.tex) · [Supplied replay](../contributions/five-bridges/README.md) |
| [Three places and the graph of projective pairs](BS-Three-Place-Descent.pdf) | [TeX](../contributions/three-place/BS-Three-Place-Descent.tex) · [Supplied replay](../contributions/three-place/README.md) |
| [A minimum of 56 new relations for a fixed 192-pentad input](Fifty-six.pdf) | [TeX](../projects/fifty-six/main.tex) · [Project](../projects/fifty-six/README.md) |
| [Holonomy, product of local trees and the apartment map](Loop-gluing.pdf) | [TeX](../projects/loop-gluing/main.tex) · [Project](../projects/loop-gluing/README.md) |
| [Two cancellations and signed lifts in rational weight two](Signed-lifts.pdf) | [TeX](../projects/structural-replay-iii/main.tex) · [Project](../projects/structural-replay-iii/README.md) |

## Rational configurations

| Manuscript | Files |
| --- | --- |
| [Relations between sums of fifteen symbols](Six-tuples.pdf) | [TeX](../projects/six-tuples/main.tex) · [Project](../projects/six-tuples/README.md) |
| [Paired configurations and two permutations](Paired-configurations.pdf) | [TeX](../projects/paired-configurations/main.tex) · [Project](../projects/paired-configurations/README.md) |
| [Height and independent marked configurations](Height-obstruction.pdf) | [TeX](../projects/height-obstruction/main.tex) · [Project](../projects/height-obstruction/README.md) |
| [Bounding representatives of norm one](Cubic-bound.pdf) | [TeX](../projects/cubic-bound/main.tex) · [Project](../projects/cubic-bound/README.md) |
| [Norm-one symbols in weight two](Norm-one-symbols.pdf) | [TeX](../projects/norm-one-symbols/main.tex) · [Project](../projects/norm-one-symbols/README.md) |
| [Projective lifts on enlarged supports](Simultaneous-lifts.pdf) | [TeX](../foundation/papers/Simultaneous-lifts/main.tex) · [Project](../foundation/README.md) |
| [Two moving letters in a projective complex](Projective-stars.pdf) | [TeX](../foundation/papers/Projective-stars/main.tex) · [Project](../foundation/README.md) |
| [Two rational resolutions and moving symbols](Rational-descent.pdf) | [TeX](../foundation/papers/Rational-descent/main.tex) · [Project](../foundation/README.md) |

## Flags and correspondences

| Manuscript | Files |
| --- | --- |
| [Changing the completion of a symplectic flag](Two-completions.pdf) | [TeX](../projects/two-completions/main.tex) · [Project](../projects/two-completions/README.md) |
| [A single symplectic correspondence for the curve obstruction](One-correspondence.pdf) | [TeX](../projects/one-correspondence/main.tex) · [Project](../projects/one-correspondence/README.md) |
| [Symplectic flags and the weight-two obstruction](Symplectic-flags.pdf) | [TeX](../projects/symplectic-flags/main.tex) · [Project](../projects/symplectic-flags/README.md) |
| [Polynomial flags and congruence loops](Polynomial-flags.pdf) | [TeX](../projects/polynomial-flags/main.tex) · [Project](../projects/polynomial-flags/README.md) |

## Elliptic geometry

| Manuscript | Files |
| --- | --- |
| [Mixed marked lifts and quartic fillings](Quartic-fillings.pdf) | [TeX](../foundation/source/roadmap/mixed-paper/main.tex) · [Project](../foundation/README.md) |
| [Finite lifts for marked cubic fibres](Finite-marked-lifts.pdf) | [TeX](../foundation/papers/Finite-marked-lifts/main.tex) · [Project](../foundation/README.md) |
| [Angular corrections on an elliptic curve](Angles-and-reflections.pdf) | [TeX](../foundation/papers/Angles-and-reflections/main.tex) · [Project](../foundation/README.md) |
| [Marked pencils and resolutions by rulings](Plane-models.pdf) | [TeX](../foundation/papers/Plane-models/main.tex) · [Project](../foundation/README.md) |
| [Normal derivatives and cubic inertia](Rational-inertia.pdf) | [TeX](../foundation/papers/Rational-inertia/main.tex) · [Project](../foundation/README.md) |
| [Moving the centre in a marked configuration](Moving-the-centre.pdf) | [TeX](../projects/structural-replay-ii/papers/Moving-the-centre.tex) · [Project](../projects/structural-replay-ii/README.md) |
| [Exterior relations on curve fields](Exterior-relations.pdf) | [TeX](../projects/exterior-relations/main.tex) · [Project](../projects/exterior-relations/README.md) |
| [Exterior relations and the homology of projective patches](Exterior-webs.pdf) | [TeX](../foundation/papers/Exterior-webs/main.tex) · [Project](../foundation/README.md) |

## Stable algebra and higher weights

| Manuscript | Files |
| --- | --- |
| [Adams weights on stable primitive homology](Stable-weights.pdf) | [TeX](../projects/lean-k-theory/paper/main.tex) · [Project](../projects/lean-k-theory/README.md) |
| [Semisimple detection and a rational function test](Semisimple-detection.pdf) | [TeX](../foundation/papers/Semisimple-detection/main.tex) · [Project](../foundation/README.md) |
| [Signed words and the rank of a filling](Signed-words-and-finite-rank.pdf) | [TeX](../foundation/papers/Signed-words-and-finite-rank/main.tex) · [Project](../foundation/README.md) |
| [A relative simplex for a rational group cycle](One-relative-simplex.pdf) | [TeX](../foundation/papers/One-relative-simplex/main.tex) · [Project](../foundation/README.md) |
