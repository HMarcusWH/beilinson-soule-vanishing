# Stable homology, local tests and word functions

[Current handover](../../../HANDOVER.md) · [January results](../../../JANUARY.md) · [Lean index](../../../checks/2027-01-01-transport/theorems.tsv) · [Reproduction](../../../checks/2027-01-01-transport/) · [Methods](Sources.md)

| Problem | Starting point | Main limitation |
| --- | --- | --- |
| Filling a normalized function on a free group | [Word functions](words/) · [Flag construction](../WordFlag.lean) | Matrix coefficients always extend. Passing to characters needs more. |
| Detecting a boundary from one closed point | [Local fillings](jets/) · [Tower criterion](../JetTest.lean) | The filling sizes must stay bounded across all powers. |
| Weight two and the rational line | [Trilogarithm specialization](trilogarithm/) · [Retraction](../TrilogLine.lean) | The retraction may have a kernel. |
| Ordinary cycles in one degree per weight | [Bounded-rank cycles](paper/) · [Formal tests](../EdgeTests.lean) | The universal boundary implication is open. |

## Other proof guides

* **Cycles and ranks.** [One degree per weight](Degrees.md) · [One input over finite fields](Finite.md) · [Degree four](Plane.md) · [Configuration tests](Configurations.md) · [Removing the top rank](Rank.md) · [Quadratic support test](Newton.md) · [Fixed ranks](Stability.md) · [One-cycle reduction](OneCycle.md) · [Diagonal image and Adams weights](Torus.md)
* **Signed bases and groups.** [Separately cancelling cycles](Trades.md) · [Short spectral witnesses](Spectra.md) · [Finite coefficient spaces and covers](Colours.md) · [Signed bases](Comparison.md) · [Two lists and one finite group](FiniteMoves.md) · [Infinite groups and projection](Routes.md) · [Invariant flags](Flags.md) · [Weight detection](Weights.md) · [Lean entry point](../PolarCircuits.lean)
* **Further tests.** [Amplification](amplification/) · [Index pairing](Index.md) · [Independent outputs](Independent.md) · [Free and virtually free cases](../AnchorVirtual.lean) · [Independent embeddings](Control.md)

## Which groups carry a surviving class?

The main object here is a **component of a finite labelled graph**, built from the given chains. Its loop labels generate a subgroup, possibly infinite. One component in each test must have nonzero homology image even after stabilization and removal of the diagonal image. The result holds with no bound on input size.

## Two different support tests

Write $s_z,s_a,s_b$ for collected support of the cycle, primitive witness and exterior witness. For degree $d\ge4$ put $h(d)=\max(4,d/2+1)$ in even degree and $h(d)=1$ in odd degree.

* [Small diagonal](../AnchorBudget.lean) gives an explicit filling in the original group if $s_a<2(d-4)+3(h(d)+d)$. In degree four this covers every $s_a\le23$, with no bound on the other two supports. In particular it closes $(4,16,2)$.
* [The fixed-rank bounds](../AnchorSupport.lean) give the logarithmic estimate through **total support 29** over all weights in the [fixed-rank test](../Growth.md). No change of representatives or output rank is charged to that statement.
* [Clean stable circuits](../AnchorCircuits.lean) in degree four with nonzero stable class must have $s_z\ge4, s_a\ge24, s_b\ge16$, hence total support at least **44**. Cleaning can enlarge supports. The latter bound does not give a theorem for every original input through 43.

The numbers are necessary conditions. No actual first surviving support profile is asserted.

## What to compute from an input

Use a witness $x$ in a group $H$ and a subgroup $U$. For the primitive witness use the diagonal and each factor of $G\times G$. For the exterior witness use any [separating subgroup](../SubgroupLayers.lean), in both orders of the images.

1. In a $(d+1)$-simplex with $d+2$ distinct entries, find a right coset of $U$ containing exactly $d$ of them. Call this set $E$ and the two outsiders $a,b$. For $d\ge3$ the coset is unique. The two sets $Ea^{-1},Eb^{-1}$ are the [panels](../AnchorPanels.lean). Collect them as **sets**, including both views.
2. Remove a panel if one of its $(d-1)$-subsets occurs in no other panel. If the original family has fewer than $2d$ panels, or if this removal empties it, the target bounds. The small-family proof uses [the ridge count](../AnchorGap.lean), [right translations of almost the whole support](../AnchorRatios.lean) and [averaging](../AnchorOrbit.lean). The open issue concerns families that survive these tests.
3. Independently of peeling, take the right cosets $Uva^{-1},Uvb^{-1}$ for $v\in E$ as the ends of an edge labelled $ab^{-1}$. Use the inverse on reversal. Include self-loops and parallel edges. A spanning tree in each component gives generators by comparing the labels of the two paths to an endpoint. [Walk](../AnchorPaths.lean) uses all paths, so the Lean result needs no particular tree algorithm.
4. For a primitive direction, map that component's loop group back to $G$ by the indicated projection. For either exterior direction retain it in the ambient group. [Detection](../AnchorDetection.lean) works modulo every subspace containing the boundaries. [Dying](../AnchorDying.lean) tests eventual boundaries of all cycles, including nonprimitive ones. One component must have a cycle whose image survives every padding. Its support is at most $s_x\,\mathrm{flowCost}(d+1)$.
5. This must remain true on **every finite-index subgroup of that component image**, with the bound multiplied by the index. [Virtual vanishing](../AnchorVirtual.lean) proves that a single direction whose every component image is virtually free suffices to fill. In particular, infinite loop groups need not be an obstruction.

The proof of Step 4 uses [a raw lift](../AnchorFlow.lean), [local coordinate changes](../AnchorGauges.lean), [subgroup retraction](../AnchorTransport.lean) and a [component decomposition](../AnchorSplit.lean). The crucial correction subtracts the same constant chain from each component before summing. Neither primitivity of the individual components nor stabilization at a prescribed rank is assumed.

## Removing the diagonal image

[The diagonal weight argument](Torus.md) works even if no individual contribution is primitive. It suffices that the sum is primitive after inclusion. [Removing the upper off-diagonal entries](Flags.md) shows that a detecting component cannot be virtually triangularizable.

## What is left

[PolarCircuits.all_iff](../PolarCircuits.lean#L134) is an equivalence with the repository's stable primitive vanishing proposition. It tests the actual weight after removal of any linear subspace that misses the original direction. Its right side is open. A proof still has to fill every surviving integral circuit over algebraic closures of finitely generated fields, after some finite padding. There is also an external comparison with rational Quillen K-theory and Adams operations.

The [control family](Control.md) explains why an argument using only two separated abstract embeddings and the primitive identity cannot give the desired contradiction. An argument for the actual exterior square must use more structure. The [finite-field test](../StableBounds.lean) remains an alternative.
