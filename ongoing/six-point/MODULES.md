# Lean modules by topic

[Start here](README.md) · [Proof map](../../JANUARY.md) · [Theorem index](../../checks/2027-01-01-transport/theorems.tsv) · [Build instructions](../../REPRODUCING.md#january-proof-extension)

The extension contains **646 files** and **3,379 indexed public theorems**. The counts exclude private helpers, the base project and Mathlib. Topics follow the joint audit order. Each table lists direct imports within this extension.

For a file and line number, search a theorem name or part of a filename from the repository root.

```sh
python -IB tools/transport_index.py --find WordConjugacy
```

## Topics

| Topic | Files | Theorems | Reading |
| --- | ---: | ---: | --- |
| [Six-point support and stable witnesses](#six-point-support-and-stable-witnesses) | 21 | 139 | [Guide](Stable.md) |
| [Rank descent and circuit bounds](#rank-descent-and-circuit-bounds) | 32 | 149 | [Guide](Circuits.md) |
| [Separated circuits and padding](#separated-circuits-and-padding) | 29 | 115 | [Guide](Full.md) |
| [Panels and support bounds](#panels-and-support-bounds) | 22 | 129 | [Guide](transport/README.md#two-different-support-tests) |
| [Loop groups and transport](#loop-groups-and-transport) | 15 | 67 | [Guide](transport/README.md#what-to-compute-from-an-input) |
| [Grids and diagonal images](#grids-and-diagonal-images) | 23 | 175 | [Guide](transport/Torus.md) |
| [Shears and invariant flags](#shears-and-invariant-flags) | 12 | 66 | [Guide](transport/Flags.md) |
| [Weight detection and products](#weight-detection-and-products) | 37 | 265 | [Guide](transport/Weights.md) |
| [From witnesses to one ordinary cycle](#from-witnesses-to-one-ordinary-cycle) | 7 | 40 | [Guide](transport/OneCycle.md) |
| [Frames and fixed ranks](#frames-and-fixed-ranks) | 31 | 160 | [Guide](transport/Stability.md) |
| [Projectors by finite differences](#projectors-by-finite-differences) | 11 | 59 | [Guide](transport/Newton.md) |
| [Removing the top rank](#removing-the-top-rank) | 15 | 77 | [Guide](transport/Rank.md) |
| [Configurations and rank descent](#configurations-and-rank-descent) | 33 | 172 | [Guide](transport/Configurations.md) |
| [The projective plane and degree four](#the-projective-plane-and-degree-four) | 33 | 170 | [Guide](transport/Plane.md) |
| [Finite fields and specialization](#finite-fields-and-specialization) | 8 | 41 | [Guide](transport/Finite.md) |
| [Independent outputs](#independent-outputs) | 20 | 72 | [Guide](transport/Independent.md) |
| [Relative chains and products](#relative-chains-and-products) | 19 | 86 | [Guide](transport/amplification/) |
| [Index pairing](#index-pairing) | 43 | 258 | [Guide](transport/Index.md) |
| [One degree per weight](#one-degree-per-weight) | 6 | 33 | [Guide](transport/Degrees.md) |
| [Coinvariants and finite diagrams](#coinvariants-and-finite-diagrams) | 24 | 118 | [Guide](transport/Comparison.md) |
| [Signed bases](#signed-bases) | 30 | 147 | [Guide](transport/Comparison.md) |
| [Configurations and homology](#configurations-and-homology) | 12 | 64 | [Guide](transport/Comparison.md) |
| [Matching two lists](#matching-two-lists) | 16 | 61 | [Guide](transport/FiniteMoves.md) |
| [Subgroups and face matches](#subgroups-and-face-matches) | 12 | 50 | [Guide](transport/Routes.md) |
| [Cofactors and finite covers](#cofactors-and-finite-covers) | 23 | 71 | [Guide](transport/Colours.md) |
| [Sheets and coefficient spaces](#sheets-and-coefficient-spaces) | 27 | 87 | [Guide](transport/Colours.md) |
| [Trace and spectral tests](#trace-and-spectral-tests) | 26 | 88 | [Guide](transport/Spectra.md) |
| [Separate face cancellation](#separate-face-cancellation) | 8 | 76 | [Guide](transport/Trades.md) |
| [Trilogarithm specialization](#trilogarithm-specialization) | 12 | 185 | [Guide](transport/trilogarithm/) |
| [Local fillings](#local-fillings) | 22 | 76 | [Guide](transport/jets/) |
| [Word functions](#word-functions) | 17 | 83 | [Guide](transport/words/) |

## Six-point support and stable witnesses

[Read the guide](Stable.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [Descent](Descent.lean) | 4 | — |
| [Patterns](Patterns.lean) | 4 | — |
| [Tensor](Tensor.lean) | 8 | — |
| [Cone](Cone.lean) | 13 | — |
| [Progression](Progression.lean) | 4 | [Cone](Cone.lean) |
| [Coset](Coset.lean) | 3 | [Progression](Progression.lean) |
| [Elimination](Elimination.lean) | 16 | — |
| [SmallBudget](SmallBudget.lean) | 17 | [Elimination](Elimination.lean) |
| [Four](Four.lean) | 10 | [SmallBudget](SmallBudget.lean) |
| [Threshold](Threshold.lean) | 3 | — |
| [Abelian](Abelian.lean) | 11 | — |
| [Growth](Growth.lean) | 6 | [Tensor](Tensor.lean), [Progression](Progression.lean), [Abelian](Abelian.lean), [Elimination](Elimination.lean), [Threshold](Threshold.lean) |
| [Residue](Residue.lean) | 6 | — |
| [Closed](Closed.lean) | 1 | [Residue](Residue.lean) |
| [Approximation](Approximation.lean) | 1 | [Residue](Residue.lean) |
| [PatternTransfer](PatternTransfer.lean) | 4 | [Abelian](Abelian.lean) |
| [WitnessTransfer](WitnessTransfer.lean) | 3 | [PatternTransfer](PatternTransfer.lean), [Residue](Residue.lean), [Growth](Growth.lean) |
| [Restriction](Restriction.lean) | 6 | [Growth](Growth.lean) |
| [Compact](Compact.lean) | 10 | [Restriction](Restriction.lean), [PatternTransfer](PatternTransfer.lean), [Residue](Residue.lean), [WitnessTransfer](WitnessTransfer.lean), [Closed](Closed.lean) |
| [Specialize](Specialize.lean) | 4 | [Compact](Compact.lean) |
| [Equivalence](Equivalence.lean) | 5 | [Approximation](Approximation.lean), [Specialize](Specialize.lean) |

## Rank descent and circuit bounds

[Read the guide](Circuits.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [KernelPrism](KernelPrism.lean) | 2 | [Cone](Cone.lean) |
| [WedgeKernel](WedgeKernel.lean) | 2 | — |
| [Scalar](Scalar.lean) | 4 | [Growth](Growth.lean) |
| [Range](Range.lean) | 6 | [Equivalence](Equivalence.lean), [KernelPrism](KernelPrism.lean), [WedgeKernel](WedgeKernel.lean), [Scalar](Scalar.lean), [Four](Four.lean), [Coset](Coset.lean) |
| [Simultaneous](Simultaneous.lean) | 5 | [Range](Range.lean) |
| [Pencil](Pencil.lean) | 2 | [Elimination](Elimination.lean) |
| [PencilWitness](PencilWitness.lean) | 1 | [Pencil](Pencil.lean) |
| [RankDrop](RankDrop.lean) | 3 | [SmallBudget](SmallBudget.lean) |
| [StablePencil](StablePencil.lean) | 8 | [Tensor](Tensor.lean), [PencilWitness](PencilWitness.lean), [RankDrop](RankDrop.lean) |
| [Degenerate](Degenerate.lean) | 9 | [Cone](Cone.lean) |
| [Diagonal](Diagonal.lean) | 21 | [SmallBudget](SmallBudget.lean), [Degenerate](Degenerate.lean) |
| [Components](Components.lean) | 4 | [Diagonal](Diagonal.lean) |
| [Sharp](Sharp.lean) | 6 | [Diagonal](Diagonal.lean) |
| [TwoCycle](TwoCycle.lean) | 7 | [Degenerate](Degenerate.lean), [Progression](Progression.lean) |
| [FaceCount](FaceCount.lean) | 5 | [Cone](Cone.lean) |
| [Retraction](Retraction.lean) | 2 | [Range](Range.lean), [Diagonal](Diagonal.lean) |
| [ThreeCycle](ThreeCycle.lean) | 1 | [TwoCycle](TwoCycle.lean) |
| [TopLayer](TopLayer.lean) | 5 | [Sharp](Sharp.lean) |
| [GoodPairs](GoodPairs.lean) | 2 | [WedgeKernel](WedgeKernel.lean) |
| [Torus](Torus.lean) | 3 | — |
| [WedgeOverlap](WedgeOverlap.lean) | 2 | [GoodPairs](GoodPairs.lean), [Torus](Torus.lean) |
| [Overlap](Overlap.lean) | 10 | [Retraction](Retraction.lean) |
| [DualOverlap](DualOverlap.lean) | 1 | [Overlap](Overlap.lean) |
| [Gauge](Gauge.lean) | 6 | [Overlap](Overlap.lean) |
| [ImageRange](ImageRange.lean) | 4 | [WedgeOverlap](WedgeOverlap.lean), [DualOverlap](DualOverlap.lean), [Gauge](Gauge.lean), [Restriction](Restriction.lean) |
| [RepeatedExterior](RepeatedExterior.lean) | 1 | [Four](Four.lean), [Diagonal](Diagonal.lean) |
| [Singleton](Singleton.lean) | 2 | [Retraction](Retraction.lean), [FaceCount](FaceCount.lean) |
| [ExteriorCut](ExteriorCut.lean) | 5 | [ImageRange](ImageRange.lean), [Singleton](Singleton.lean), [RepeatedExterior](RepeatedExterior.lean), [Simultaneous](Simultaneous.lean) |
| [ZeroExterior](ZeroExterior.lean) | 2 | [ImageRange](ImageRange.lean), [Singleton](Singleton.lean), [Simultaneous](Simultaneous.lean) |
| [MixedFaces](MixedFaces.lean) | 7 | [Diagonal](Diagonal.lean) |
| [Relabel](Relabel.lean) | 2 | [Retraction](Retraction.lean) |
| [WitnessRange](WitnessRange.lean) | 9 | [Simultaneous](Simultaneous.lean), [TopLayer](TopLayer.lean), [ThreeCycle](ThreeCycle.lean), [MixedFaces](MixedFaces.lean) |

## Separated circuits and padding

[Read the guide](Full.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [Fresh](Fresh.lean) | 2 | [Diagonal](Diagonal.lean), [Abelian](Abelian.lean) |
| [FreshCircuits](FreshCircuits.lean) | 5 | [Fresh](Fresh.lean), [Torus](Torus.lean), [WedgeKernel](WedgeKernel.lean) |
| [CosetColors](CosetColors.lean) | 5 | [FreshCircuits](FreshCircuits.lean), [WitnessTransfer](WitnessTransfer.lean), [Scalar](Scalar.lean) |
| [BiColors](BiColors.lean) | 2 | [CosetColors](CosetColors.lean), [WedgeOverlap](WedgeOverlap.lean) |
| [Avoid](Avoid.lean) | 3 | [BiColors](BiColors.lean) |
| [OddFace](OddFace.lean) | 3 | [Diagonal](Diagonal.lean) |
| [LowTarget](LowTarget.lean) | 6 | [MixedFaces](MixedFaces.lean) |
| [EvenFaces](EvenFaces.lean) | 1 | [FaceCount](FaceCount.lean), [OddFace](OddFace.lean), [LowTarget](LowTarget.lean) |
| [PureCut](PureCut.lean) | 5 | [LowTarget](LowTarget.lean) |
| [FullFaces](FullFaces.lean) | 9 | [PureCut](PureCut.lean) |
| [Fourteen](Fourteen.lean) | 4 | [FullFaces](FullFaces.lean), [TopLayer](TopLayer.lean), [ThreeCycle](ThreeCycle.lean) |
| [HighSources](HighSources.lean) | 4 | [FullFaces](FullFaces.lean) |
| [Seven](Seven.lean) | 2 | [HighSources](HighSources.lean), [EvenFaces](EvenFaces.lean) |
| [Fifteen](Fifteen.lean) | 3 | [Fourteen](Fourteen.lean), [Seven](Seven.lean) |
| [Harmonic](Harmonic.lean) | 5 | [Seven](Seven.lean), [TopLayer](TopLayer.lean) |
| [LowBlock](LowBlock.lean) | 3 | [MixedFaces](MixedFaces.lean), [FaceCount](FaceCount.lean) |
| [Relay](Relay.lean) | 3 | [Relabel](Relabel.lean), [Four](Four.lean) |
| [PureFace](PureFace.lean) | 2 | [OddFace](OddFace.lean) |
| [Orbit](Orbit.lean) | 3 | [Relay](Relay.lean), [OddFace](OddFace.lean), [PureFace](PureFace.lean) |
| [PrivateFace](PrivateFace.lean) | 3 | [PureFace](PureFace.lean), [OddFace](OddFace.lean), [FaceCount](FaceCount.lean), [Four](Four.lean) |
| [OrbitPair](OrbitPair.lean) | 1 | [Orbit](Orbit.lean), [PrivateFace](PrivateFace.lean) |
| [OrbitTail](OrbitTail.lean) | 4 | [OrbitPair](OrbitPair.lean) |
| [PaddedOverlap](PaddedOverlap.lean) | 2 | [ImageRange](ImageRange.lean), [WitnessTransfer](WitnessTransfer.lean) |
| [Stages](Stages.lean) | 7 | [StablePencil](StablePencil.lean), [WitnessTransfer](WitnessTransfer.lean) |
| [StableBounds](StableBounds.lean) | 7 | [Stages](Stages.lean), [Compact](Compact.lean), [Approximation](Approximation.lean) |
| [SubgroupLayers](SubgroupLayers.lean) | 5 | [Diagonal](Diagonal.lean), [FaceCount](FaceCount.lean), [ThreeCycle](ThreeCycle.lean) |
| [Thirteen](Thirteen.lean) | 3 | [PureCut](PureCut.lean), [TopLayer](TopLayer.lean), [LowBlock](LowBlock.lean), [LowTarget](LowTarget.lean), [ThreeCycle](ThreeCycle.lean) |
| [Survivors](Survivors.lean) | 11 | [WitnessRange](WitnessRange.lean), [FaceCount](FaceCount.lean), [Components](Components.lean), [ExteriorCut](ExteriorCut.lean), [ZeroExterior](ZeroExterior.lean), [Orbit](Orbit.lean), [Fifteen](Fifteen.lean), [Harmonic](Harmonic.lean), [OrbitTail](OrbitTail.lean), [FullFaces](FullFaces.lean), [CosetColors](CosetColors.lean), [SubgroupLayers](SubgroupLayers.lean) |
| [FullCircuits](FullCircuits.lean) | 2 | [StableBounds](StableBounds.lean), [Survivors](Survivors.lean), [SubgroupLayers](SubgroupLayers.lean), [Avoid](Avoid.lean), [PaddedOverlap](PaddedOverlap.lean), [PrivateFace](PrivateFace.lean) |

## Panels and support bounds

[Read the guide](transport/README.md#two-different-support-tests) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [AnchorSets](AnchorSets.lean) | 9 | [Diagonal](Diagonal.lean) |
| [AnchorFlow](AnchorFlow.lean) | 16 | [AnchorSets](AnchorSets.lean), [Progression](Progression.lean) |
| [AnchorDifference](AnchorDifference.lean) | 4 | [AnchorFlow](AnchorFlow.lean) |
| [AnchorTarget](AnchorTarget.lean) | 8 | [AnchorDifference](AnchorDifference.lean) |
| [AnchorDiagonal](AnchorDiagonal.lean) | 8 | [AnchorTarget](AnchorTarget.lean) |
| [AnchorCarrier](AnchorCarrier.lean) | 9 | [AnchorFlow](AnchorFlow.lean) |
| [AnchorCore](AnchorCore.lean) | 4 | [AnchorCarrier](AnchorCarrier.lean) |
| [AnchorPanels](AnchorPanels.lean) | 7 | [AnchorCore](AnchorCore.lean), [AnchorDifference](AnchorDifference.lean) |
| [AnchorPeel](AnchorPeel.lean) | 6 | [AnchorPanels](AnchorPanels.lean), [AnchorDiagonal](AnchorDiagonal.lean) |
| [AnchorRatios](AnchorRatios.lean) | 5 | [AnchorCore](AnchorCore.lean) |
| [AnchorOrbit](AnchorOrbit.lean) | 5 | [AnchorRatios](AnchorRatios.lean) |
| [AnchorRidges](AnchorRidges.lean) | 4 | [AnchorCore](AnchorCore.lean) |
| [AnchorGap](AnchorGap.lean) | 4 | [AnchorRidges](AnchorRidges.lean) |
| [AnchorShort](AnchorShort.lean) | 3 | [AnchorOrbit](AnchorOrbit.lean), [AnchorGap](AnchorGap.lean), [AnchorPeel](AnchorPeel.lean) |
| [AnchorCount](AnchorCount.lean) | 8 | [AnchorPeel](AnchorPeel.lean), [Fifteen](Fifteen.lean) |
| [AnchorBudget](AnchorBudget.lean) | 6 | [AnchorCount](AnchorCount.lean), [AnchorShort](AnchorShort.lean), [Seven](Seven.lean) |
| [AnchorExterior](AnchorExterior.lean) | 4 | [AnchorShort](AnchorShort.lean), [SubgroupLayers](SubgroupLayers.lean) |
| [AnchorTop](AnchorTop.lean) | 2 | [AnchorExterior](AnchorExterior.lean), [AnchorBudget](AnchorBudget.lean), [Harmonic](Harmonic.lean) |
| [AnchorClean](AnchorClean.lean) | 2 | [AnchorTop](AnchorTop.lean) |
| [AnchorBoth](AnchorBoth.lean) | 5 | [AnchorClean](AnchorClean.lean), [Avoid](Avoid.lean) |
| [AnchorSupport](AnchorSupport.lean) | 7 | [AnchorBudget](AnchorBudget.lean), [Survivors](Survivors.lean) |
| [AnchorCircuits](AnchorCircuits.lean) | 3 | [AnchorBoth](AnchorBoth.lean), [FullCircuits](FullCircuits.lean) |

## Loop groups and transport

[Read the guide](transport/README.md#what-to-compute-from-an-input) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [AnchorTransport](AnchorTransport.lean) | 4 | [AnchorCarrier](AnchorCarrier.lean) |
| [AnchorLinks](AnchorLinks.lean) | 3 | [AnchorTransport](AnchorTransport.lean), [AnchorPanels](AnchorPanels.lean) |
| [AnchorCharts](AnchorCharts.lean) | 4 | [AnchorLinks](AnchorLinks.lean), [AnchorTarget](AnchorTarget.lean) |
| [AnchorGauges](AnchorGauges.lean) | 6 | [AnchorCharts](AnchorCharts.lean) |
| [AnchorPaths](AnchorPaths.lean) | 9 | [AnchorGauges](AnchorGauges.lean) |
| [AnchorComponent](AnchorComponent.lean) | 4 | [AnchorPaths](AnchorPaths.lean) |
| [AnchorSplit](AnchorSplit.lean) | 2 | [AnchorComponent](AnchorComponent.lean) |
| [AnchorDetection](AnchorDetection.lean) | 4 | [AnchorSplit](AnchorSplit.lean), [AnchorExterior](AnchorExterior.lean) |
| [AnchorDying](AnchorDying.lean) | 4 | [Stages](Stages.lean) |
| [LoopCircuits](LoopCircuits.lean) | 2 | [AnchorCircuits](AnchorCircuits.lean), [AnchorDetection](AnchorDetection.lean), [AnchorDying](AnchorDying.lean) |
| [AnchorCocycle](AnchorCocycle.lean) | 3 | [AnchorTransport](AnchorTransport.lean) |
| [AnchorStraighten](AnchorStraighten.lean) | 6 | [AnchorCocycle](AnchorCocycle.lean) |
| [AnchorNull](AnchorNull.lean) | 5 | [AnchorStraighten](AnchorStraighten.lean) |
| [AnchorTransfer](AnchorTransfer.lean) | 4 | [AnchorTransport](AnchorTransport.lean) |
| [AnchorVirtual](AnchorVirtual.lean) | 7 | [AnchorNull](AnchorNull.lean), [AnchorTransfer](AnchorTransfer.lean), [AnchorDetection](AnchorDetection.lean) |

## Grids and diagonal images

[Read the guide](transport/Torus.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [GridBasic](GridBasic.lean) | 12 | — |
| [GridSign](GridSign.lean) | 13 | [GridBasic](GridBasic.lean) |
| [GridDifferential](GridDifferential.lean) | 14 | [GridSign](GridSign.lean) |
| [GridCone](GridCone.lean) | 11 | [GridDifferential](GridDifferential.lean) |
| [GridFront](GridFront.lean) | 10 | [GridCone](GridCone.lean) |
| [GridBack](GridBack.lean) | 7 | [GridCone](GridCone.lean) |
| [GridRetract](GridRetract.lean) | 6 | [GridFront](GridFront.lean), [GridBack](GridBack.lean), [AnchorNull](AnchorNull.lean) |
| [GridBoundary](GridBoundary.lean) | 9 | [GridRetract](GridRetract.lean) |
| [GridSection](GridSection.lean) | 12 | [GridSign](GridSign.lean) |
| [GridSplit](GridSplit.lean) | 10 | [GridBoundary](GridBoundary.lean), [GridSection](GridSection.lean) |
| [GridDetect](GridDetect.lean) | 8 | [GridSplit](GridSplit.lean) |
| [GridReduced](GridReduced.lean) | 9 | [GridDetect](GridDetect.lean) |
| [GridPower](GridPower.lean) | 7 | [GridReduced](GridReduced.lean) |
| [GridTwist](GridTwist.lean) | 4 | [GridPower](GridPower.lean) |
| [TorusIndex](TorusIndex.lean) | 4 | [Tensor](Tensor.lean) |
| [TorusCompare](TorusCompare.lean) | 3 | [GridTwist](GridTwist.lean), [Tensor](Tensor.lean) |
| [TorusEntries](TorusEntries.lean) | 8 | [TorusIndex](TorusIndex.lean) |
| [TorusWeight](TorusWeight.lean) | 5 | [TorusEntries](TorusEntries.lean), [TorusCompare](TorusCompare.lean) |
| [TorusSubgroup](TorusSubgroup.lean) | 4 | [TorusEntries](TorusEntries.lean) |
| [TorusImage](TorusImage.lean) | 8 | [TorusSubgroup](TorusSubgroup.lean), [AnchorDying](AnchorDying.lean) |
| [TorusExclude](TorusExclude.lean) | 4 | [TorusWeight](TorusWeight.lean), [TorusImage](TorusImage.lean) |
| [TorusCircuits](TorusCircuits.lean) | 2 | [TorusExclude](TorusExclude.lean), [LoopCircuits](LoopCircuits.lean), [AnchorVirtual](AnchorVirtual.lean) |
| [TorusVirtual](TorusVirtual.lean) | 5 | [TorusCircuits](TorusCircuits.lean) |

## Shears and invariant flags

[Read the guide](transport/Flags.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [ShearCoinvariants](ShearCoinvariants.lean) | 4 | [AnchorTransport](AnchorTransport.lean) |
| [ShearOperator](ShearOperator.lean) | 8 | [ShearCoinvariants](ShearCoinvariants.lean) |
| [ShearExtend](ShearExtend.lean) | 4 | [AnchorTransport](AnchorTransport.lean) |
| [ShearDescent](ShearDescent.lean) | 4 | [ShearOperator](ShearOperator.lean), [ShearExtend](ShearExtend.lean) |
| [ShearEquality](ShearEquality.lean) | 5 | [ShearDescent](ShearDescent.lean), [GridPower](GridPower.lean) |
| [ShearRing](ShearRing.lean) | 7 | [ShearExtend](ShearExtend.lean) |
| [ShearBlock](ShearBlock.lean) | 7 | [ShearRing](ShearRing.lean), [ShearEquality](ShearEquality.lean) |
| [FlagCut](FlagCut.lean) | 7 | [ShearRing](ShearRing.lean), [TorusEntries](TorusEntries.lean) |
| [FlagBlocks](FlagBlocks.lean) | 4 | [FlagCut](FlagCut.lean), [ShearBlock](ShearBlock.lean) |
| [FlagCover](FlagCover.lean) | 5 | [FlagBlocks](FlagBlocks.lean), [TorusVirtual](TorusVirtual.lean) |
| [GridCross](GridCross.lean) | 6 | [GridDetect](GridDetect.lean) |
| [GridGenerate](GridGenerate.lean) | 5 | [GridCross](GridCross.lean), [GridReduced](GridReduced.lean) |

## Weight detection and products

[Read the guide](transport/Weights.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [PolarSpace](PolarSpace.lean) | 12 | [Tensor](Tensor.lean) |
| [PolarCross](PolarCross.lean) | 8 | [GridGenerate](GridGenerate.lean), [PolarSpace](PolarSpace.lean) |
| [PolarPermute](PolarPermute.lean) | 11 | [PolarSpace](PolarSpace.lean) |
| [PolarDouble](PolarDouble.lean) | 11 | [PolarPermute](PolarPermute.lean) |
| [PolarReduced](PolarReduced.lean) | 5 | [PolarCross](PolarCross.lean) |
| [PolarLaws](PolarLaws.lean) | 13 | [PolarDouble](PolarDouble.lean), [PolarReduced](PolarReduced.lean) |
| [PolarBands](PolarBands.lean) | 12 | [PolarSpace](PolarSpace.lean) |
| [PolarSpectrum](PolarSpectrum.lean) | 9 | [PolarBands](PolarBands.lean), [PolarLaws](PolarLaws.lean) |
| [PolarProject](PolarProject.lean) | 12 | [PolarSpectrum](PolarSpectrum.lean) |
| [PolarCharacter](PolarCharacter.lean) | 8 | [PolarProject](PolarProject.lean) |
| [PolarAdams](PolarAdams.lean) | 8 | [PolarCharacter](PolarCharacter.lean) |
| [PolarWeight](PolarWeight.lean) | 11 | [PolarAdams](PolarAdams.lean) |
| [PolarTensor](PolarTensor.lean) | 7 | [PolarWeight](PolarWeight.lean) |
| [PolarWedge](PolarWedge.lean) | 6 | [PolarPermute](PolarPermute.lean) |
| [PolarBiadd](PolarBiadd.lean) | 4 | [PolarWedge](PolarWedge.lean), [PolarTensor](PolarTensor.lean) |
| [PolarIdentity](PolarIdentity.lean) | 4 | [PolarBiadd](PolarBiadd.lean) |
| [PolarExternal](PolarExternal.lean) | 6 | [PolarTensor](PolarTensor.lean) |
| [PolarProduct](PolarProduct.lean) | 7 | [PolarExternal](PolarExternal.lean) |
| [PolarMultiply](PolarMultiply.lean) | 4 | [PolarIdentity](PolarIdentity.lean), [PolarProduct](PolarProduct.lean) |
| [PolarObstruction](PolarObstruction.lean) | 6 | [PolarMultiply](PolarMultiply.lean) |
| [PolarLeibniz](PolarLeibniz.lean) | 5 | [PolarObstruction](PolarObstruction.lean) |
| [PolarTest](PolarTest.lean) | 7 | [PolarLeibniz](PolarLeibniz.lean), [AnchorVirtual](AnchorVirtual.lean) |
| [PolarCircuits](PolarCircuits.lean) | 5 | [TorusCircuits](TorusCircuits.lean), [PolarTest](PolarTest.lean) |
| [FibreMean](FibreMean.lean) | 7 | [AnchorVirtual](AnchorVirtual.lean) |
| [FibreChain](FibreChain.lean) | 10 | [FibreMean](FibreMean.lean) |
| [FibreLift](FibreLift.lean) | 9 | [FibreChain](FibreChain.lean) |
| [FibreCover](FibreCover.lean) | 7 | [FibreLift](FibreLift.lean) |
| [PolarBlock](PolarBlock.lean) | 6 | [PolarTest](PolarTest.lean), [FlagCover](FlagCover.lean) |
| [PolarBuild](PolarBuild.lean) | 4 | [PolarBlock](PolarBlock.lean) |
| [PolarMinimal](PolarMinimal.lean) | 7 | [FibreCover](FibreCover.lean), [PolarBuild](PolarBuild.lean) |
| [PolarRoot](PolarRoot.lean) | 5 | [FibreCover](FibreCover.lean), [PolarTest](PolarTest.lean) |
| [PolarTwist](PolarTwist.lean) | 6 | [PolarMinimal](PolarMinimal.lean) |
| [PolarSpecial](PolarSpecial.lean) | 4 | [PolarTwist](PolarTwist.lean), [PolarRoot](PolarRoot.lean) |
| [PolarRootLaw](PolarRootLaw.lean) | 2 | [PolarLeibniz](PolarLeibniz.lean) |
| [PolarLambda](PolarLambda.lean) | 7 | [PolarRootLaw](PolarRootLaw.lean) |
| [PolarFinite](PolarFinite.lean) | 5 | [PolarLeibniz](PolarLeibniz.lean) |
| [PolarWidth](PolarWidth.lean) | 5 | [PolarFinite](PolarFinite.lean), [PolarLambda](PolarLambda.lean) |

## From witnesses to one ordinary cycle

[Read the guide](transport/OneCycle.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [OneFilter](OneFilter.lean) | 6 | [PolarWidth](PolarWidth.lean) |
| [OneOperations](OneOperations.lean) | 7 | [OneFilter](OneFilter.lean) |
| [OneTarget](OneTarget.lean) | 9 | [OneOperations](OneOperations.lean), [Stages](Stages.lean) |
| [OneIntegral](OneIntegral.lean) | 4 | [Elimination](Elimination.lean), [PolarSpecial](PolarSpecial.lean) |
| [OneRank](OneRank.lean) | 6 | [OneTarget](OneTarget.lean), [PolarSpecial](PolarSpecial.lean) |
| [OneSource](OneSource.lean) | 4 | [OneRank](OneRank.lean), [OneIntegral](OneIntegral.lean) |
| [SingleCircuits](SingleCircuits.lean) | 4 | [OneSource](OneSource.lean) |

## Frames and fixed ranks

[Read the guide](transport/Stability.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [FrameFaces](FrameFaces.lean) | 11 | [ShearOperator](ShearOperator.lean) |
| [FrameVertical](FrameVertical.lean) | 3 | [ShearOperator](ShearOperator.lean), [PolarWeight](PolarWeight.lean) |
| [FrameDesign](FrameDesign.lean) | 6 | [FrameFaces](FrameFaces.lean), [FrameVertical](FrameVertical.lean) |
| [FrameRows](FrameRows.lean) | 11 | [FrameDesign](FrameDesign.lean) |
| [FrameMean](FrameMean.lean) | 2 | [FrameDesign](FrameDesign.lean) |
| [FrameHorizontal](FrameHorizontal.lean) | 4 | [FrameRows](FrameRows.lean), [FrameMean](FrameMean.lean) |
| [FrameOrbit](FrameOrbit.lean) | 4 | [FrameRows](FrameRows.lean) |
| [FrameDegree](FrameDegree.lean) | 5 | [FrameRows](FrameRows.lean) |
| [FrameDescent](FrameDescent.lean) | 5 | [FrameOrbit](FrameOrbit.lean), [FrameHorizontal](FrameHorizontal.lean), [FrameDegree](FrameDegree.lean) |
| [FrameSurjection](FrameSurjection.lean) | 4 | [FrameDescent](FrameDescent.lean), [PolarLambda](PolarLambda.lean) |
| [FrameExtend](FrameExtend.lean) | 4 | [FrameSurjection](FrameSurjection.lean) |
| [FrameInject](FrameInject.lean) | 5 | [FrameExtend](FrameExtend.lean) |
| [FrameVectors](FrameVectors.lean) | 9 | [FrameSurjection](FrameSurjection.lean), [PolarBlock](PolarBlock.lean) |
| [FrameAvoid](FrameAvoid.lean) | 3 | [FrameVectors](FrameVectors.lean) |
| [FrameBasis](FrameBasis.lean) | 3 | [FrameVectors](FrameVectors.lean) |
| [FrameFixers](FrameFixers.lean) | 8 | [ShearBlock](ShearBlock.lean) |
| [FrameAction](FrameAction.lean) | 3 | [FrameFixers](FrameFixers.lean) |
| [FrameAxes](FrameAxes.lean) | 7 | [FrameBasis](FrameBasis.lean) |
| [FrameProjection](FrameProjection.lean) | 4 | [FrameAxes](FrameAxes.lean), [FrameAction](FrameAction.lean) |
| [FrameExchange](FrameExchange.lean) | 6 | [FrameProjection](FrameProjection.lean), [FrameAvoid](FrameAvoid.lean) |
| [FrameStability](FrameStability.lean) | 7 | [FrameExchange](FrameExchange.lean) |
| [FramePadding](FramePadding.lean) | 5 | [FrameStability](FrameStability.lean), [FrameInject](FrameInject.lean) |
| [FrameMarginal](FrameMarginal.lean) | 3 | [FrameDegree](FrameDegree.lean), [GridReduced](GridReduced.lean) |
| [FramePrimitive](FramePrimitive.lean) | 5 | [FrameMarginal](FrameMarginal.lean), [FramePadding](FramePadding.lean) |
| [FrameEndpoint](FrameEndpoint.lean) | 6 | [FramePrimitive](FramePrimitive.lean), [Stages](Stages.lean) |
| [FixedCircuits](FixedCircuits.lean) | 5 | [FrameEndpoint](FrameEndpoint.lean), [PolarCircuits](PolarCircuits.lean) |
| [OneShort](OneShort.lean) | 6 | [OneTarget](OneTarget.lean), [FramePrimitive](FramePrimitive.lean) |
| [OneFixed](OneFixed.lean) | 6 | [OneShort](OneShort.lean), [OneRank](OneRank.lean) |
| [SingleRanks](SingleRanks.lean) | 4 | [OneFixed](OneFixed.lean), [SingleCircuits](SingleCircuits.lean) |
| [ExactBounds](ExactBounds.lean) | 3 | [FrameEndpoint](FrameEndpoint.lean), [StableBounds](StableBounds.lean) |
| [ExactResidue](ExactResidue.lean) | 3 | [ExactBounds](ExactBounds.lean) |

## Projectors by finite differences

[Read the guide](transport/Newton.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [NewtonCopies](NewtonCopies.lean) | 9 | [PolarFinite](PolarFinite.lean) |
| [NewtonDegree](NewtonDegree.lean) | 6 | [NewtonCopies](NewtonCopies.lean) |
| [NewtonDifference](NewtonDifference.lean) | 3 | [NewtonDegree](NewtonDegree.lean) |
| [NewtonInput](NewtonInput.lean) | 4 | [NewtonDifference](NewtonDifference.lean), [OneOperations](OneOperations.lean), [FramePrimitive](FramePrimitive.lean) |
| [NewtonPolynomial](NewtonPolynomial.lean) | 5 | [NewtonInput](NewtonInput.lean) |
| [NewtonUnpad](NewtonUnpad.lean) | 3 | [NewtonPolynomial](NewtonPolynomial.lean) |
| [NewtonDual](NewtonDual.lean) | 6 | [NewtonPolynomial](NewtonPolynomial.lean), [PolarLambda](PolarLambda.lean) |
| [NewtonPad](NewtonPad.lean) | 6 | [NewtonDual](NewtonDual.lean), [NewtonUnpad](NewtonUnpad.lean) |
| [NewtonWeights](NewtonWeights.lean) | 4 | [NewtonPad](NewtonPad.lean), [FrameEndpoint](FrameEndpoint.lean) |
| [NewtonOutput](NewtonOutput.lean) | 6 | [NewtonWeights](NewtonWeights.lean) |
| [NewtonCircuit](NewtonCircuit.lean) | 7 | [NewtonOutput](NewtonOutput.lean), [SingleRanks](SingleRanks.lean) |

## Removing the top rank

[Read the guide](transport/Rank.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [RankSigns](RankSigns.lean) | 8 | [FrameRows](FrameRows.lean) |
| [RankAverage](RankAverage.lean) | 7 | [RankSigns](RankSigns.lean) |
| [RankDifferences](RankDifferences.lean) | 8 | [FrameRows](FrameRows.lean) |
| [RankLadder](RankLadder.lean) | 7 | [RankAverage](RankAverage.lean), [FrameSurjection](FrameSurjection.lean) |
| [RankPrism](RankPrism.lean) | 6 | [FrameRows](FrameRows.lean) |
| [RankCube](RankCube.lean) | 3 | [RankLadder](RankLadder.lean), [RankDifferences](RankDifferences.lean), [RankPrism](RankPrism.lean) |
| [RankGeneral](RankGeneral.lean) | 8 | [RankLadder](RankLadder.lean), [FrameExchange](FrameExchange.lean) |
| [RankTop](RankTop.lean) | 4 | [RankCube](RankCube.lean) |
| [RankScale](RankScale.lean) | 6 | [RankGeneral](RankGeneral.lean), [RankDifferences](RankDifferences.lean) |
| [RankSides](RankSides.lean) | 5 | [RankScale](RankScale.lean), [RankTop](RankTop.lean), [TorusSubgroup](TorusSubgroup.lean) |
| [RankReflection](RankReflection.lean) | 2 | [FrameAxes](FrameAxes.lean) |
| [RankTorus](RankTorus.lean) | 2 | [RankSides](RankSides.lean), [RankReflection](RankReflection.lean) |
| [RankSpan](RankSpan.lean) | 3 | [RankTorus](RankTorus.lean), [FrameStability](FrameStability.lean) |
| [RankSymbol](RankSymbol.lean) | 5 | [RankSpan](RankSpan.lean), [FramePrimitive](FramePrimitive.lean), [OneFixed](OneFixed.lean) |
| [RankCircuit](RankCircuit.lean) | 3 | [RankSymbol](RankSymbol.lean), [NewtonCircuit](NewtonCircuit.lean) |

## Configurations and rank descent

[Read the guide](transport/Configurations.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [PaintEval](PaintEval.lean) | 10 | [RankTop](RankTop.lean) |
| [PaintPalette](PaintPalette.lean) | 5 | [RankGeneral](RankGeneral.lean), [AnchorCarrier](AnchorCarrier.lean) |
| [PaintRead](PaintRead.lean) | 5 | [PaintEval](PaintEval.lean) |
| [PaintTrace](PaintTrace.lean) | 3 | [PaintRead](PaintRead.lean), [PaintPalette](PaintPalette.lean) |
| [PaintFree](PaintFree.lean) | 4 | [PaintPalette](PaintPalette.lean) |
| [PaintBasis](PaintBasis.lean) | 5 | [PaintFree](PaintFree.lean) |
| [PaintTest](PaintTest.lean) | 4 | [PaintTrace](PaintTrace.lean), [PaintFree](PaintFree.lean) |
| [PaintScalar](PaintScalar.lean) | 7 | [PaintTest](PaintTest.lean) |
| [PaintRecover](PaintRecover.lean) | 4 | [PaintScalar](PaintScalar.lean) |
| [PaintExact](PaintExact.lean) | 4 | [PaintRecover](PaintRecover.lean), [FrameInject](FrameInject.lean) |
| [PaintRank](PaintRank.lean) | 4 | [PaintExact](PaintExact.lean), [PaintBasis](PaintBasis.lean), [FramePadding](FramePadding.lean) |
| [PaintDual](PaintDual.lean) | 4 | [PaintRank](PaintRank.lean), [OneRank](OneRank.lean) |
| [PaintRelation](PaintRelation.lean) | 3 | [PaintDual](PaintDual.lean), [OneSource](OneSource.lean) |
| [PaintCircuits](PaintCircuits.lean) | 3 | [PaintRelation](PaintRelation.lean), [RankCircuit](RankCircuit.lean) |
| [PaintSingle](PaintSingle.lean) | 7 | [PaintScalar](PaintScalar.lean) |
| [RayTransport](RayTransport.lean) | 3 | [PaintExact](PaintExact.lean) |
| [RayOrbit](RayOrbit.lean) | 4 | [RayTransport](RayTransport.lean) |
| [RayPair](RayPair.lean) | 7 | [RayTransport](RayTransport.lean) |
| [RayAscent](RayAscent.lean) | 4 | [RayPair](RayPair.lean), [RayOrbit](RayOrbit.lean), [PaintDual](PaintDual.lean) |
| [RayLines](RayLines.lean) | 8 | [FrameAxes](FrameAxes.lean) |
| [RayMarks](RayMarks.lean) | 1 | [PaintDual](PaintDual.lean), [RayLines](RayLines.lean) |
| [RayCoordinates](RayCoordinates.lean) | 8 | [RayMarks](RayMarks.lean) |
| [RayBase](RayBase.lean) | 4 | [RayCoordinates](RayCoordinates.lean) |
| [RayDiagonal](RayDiagonal.lean) | 8 | [RayBase](RayBase.lean), [RayTransport](RayTransport.lean) |
| [RayTriple](RayTriple.lean) | 4 | [RayDiagonal](RayDiagonal.lean), [RayAscent](RayAscent.lean) |
| [RayTest](RayTest.lean) | 6 | [RayTriple](RayTriple.lean), [PaintCircuits](PaintCircuits.lean) |
| [RayRepeat](RayRepeat.lean) | 6 | [RayTest](RayTest.lean) |
| [RayEvaluation](RayEvaluation.lean) | 7 | [PaintSingle](PaintSingle.lean), [RayRepeat](RayRepeat.lean) |
| [RayProjective](RayProjective.lean) | 5 | [RayEvaluation](RayEvaluation.lean) |
| [RayLists](RayLists.lean) | 6 | [RayProjective](RayProjective.lean) |
| [RayFilling](RayFilling.lean) | 8 | [RayLists](RayLists.lean) |
| [RayCircuits](RayCircuits.lean) | 5 | [RayFilling](RayFilling.lean) |
| [GridInverse](GridInverse.lean) | 6 | [GridPower](GridPower.lean) |

## The projective plane and degree four

[Read the guide](transport/Plane.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [PlaneRelative](PlaneRelative.lean) | 6 | [RayTransport](RayTransport.lean), [GridInverse](GridInverse.lean) |
| [PlaneSymmetry](PlaneSymmetry.lean) | 4 | [PlaneRelative](PlaneRelative.lean), [RayPair](RayPair.lean) |
| [PlaneBegin](PlaneBegin.lean) | 3 | [PlaneSymmetry](PlaneSymmetry.lean) |
| [PlaneOrbits](PlaneOrbits.lean) | 8 | [PlaneBegin](PlaneBegin.lean) |
| [PlaneTriangle](PlaneTriangle.lean) | 6 | [PlaneOrbits](PlaneOrbits.lean) |
| [PlaneErase](PlaneErase.lean) | 8 | [PlaneTriangle](PlaneTriangle.lean), [RayOrbit](RayOrbit.lean) |
| [PlaneShear](PlaneShear.lean) | 2 | [PlaneRelative](PlaneRelative.lean), [FrameAction](FrameAction.lean) |
| [PlaneMarks](PlaneMarks.lean) | 7 | [RayLines](RayLines.lean), [PlaneErase](PlaneErase.lean) |
| [PlaneBase](PlaneBase.lean) | 7 | [PlaneMarks](PlaneMarks.lean), [RankGeneral](RankGeneral.lean) |
| [PlaneLevi](PlaneLevi.lean) | 12 | [PlaneBase](PlaneBase.lean), [PlaneShear](PlaneShear.lean), [PolarBlock](PolarBlock.lean) |
| [PlanePairs](PlanePairs.lean) | 5 | [PlaneLevi](PlaneLevi.lean) |
| [PlaneSwap](PlaneSwap.lean) | 10 | [PlanePairs](PlanePairs.lean) |
| [PlaneScale](PlaneScale.lean) | 3 | [PlaneSwap](PlaneSwap.lean) |
| [PlaneLine](PlaneLine.lean) | 8 | [PlaneBase](PlaneBase.lean), [RankReflection](RankReflection.lean) |
| [PlaneCollinear](PlaneCollinear.lean) | 5 | [PlaneScale](PlaneScale.lean), [PlaneLine](PlaneLine.lean) |
| [PlaneTriple](PlaneTriple.lean) | 4 | [PlaneCollinear](PlaneCollinear.lean) |
| [PlaneFour](PlaneFour.lean) | 5 | [PlaneCollinear](PlaneCollinear.lean), [RankTop](RankTop.lean) |
| [PlaneLadder](PlaneLadder.lean) | 4 | [PlaneTriple](PlaneTriple.lean), [PlaneFour](PlaneFour.lean) |
| [PlaneIntersection](PlaneIntersection.lean) | 4 | [PlaneLine](PlaneLine.lean) |
| [PlaneSample](PlaneSample.lean) | 3 | [PlaneIntersection](PlaneIntersection.lean), [RayRepeat](RayRepeat.lean) |
| [PlaneFive](PlaneFive.lean) | 1 | [PlaneSample](PlaneSample.lean) |
| [PlanePalette](PlanePalette.lean) | 5 | [PlaneBase](PlaneBase.lean), [PaintTest](PaintTest.lean) |
| [PlaneConclusion](PlaneConclusion.lean) | 3 | [PlaneFive](PlaneFive.lean), [PlaneLadder](PlaneLadder.lean), [PlanePalette](PlanePalette.lean) |
| [PlaneSpan](PlaneSpan.lean) | 2 | [PlaneConclusion](PlaneConclusion.lean) |
| [PlaneHodge](PlaneHodge.lean) | 6 | [PlaneLevi](PlaneLevi.lean), [PolarTwist](PolarTwist.lean) |
| [PlaneRank](PlaneRank.lean) | 7 | [PlaneSpan](PlaneSpan.lean), [PlaneHodge](PlaneHodge.lean), [RayCircuits](RayCircuits.lean) |
| [PlaneCircuits](PlaneCircuits.lean) | 2 | [PlaneRank](PlaneRank.lean) |
| [TwoMixed](TwoMixed.lean) | 4 | [RayCircuits](RayCircuits.lean) |
| [TwoPower](TwoPower.lean) | 6 | [TwoMixed](TwoMixed.lean) |
| [TwoDiagonal](TwoDiagonal.lean) | 6 | [RayCircuits](RayCircuits.lean) |
| [TwoPure](TwoPure.lean) | 7 | [TwoDiagonal](TwoDiagonal.lean), [TwoPower](TwoPower.lean) |
| [TwoChain](TwoChain.lean) | 5 | [TwoPure](TwoPure.lean), [PlaneCircuits](PlaneCircuits.lean) |
| [TwoCircuits](TwoCircuits.lean) | 2 | [TwoChain](TwoChain.lean) |

## Finite fields and specialization

[Read the guide](transport/Finite.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [FieldSource](FieldSource.lean) | 6 | [TwoCircuits](TwoCircuits.lean), [ExactResidue](ExactResidue.lean) |
| [FieldProblem](FieldProblem.lean) | 3 | [FieldSource](FieldSource.lean) |
| [FieldCircuit](FieldCircuit.lean) | 3 | [FieldProblem](FieldProblem.lean) |
| [FieldClosure](FieldClosure.lean) | 3 | [FieldCircuit](FieldCircuit.lean), [Specialize](Specialize.lean) |
| [FieldSquare](FieldSquare.lean) | 7 | [FieldProblem](FieldProblem.lean) |
| [FieldCopies](FieldCopies.lean) | 5 | [FieldSquare](FieldSquare.lean) |
| [FieldNewton](FieldNewton.lean) | 5 | [FieldCopies](FieldCopies.lean) |
| [FieldFinite](FieldFinite.lean) | 9 | [FieldNewton](FieldNewton.lean), [FieldClosure](FieldClosure.lean) |

## Independent outputs

[Read the guide](transport/Independent.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [TwinField](TwinField.lean) | 3 | [FieldFinite](FieldFinite.lean) |
| [TwinTransfer](TwinTransfer.lean) | 3 | [TwinField](TwinField.lean) |
| [TwinPair](TwinPair.lean) | 3 | [TwinField](TwinField.lean) |
| [TwinSeparate](TwinSeparate.lean) | 2 | [TwinPair](TwinPair.lean), [TwinTransfer](TwinTransfer.lean) |
| [TwinRecognition](TwinRecognition.lean) | 5 | [TwinSeparate](TwinSeparate.lean) |
| [TwinUniversal](TwinUniversal.lean) | 7 | [TwinRecognition](TwinRecognition.lean) |
| [TwinIndependent](TwinIndependent.lean) | 1 | [TwinPair](TwinPair.lean) |
| [TwinTensor](TwinTensor.lean) | 4 | [TwinIndependent](TwinIndependent.lean) |
| [TwinSwap](TwinSwap.lean) | 3 | [TwinTensor](TwinTensor.lean) |
| [TwinOdd](TwinOdd.lean) | 5 | [TwinUniversal](TwinUniversal.lean), [TwinSwap](TwinSwap.lean) |
| [TwinCircuits](TwinCircuits.lean) | 6 | [TwinOdd](TwinOdd.lean) |
| [SpreadAvoid](SpreadAvoid.lean) | 3 | [TwinCircuits](TwinCircuits.lean) |
| [SpreadSteps](SpreadSteps.lean) | 3 | [TwinField](TwinField.lean) |
| [SpreadCode](SpreadCode.lean) | 1 | [TwinField](TwinField.lean) |
| [SpreadSelect](SpreadSelect.lean) | 4 | [SpreadAvoid](SpreadAvoid.lean), [SpreadSteps](SpreadSteps.lean) |
| [SpreadFamily](SpreadFamily.lean) | 3 | [SpreadCode](SpreadCode.lean), [SpreadSelect](SpreadSelect.lean) |
| [SpreadRows](SpreadRows.lean) | 3 | [TwinTransfer](TwinTransfer.lean) |
| [SpreadRelation](SpreadRelation.lean) | 2 | [SpreadRows](SpreadRows.lean) |
| [SpreadClosed](SpreadClosed.lean) | 3 | [SpreadRelation](SpreadRelation.lean), [SpreadSelect](SpreadSelect.lean) |
| [SpreadRank](SpreadRank.lean) | 8 | [SpreadClosed](SpreadClosed.lean), [SpreadFamily](SpreadFamily.lean) |

## Relative chains and products

[Read the guide](transport/amplification/) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [PassBox](PassBox.lean) | 8 | [RayOrbit](RayOrbit.lean), [FrameExtend](FrameExtend.lean), [PolarSpectrum](PolarSpectrum.lean) |
| [PassCone](PassCone.lean) | 4 | [PassBox](PassBox.lean) |
| [PassSolve](PassSolve.lean) | 2 | [PassCone](PassCone.lean) |
| [PassRelative](PassRelative.lean) | 3 | [PassBox](PassBox.lean) |
| [PassSpread](PassSpread.lean) | 3 | [PassRelative](PassRelative.lean) |
| [PassMiddle](PassMiddle.lean) | 4 | [PassSpread](PassSpread.lean) |
| [PassBand](PassBand.lean) | 5 | [PassMiddle](PassMiddle.lean) |
| [PassScale](PassScale.lean) | 6 | [PassBand](PassBand.lean) |
| [PassClimb](PassClimb.lean) | 4 | [PassScale](PassScale.lean), [PassSolve](PassSolve.lean) |
| [PassSeed](PassSeed.lean) | 3 | [PassMiddle](PassMiddle.lean) |
| [PassSource](PassSource.lean) | 3 | [PassClimb](PassClimb.lean), [PassSeed](PassSeed.lean) |
| [PassFinish](PassFinish.lean) | 5 | [PassSource](PassSource.lean) |
| [PassQuotient](PassQuotient.lean) | 4 | [PassFinish](PassFinish.lean) |
| [PassUnit](PassUnit.lean) | 9 | [GridCross](GridCross.lean), [PassBox](PassBox.lean) |
| [PassLine](PassLine.lean) | 8 | [PassUnit](PassUnit.lean), [PassQuotient](PassQuotient.lean) |
| [PassAccount](PassAccount.lean) | 7 | [PassQuotient](PassQuotient.lean) |
| [PassRead](PassRead.lean) | 3 | [PassLine](PassLine.lean), [PassAccount](PassAccount.lean) |
| [PassProduct](PassProduct.lean) | 2 | [PassRead](PassRead.lean) |
| [PassLocally](PassLocally.lean) | 3 | [PassBand](PassBand.lean), [OneSource](OneSource.lean) |

## Index pairing

[Read the guide](transport/Index.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [SlotPair](SlotPair.lean) | 6 | [PassBand](PassBand.lean) |
| [SlotSwap](SlotSwap.lean) | 6 | [SlotPair](SlotPair.lean) |
| [SlotJoin](SlotJoin.lean) | 4 | [SlotSwap](SlotSwap.lean), [PassLocally](PassLocally.lean) |
| [SlotCopies](SlotCopies.lean) | 2 | [SlotJoin](SlotJoin.lean) |
| [SlotCut](SlotCut.lean) | 15 | [SlotCopies](SlotCopies.lean) |
| [SlotFinite](SlotFinite.lean) | 12 | [SlotCut](SlotCut.lean) |
| [SlotGrow](SlotGrow.lean) | 3 | [SlotCut](SlotCut.lean) |
| [SlotRegular](SlotRegular.lean) | 4 | [SlotFinite](SlotFinite.lean), [SlotGrow](SlotGrow.lean) |
| [SlotGroup](SlotGroup.lean) | 8 | [SlotRegular](SlotRegular.lean) |
| [SlotLane](SlotLane.lean) | 7 | [SlotGroup](SlotGroup.lean) |
| [SlotMobile](SlotMobile.lean) | 8 | [SlotLane](SlotLane.lean) |
| [SlotAction](SlotAction.lean) | 6 | [SlotMobile](SlotMobile.lean) |
| [SlotProject](SlotProject.lean) | 2 | [SlotCopies](SlotCopies.lean) |
| [SlotSpectrum](SlotSpectrum.lean) | 4 | [SlotAction](SlotAction.lean), [SlotProject](SlotProject.lean) |
| [SlotIndex](SlotIndex.lean) | 1 | [SlotSpectrum](SlotSpectrum.lean), [PassProduct](PassProduct.lean) |
| [PoleFraction](PoleFraction.lean) | 9 | [SlotIndex](SlotIndex.lean) |
| [PoleSymbol](PoleSymbol.lean) | 7 | [PoleFraction](PoleFraction.lean) |
| [PoleEntry](PoleEntry.lean) | 9 | [PoleSymbol](PoleSymbol.lean) |
| [PoleMatrix](PoleMatrix.lean) | 9 | [PoleEntry](PoleEntry.lean) |
| [PoleSpecial](PoleSpecial.lean) | 2 | [PoleMatrix](PoleMatrix.lean) |
| [PoleSplit](PoleSplit.lean) | 7 | [PoleSpecial](PoleSpecial.lean) |
| [PoleBlock](PoleBlock.lean) | 6 | [PoleSplit](PoleSplit.lean) |
| [PoleGamma](PoleGamma.lean) | 6 | [PoleBlock](PoleBlock.lean) |
| [PoleFaces](PoleFaces.lean) | 11 | [PoleGamma](PoleGamma.lean) |
| [PoleShift](PoleShift.lean) | 10 | [PoleFaces](PoleFaces.lean) |
| [PoleShiftValues](PoleShiftValues.lean) | 12 | [PoleShift](PoleShift.lean) |
| [PoleConstant](PoleConstant.lean) | 7 | [PoleShiftValues](PoleShiftValues.lean) |
| [PoleDiagonal](PoleDiagonal.lean) | 6 | [PoleConstant](PoleConstant.lean) |
| [PoleConjugate](PoleConjugate.lean) | 9 | [PoleDiagonal](PoleDiagonal.lean) |
| [PolePair](PolePair.lean) | 6 | [PoleConjugate](PoleConjugate.lean) |
| [PoleDivision](PoleDivision.lean) | 6 | [PolePair](PolePair.lean) |
| [PoleShiftMark](PoleShiftMark.lean) | 7 | [PoleDivision](PoleDivision.lean) |
| [PoleTrace](PoleTrace.lean) | 4 | [PoleShiftMark](PoleShiftMark.lean) |
| [PoleBound](PoleBound.lean) | 2 | [PoleTrace](PoleTrace.lean) |
| [PoleRestrict](PoleRestrict.lean) | 4 | [PoleBound](PoleBound.lean) |
| [PoleCoordinates](PoleCoordinates.lean) | 5 | [PoleRestrict](PoleRestrict.lean) |
| [PoleReflection](PoleReflection.lean) | 4 | [PoleCoordinates](PoleCoordinates.lean) |
| [PoleDetect](PoleDetect.lean) | 3 | [PoleReflection](PoleReflection.lean) |
| [PoleCross](PoleCross.lean) | 3 | [PoleDetect](PoleDetect.lean) |
| [PoleMarginal](PoleMarginal.lean) | 6 | [PoleCross](PoleCross.lean), [TwoDiagonal](TwoDiagonal.lean) |
| [PoleProduct](PoleProduct.lean) | 3 | [PoleMarginal](PoleMarginal.lean) |
| [PoleInjection](PoleInjection.lean) | 4 | [PoleProduct](PoleProduct.lean) |
| [PoleEdge](PoleEdge.lean) | 3 | [PoleInjection](PoleInjection.lean), [RankCircuit](RankCircuit.lean) |

## One degree per weight

[Read the guide](transport/Degrees.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [EdgeLine](EdgeLine.lean) | 7 | [PoleEdge](PoleEdge.lean) |
| [EdgeCorrect](EdgeCorrect.lean) | 5 | [EdgeLine](EdgeLine.lean) |
| [EdgeMixed](EdgeMixed.lean) | 4 | [EdgeCorrect](EdgeCorrect.lean) |
| [EdgeSurjection](EdgeSurjection.lean) | 4 | [EdgeMixed](EdgeMixed.lean), [FieldNewton](FieldNewton.lean) |
| [EdgeTests](EdgeTests.lean) | 8 | [EdgeSurjection](EdgeSurjection.lean), [SpreadRank](SpreadRank.lean) |
| [EdgeExchange](EdgeExchange.lean) | 5 | [EdgeTests](EdgeTests.lean), [TwinCircuits](TwinCircuits.lean) |

## Coinvariants and finite diagrams

[Read the guide](transport/Comparison.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [CoinFractions](CoinFractions.lean) | 3 | [FrameMean](FrameMean.lean), [GridPower](GridPower.lean) |
| [CoinMean](CoinMean.lean) | 2 | [CoinFractions](CoinFractions.lean) |
| [CoinMerge](CoinMerge.lean) | 7 | [CoinFractions](CoinFractions.lean) |
| [CoinDifferential](CoinDifferential.lean) | 6 | [CoinMerge](CoinMerge.lean) |
| [CoinMarks](CoinMarks.lean) | 8 | [CoinDifferential](CoinDifferential.lean) |
| [CoinCone](CoinCone.lean) | 5 | [CoinMarks](CoinMarks.lean), [CoinMean](CoinMean.lean) |
| [CoinIntegral](CoinIntegral.lean) | 4 | [CoinCone](CoinCone.lean) |
| [CoinList](CoinList.lean) | 7 | [CoinMarks](CoinMarks.lean), [FrameSurjection](FrameSurjection.lean) |
| [CoinPair](CoinPair.lean) | 5 | [CoinList](CoinList.lean) |
| [CoinGroup](CoinGroup.lean) | 4 | [CoinPair](CoinPair.lean), [CoinIntegral](CoinIntegral.lean) |
| [CoinDefect](CoinDefect.lean) | 5 | [CoinGroup](CoinGroup.lean) |
| [CoinBottom](CoinBottom.lean) | 4 | [CoinDefect](CoinDefect.lean) |
| [CoinClimb](CoinClimb.lean) | 5 | [CoinBottom](CoinBottom.lean) |
| [CoinBar](CoinBar.lean) | 8 | [CoinClimb](CoinClimb.lean) |
| [RibbonForms](RibbonForms.lean) | 6 | [CoinBar](CoinBar.lean), [PolarBands](PolarBands.lean) |
| [RibbonRoute](RibbonRoute.lean) | 7 | [RibbonForms](RibbonForms.lean) |
| [RibbonLaw](RibbonLaw.lean) | 5 | [RibbonRoute](RibbonRoute.lean) |
| [RibbonClimb](RibbonClimb.lean) | 4 | [RibbonLaw](RibbonLaw.lean) |
| [Catalogue](Catalogue.lean) | 6 | [RibbonClimb](RibbonClimb.lean), [GridGenerate](GridGenerate.lean), [PolarSpectrum](PolarSpectrum.lean) |
| [CatalogueSlot](CatalogueSlot.lean) | 5 | [Catalogue](Catalogue.lean) |
| [CatalogueSlice](CatalogueSlice.lean) | 3 | [CatalogueSlot](CatalogueSlot.lean) |
| [CatalogueStrip](CatalogueStrip.lean) | 3 | [CatalogueSlice](CatalogueSlice.lean) |
| [CatalogueCompose](CatalogueCompose.lean) | 3 | [CatalogueStrip](CatalogueStrip.lean) |
| [CatalogueBand](CatalogueBand.lean) | 3 | [CatalogueCompose](CatalogueCompose.lean) |

## Signed bases

[Read the guide](transport/Comparison.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [BasesSigned](BasesSigned.lean) | 4 | [CatalogueBand](CatalogueBand.lean) |
| [BasesBlocks](BasesBlocks.lean) | 4 | [BasesSigned](BasesSigned.lean) |
| [BasesOrbit](BasesOrbit.lean) | 7 | [BasesBlocks](BasesBlocks.lean) |
| [BasesSpace](BasesSpace.lean) | 10 | [BasesOrbit](BasesOrbit.lean) |
| [BasesSum](BasesSum.lean) | 5 | [BasesSpace](BasesSpace.lean) |
| [BasesMonoid](BasesMonoid.lean) | 8 | [BasesSum](BasesSum.lean) |
| [BasesLists](BasesLists.lean) | 7 | [BasesMonoid](BasesMonoid.lean) |
| [BasesPresent](BasesPresent.lean) | 5 | [BasesLists](BasesLists.lean) |
| [BasesDelete](BasesDelete.lean) | 4 | [BasesPresent](BasesPresent.lean) |
| [BasesSystem](BasesSystem.lean) | 9 | [BasesDelete](BasesDelete.lean) |
| [BasesEval](BasesEval.lean) | 3 | [BasesSystem](BasesSystem.lean) |
| [BasesOperations](BasesOperations.lean) | 5 | [BasesEval](BasesEval.lean) |
| [BasesMixed](BasesMixed.lean) | 3 | [BasesOperations](BasesOperations.lean) |
| [BasesAverage](BasesAverage.lean) | 5 | [BasesMixed](BasesMixed.lean) |
| [BasesMean](BasesMean.lean) | 4 | [BasesAverage](BasesAverage.lean) |
| [BasesGear](BasesGear.lean) | 3 | [BasesMean](BasesMean.lean) |
| [BasesGearStage](BasesGearStage.lean) | 3 | [BasesGear](BasesGear.lean) |
| [BasesTail](BasesTail.lean) | 3 | [BasesGearStage](BasesGearStage.lean) |
| [BasesAssemble](BasesAssemble.lean) | 4 | [BasesTail](BasesTail.lean) |
| [BasesLift](BasesLift.lean) | 3 | [BasesAssemble](BasesAssemble.lean) |
| [BasesNormalize](BasesNormalize.lean) | 9 | [BasesLift](BasesLift.lean) |
| [BasesCorrection](BasesCorrection.lean) | 5 | [BasesNormalize](BasesNormalize.lean) |
| [BasesPrism](BasesPrism.lean) | 4 | [BasesCorrection](BasesCorrection.lean) |
| [BasesPrismEval](BasesPrismEval.lean) | 5 | [BasesPrism](BasesPrism.lean) |
| [BasesSeed](BasesSeed.lean) | 4 | [BasesPrismEval](BasesPrismEval.lean), [PolarProject](PolarProject.lean) |
| [BasesEnd](BasesEnd.lean) | 4 | [BasesSeed](BasesSeed.lean) |
| [BasesOrdinary](BasesOrdinary.lean) | 4 | [BasesEnd](BasesEnd.lean) |
| [BasesEvaluate](BasesEvaluate.lean) | 6 | [BasesOrdinary](BasesOrdinary.lean) |
| [BasesPairing](BasesPairing.lean) | 5 | [BasesEvaluate](BasesEvaluate.lean) |
| [BasesDual](BasesDual.lean) | 2 | [BasesPairing](BasesPairing.lean) |

## Configurations and homology

[Read the guide](transport/Comparison.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [ConfigWords](ConfigWords.lean) | 5 | [BasesDual](BasesDual.lean) |
| [ConfigForm](ConfigForm.lean) | 7 | [ConfigWords](ConfigWords.lean) |
| [ConfigBoundary](ConfigBoundary.lean) | 4 | [ConfigForm](ConfigForm.lean) |
| [ConfigChain](ConfigChain.lean) | 5 | [ConfigBoundary](ConfigBoundary.lean) |
| [ConfigStable](ConfigStable.lean) | 6 | [ConfigChain](ConfigChain.lean) |
| [ConfigPair](ConfigPair.lean) | 4 | [ConfigStable](ConfigStable.lean) |
| [ConfigComparison](ConfigComparison.lean) | 4 | [ConfigPair](ConfigPair.lean) |
| [ConfigSign](ConfigSign.lean) | 3 | [ConfigComparison](ConfigComparison.lean), [PolarWedge](PolarWedge.lean), [PolarTensor](PolarTensor.lean) |
| [ConfigSquare](ConfigSquare.lean) | 7 | [ConfigSign](ConfigSign.lean), [PolarAdams](PolarAdams.lean) |
| [ConfigOperation](ConfigOperation.lean) | 8 | [ConfigSquare](ConfigSquare.lean) |
| [ConfigHomology](ConfigHomology.lean) | 6 | [ConfigOperation](ConfigOperation.lean) |
| [ConfigK](ConfigK.lean) | 5 | [ConfigHomology](ConfigHomology.lean), [PoleEdge](PoleEdge.lean) |

## Matching two lists

[Read the guide](transport/FiniteMoves.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [HornIndex](HornIndex.lean) | 7 | [ConfigK](ConfigK.lean) |
| [HornExchange](HornExchange.lean) | 4 | [HornIndex](HornIndex.lean) |
| [HornCorrection](HornCorrection.lean) | 3 | [HornExchange](HornExchange.lean) |
| [HornMoore](HornMoore.lean) | 5 | [HornCorrection](HornCorrection.lean) |
| [HornFraction](HornFraction.lean) | 4 | [HornMoore](HornMoore.lean) |
| [HornClear](HornClear.lean) | 2 | [HornFraction](HornFraction.lean) |
| [HornFaces](HornFaces.lean) | 4 | [HornClear](HornClear.lean) |
| [HornWitness](HornWitness.lean) | 5 | [HornFaces](HornFaces.lean) |
| [HornTerminal](HornTerminal.lean) | 3 | [HornWitness](HornWitness.lean) |
| [HornPair](HornPair.lean) | 3 | [HornTerminal](HornTerminal.lean) |
| [HornDefect](HornDefect.lean) | 3 | [HornPair](HornPair.lean) |
| [HornEquivalence](HornEquivalence.lean) | 2 | [HornDefect](HornDefect.lean) |
| [HornLast](HornLast.lean) | 4 | [HornEquivalence](HornEquivalence.lean) |
| [HornOrbit](HornOrbit.lean) | 4 | [HornLast](HornLast.lean) |
| [HornReverse](HornReverse.lean) | 3 | [HornOrbit](HornOrbit.lean) |
| [HornCriterion](HornCriterion.lean) | 5 | [HornReverse](HornReverse.lean) |

## Subgroups and face matches

[Read the guide](transport/Routes.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [HornMatrices](HornMatrices.lean) | 4 | [HornCriterion](HornCriterion.lean), [NewtonCopies](NewtonCopies.lean) |
| [HornPolynomial](HornPolynomial.lean) | 4 | [HornMatrices](HornMatrices.lean) |
| [HornSelect](HornSelect.lean) | 4 | [HornPolynomial](HornPolynomial.lean), [FramePrimitive](FramePrimitive.lean) |
| [HornSheets](HornSheets.lean) | 8 | [HornSelect](HornSelect.lean), [AnchorTransport](AnchorTransport.lean) |
| [HornCover](HornCover.lean) | 3 | [HornSheets](HornSheets.lean) |
| [HornRead](HornRead.lean) | 4 | [HornCover](HornCover.lean) |
| [HornShifts](HornShifts.lean) | 4 | [HornRead](HornRead.lean) |
| [HornSubgroup](HornSubgroup.lean) | 4 | [HornShifts](HornShifts.lean), [PolarTest](PolarTest.lean), [PolarFinite](PolarFinite.lean) |
| [HornSurvivor](HornSurvivor.lean) | 4 | [HornSubgroup](HornSubgroup.lean), [PolarBuild](PolarBuild.lean) |
| [HornFlag](HornFlag.lean) | 4 | [HornSurvivor](HornSurvivor.lean), [FlagCover](FlagCover.lean) |
| [HornRelax](HornRelax.lean) | 3 | [HornFlag](HornFlag.lean) |
| [HornRoutes](HornRoutes.lean) | 4 | [HornRelax](HornRelax.lean) |

## Cofactors and finite covers

[Read the guide](transport/Colours.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [CofactorIdentity](CofactorIdentity.lean) | 3 | [HornRoutes](HornRoutes.lean) |
| [CofactorSpan](CofactorSpan.lean) | 4 | [CofactorIdentity](CofactorIdentity.lean) |
| [CofactorAction](CofactorAction.lean) | 2 | [CofactorSpan](CofactorSpan.lean) |
| [CofactorCover](CofactorCover.lean) | 4 | [CofactorAction](CofactorAction.lean) |
| [CofactorModule](CofactorModule.lean) | 2 | [CofactorCover](CofactorCover.lean) |
| [CofactorFinite](CofactorFinite.lean) | 3 | [CofactorModule](CofactorModule.lean) |
| [CofactorFaces](CofactorFaces.lean) | 2 | [CofactorFinite](CofactorFinite.lean) |
| [HornColours](HornColours.lean) | 5 | [CofactorFaces](CofactorFaces.lean) |
| [HornFiniteRank](HornFiniteRank.lean) | 6 | [HornColours](HornColours.lean) |
| [ConstantDensity](ConstantDensity.lean) | 1 | [CofactorModule](CofactorModule.lean) |
| [ConstantLifts](ConstantLifts.lean) | 1 | [ConstantDensity](ConstantDensity.lean) |
| [ConstantMinimal](ConstantMinimal.lean) | 2 | [ConstantLifts](ConstantLifts.lean) |
| [ConstantSimple](ConstantSimple.lean) | 2 | [ConstantMinimal](ConstantMinimal.lean) |
| [ConstantAxes](ConstantAxes.lean) | 2 | [ConstantSimple](ConstantSimple.lean), [FrameBasis](FrameBasis.lean) |
| [ConstantCoordinates](ConstantCoordinates.lean) | 4 | [ConstantAxes](ConstantAxes.lean) |
| [ConstantExtraction](ConstantExtraction.lean) | 2 | [ConstantCoordinates](ConstantCoordinates.lean) |
| [ConstantPeel](ConstantPeel.lean) | 3 | [ConstantExtraction](ConstantExtraction.lean) |
| [ConstantChange](ConstantChange.lean) | 5 | [ConstantPeel](ConstantPeel.lean) |
| [ConstantSymbols](ConstantSymbols.lean) | 5 | [ConstantChange](ConstantChange.lean) |
| [ConstantDecomposition](ConstantDecomposition.lean) | 4 | [ConstantSymbols](ConstantSymbols.lean) |
| [ConstantTest](ConstantTest.lean) | 3 | [ConstantDecomposition](ConstantDecomposition.lean) |
| [HornConstants](HornConstants.lean) | 3 | [ConstantTest](ConstantTest.lean), [HornFiniteRank](HornFiniteRank.lean), [TwinUniversal](TwinUniversal.lean) |
| [HornLarge](HornLarge.lean) | 3 | [HornConstants](HornConstants.lean) |

## Sheets and coefficient spaces

[Read the guide](transport/Colours.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [SheetMatch](SheetMatch.lean) | 5 | [HornLarge](HornLarge.lean) |
| [SheetPrism](SheetPrism.lean) | 3 | [SheetMatch](SheetMatch.lean) |
| [SheetPairs](SheetPairs.lean) | 4 | [SheetPrism](SheetPrism.lean) |
| [SheetAverage](SheetAverage.lean) | 3 | [SheetPairs](SheetPairs.lean) |
| [SheetPrimitive](SheetPrimitive.lean) | 2 | [SheetAverage](SheetAverage.lean) |
| [SheetOrigin](SheetOrigin.lean) | 2 | [SheetPrimitive](SheetPrimitive.lean) |
| [SheetSigned](SheetSigned.lean) | 3 | [SheetOrigin](SheetOrigin.lean) |
| [SheetLeibniz](SheetLeibniz.lean) | 3 | [SheetSigned](SheetSigned.lean) |
| [SheetBuilt](SheetBuilt.lean) | 4 | [SheetLeibniz](SheetLeibniz.lean) |
| [HornReduced](HornReduced.lean) | 2 | [SheetBuilt](SheetBuilt.lean) |
| [HornFrontier](HornFrontier.lean) | 1 | [HornReduced](HornReduced.lean) |
| [CofactorTransversal](CofactorTransversal.lean) | 3 | [CofactorFaces](CofactorFaces.lean) |
| [CofactorSchreier](CofactorSchreier.lean) | 2 | [CofactorTransversal](CofactorTransversal.lean) |
| [CofactorReach](CofactorReach.lean) | 2 | [CofactorSchreier](CofactorSchreier.lean) |
| [CofactorIndex](CofactorIndex.lean) | 4 | [CofactorReach](CofactorReach.lean) |
| [CofactorNormal](CofactorNormal.lean) | 4 | [CofactorIndex](CofactorIndex.lean) |
| [CofactorPreimage](CofactorPreimage.lean) | 3 | [CofactorNormal](CofactorNormal.lean), [FibreCover](FibreCover.lean) |
| [CofactorCost](CofactorCost.lean) | 3 | [CofactorPreimage](CofactorPreimage.lean) |
| [CoefficientSpace](CoefficientSpace.lean) | 4 | [CofactorCost](CofactorCost.lean), [HornFrontier](HornFrontier.lean) |
| [CoefficientOps](CoefficientOps.lean) | 7 | [CoefficientSpace](CoefficientSpace.lean) |
| [CoefficientCorner](CoefficientCorner.lean) | 4 | [CoefficientOps](CoefficientOps.lean) |
| [CoefficientBuild](CoefficientBuild.lean) | 3 | [CoefficientCorner](CoefficientCorner.lean) |
| [CoefficientDescend](CoefficientDescend.lean) | 4 | [CoefficientBuild](CoefficientBuild.lean) |
| [CoefficientCover](CoefficientCover.lean) | 4 | [CoefficientDescend](CoefficientDescend.lean) |
| [CoefficientObstruction](CoefficientObstruction.lean) | 3 | [CoefficientCover](CoefficientCover.lean) |
| [HornUnbounded](HornUnbounded.lean) | 3 | [CoefficientObstruction](CoefficientObstruction.lean) |
| [HornGrowth](HornGrowth.lean) | 2 | [HornUnbounded](HornUnbounded.lean) |

## Trace and spectral tests

[Read the guide](transport/Spectra.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [TraceWords](TraceWords.lean) | 7 | [HornGrowth](HornGrowth.lean) |
| [TracePlateau](TracePlateau.lean) | 3 | [TraceWords](TraceWords.lean) |
| [TraceGrowth](TraceGrowth.lean) | 3 | [TracePlateau](TracePlateau.lean) |
| [TracePairing](TracePairing.lean) | 3 | [TraceGrowth](TraceGrowth.lean) |
| [TraceWindow](TraceWindow.lean) | 4 | [TracePairing](TracePairing.lean) |
| [TraceFull](TraceFull.lean) | 3 | [TraceWindow](TraceWindow.lean) |
| [TracePeel](TracePeel.lean) | 1 | [TraceFull](TraceFull.lean) |
| [TraceRoots](TraceRoots.lean) | 4 | [TracePeel](TracePeel.lean) |
| [TraceBlocks](TraceBlocks.lean) | 4 | [TraceRoots](TraceRoots.lean) |
| [TraceEigen](TraceEigen.lean) | 4 | [TraceBlocks](TraceBlocks.lean) |
| [TraceCriterion](TraceCriterion.lean) | 4 | [TraceEigen](TraceEigen.lean) |
| [TraceIntegral](TraceIntegral.lean) | 3 | [TraceCriterion](TraceCriterion.lean) |
| [HornAlphabet](HornAlphabet.lean) | 4 | [TraceIntegral](TraceIntegral.lean) |
| [HornSpectrum](HornSpectrum.lean) | 3 | [HornAlphabet](HornAlphabet.lean) |
| [HornField](HornField.lean) | 3 | [HornSpectrum](HornSpectrum.lean) |
| [TraceSupport](TraceSupport.lean) | 3 | [HornField](HornField.lean) |
| [HornEigenWord](HornEigenWord.lean) | 3 | [TraceSupport](TraceSupport.lean) |
| [CofactorTransport](CofactorTransport.lean) | 3 | [HornEigenWord](HornEigenWord.lean) |
| [CofactorShift](CofactorShift.lean) | 2 | [CofactorTransport](CofactorTransport.lean) |
| [CofactorArrows](CofactorArrows.lean) | 4 | [CofactorShift](CofactorShift.lean) |
| [CofactorDeterminants](CofactorDeterminants.lean) | 3 | [CofactorArrows](CofactorArrows.lean) |
| [CofactorBoth](CofactorBoth.lean) | 2 | [CofactorDeterminants](CofactorDeterminants.lean) |
| [HornAllFaces](HornAllFaces.lean) | 2 | [CofactorBoth](CofactorBoth.lean) |
| [HornWhole](HornWhole.lean) | 6 | [HornAllFaces](HornAllFaces.lean) |
| [CoefficientDouble](CoefficientDouble.lean) | 2 | [HornWhole](HornWhole.lean) |
| [HornAllRanks](HornAllRanks.lean) | 5 | [CoefficientDouble](CoefficientDouble.lean) |

## Separate face cancellation

[Read the guide](transport/Trades.md) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [OrderedPeaks](OrderedPeaks.lean) | 14 | [HornAllRanks](HornAllRanks.lean) |
| [OrderedCoordinates](OrderedCoordinates.lean) | 10 | [OrderedPeaks](OrderedPeaks.lean) |
| [OrderedSigns](OrderedSigns.lean) | 10 | [OrderedCoordinates](OrderedCoordinates.lean) |
| [OrderedFilling](OrderedFilling.lean) | 7 | [OrderedSigns](OrderedSigns.lean), [HornSheets](HornSheets.lean) |
| [RatioSource](RatioSource.lean) | 12 | [OrderedCoordinates](OrderedCoordinates.lean), [HornCover](HornCover.lean), [AnchorVirtual](AnchorVirtual.lean) |
| [RatioMoves](RatioMoves.lean) | 7 | [RatioSource](RatioSource.lean) |
| [RatioSupport](RatioSupport.lean) | 9 | [RatioMoves](RatioMoves.lean) |
| [SegreBlock](SegreBlock.lean) | 7 | [RatioSupport](RatioSupport.lean) |

## Trilogarithm specialization

[Read the guide](transport/trilogarithm/) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [TrilogCoordinates](TrilogCoordinates.lean) | 19 | — |
| [TrilogResidue](TrilogResidue.lean) | 29 | [TrilogCoordinates](TrilogCoordinates.lean) |
| [TrilogPoles](TrilogPoles.lean) | 23 | [TrilogResidue](TrilogResidue.lean) |
| [TrilogOrderCases](TrilogOrderCases.lean) | 26 | [TrilogPoles](TrilogPoles.lean) |
| [TrilogMinimum](TrilogMinimum.lean) | 11 | [TrilogOrderCases](TrilogOrderCases.lean) |
| [TrilogIdentity](TrilogIdentity.lean) | 10 | [TrilogMinimum](TrilogMinimum.lean) |
| [TrilogQuotient](TrilogQuotient.lean) | 12 | [TrilogIdentity](TrilogIdentity.lean) |
| [TrilogPentagons](TrilogPentagons.lean) | 13 | [TrilogQuotient](TrilogQuotient.lean) |
| [TrilogLogarithms](TrilogLogarithms.lean) | 13 | [TrilogPentagons](TrilogPentagons.lean) |
| [TrilogCharacters](TrilogCharacters.lean) | 7 | [TrilogLogarithms](TrilogLogarithms.lean) |
| [TrilogCohomology](TrilogCohomology.lean) | 7 | [TrilogCharacters](TrilogCharacters.lean) |
| [TrilogLine](TrilogLine.lean) | 15 | [TrilogCohomology](TrilogCohomology.lean) |

## Local fillings

[Read the guide](transport/jets/) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [JetCost](JetCost.lean) | 4 | [Specialize](Specialize.lean) |
| [JetProduct](JetProduct.lean) | 10 | [JetCost](JetCost.lean) |
| [JetFields](JetFields.lean) | 2 | [JetProduct](JetProduct.lean) |
| [JetPrime](JetPrime.lean) | 3 | [JetFields](JetFields.lean) |
| [JetCofinal](JetCofinal.lean) | 3 | [JetPrime](JetPrime.lean) |
| [JetModels](JetModels.lean) | 1 | [JetCofinal](JetCofinal.lean), [EdgeTests](EdgeTests.lean) |
| [JetDenominator](JetDenominator.lean) | 1 | [JetCofinal](JetCofinal.lean) |
| [JetOpen](JetOpen.lean) | 1 | [JetDenominator](JetDenominator.lean) |
| [JetUnit](JetUnit.lean) | 6 | [JetOpen](JetOpen.lean), [Approximation](Approximation.lean) |
| [JetFinite](JetFinite.lean) | 2 | [JetUnit](JetUnit.lean) |
| [JetPowers](JetPowers.lean) | 4 | [JetFinite](JetFinite.lean) |
| [JetTest](JetTest.lean) | 4 | [JetPowers](JetPowers.lean), [JetModels](JetModels.lean) |
| [JetExclusion](JetExclusion.lean) | 2 | [JetTest](JetTest.lean) |
| [JetFiniteTests](JetFiniteTests.lean) | 5 | [JetExclusion](JetExclusion.lean) |
| [JetContraction](JetContraction.lean) | 4 | [JetPowers](JetPowers.lean) |
| [JetLogBound](JetLogBound.lean) | 2 | [JetContraction](JetContraction.lean) |
| [IncidenceLayer](IncidenceLayer.lean) | 5 | [JetTest](JetTest.lean) |
| [IncidenceTaylor](IncidenceTaylor.lean) | 3 | [IncidenceLayer](IncidenceLayer.lean) |
| [IncidenceLift](IncidenceLift.lean) | 3 | [IncidenceTaylor](IncidenceTaylor.lean) |
| [IncidenceChart](IncidenceChart.lean) | 4 | [IncidenceLift](IncidenceLift.lean) |
| [IncidenceOpen](IncidenceOpen.lean) | 3 | [IncidenceChart](IncidenceChart.lean) |
| [IncidenceTest](IncidenceTest.lean) | 4 | [IncidenceOpen](IncidenceOpen.lean) |

## Word functions

[Read the guide](transport/words/) · [Back to topics](#topics)

| File | Theorems | Direct extension imports |
| --- | ---: | --- |
| [WordPaths](WordPaths.lean) | 7 | — |
| [WordCube](WordCube.lean) | 4 | [WordPaths](WordPaths.lean) |
| [WordFaces](WordFaces.lean) | 6 | [WordCube](WordCube.lean) |
| [WordCone](WordCone.lean) | 7 | [WordFaces](WordFaces.lean) |
| [WordBridge](WordBridge.lean) | 5 | [WordCone](WordCone.lean) |
| [WordNeutral](WordNeutral.lean) | 5 | [WordBridge](WordBridge.lean) |
| [WordPerturb](WordPerturb.lean) | 3 | [WordNeutral](WordNeutral.lean) |
| [WordFiltration](WordFiltration.lean) | 8 | [WordPerturb](WordPerturb.lean) |
| [WordTrace](WordTrace.lean) | 4 | [WordFiltration](WordFiltration.lean) |
| [WordClass](WordClass.lean) | 2 | [WordTrace](WordTrace.lean) |
| [WordBoundary](WordBoundary.lean) | 4 | [WordClass](WordClass.lean) |
| [WordReach](WordReach.lean) | 7 | [WordBoundary](WordBoundary.lean) |
| [WordFinite](WordFinite.lean) | 7 | [WordReach](WordReach.lean) |
| [WordMixed](WordMixed.lean) | 2 | [WordFinite](WordFinite.lean) |
| [WordSwitch](WordSwitch.lean) | 6 | [WordMixed](WordMixed.lean) |
| [WordFlag](WordFlag.lean) | 3 | [WordSwitch](WordSwitch.lean) |
| [WordConjugacy](WordConjugacy.lean) | 3 | [WordFlag](WordFlag.lean) |

_Generated by [transport_index.py](../../tools/transport_index.py)._
