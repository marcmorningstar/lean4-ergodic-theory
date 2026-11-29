# Module renames after `v4.36.0`

The file layout was reorganised after the tag `v4.36.0` so that directories group modules by topic
and file names describe their mathematical content. Only modules moved: no declaration was
renamed, removed or changed, and namespaces are unchanged, so code that refers to declarations
only needs its `import` lines updated (replace each old module by the new one below).

Kinds:

- **moved**: same content, new directory; a prefix repeated by the new directory was dropped
  (`Examples/CatMapMixing` → `Examples/CatMap/Mixing`).
- **renamed**: the name was changed to describe the content (for example `SuspensionFlowExponentFinal`,
  `LowerBoundGlue` or `QuantumSeal` named a stage of the work, not the mathematics).
- **merged**: two small, linearly imported fragments of one topic became one module.

New directories: `Continuous/Entropy`, `Continuous/Suspension` (with `Cocycle`, `Exponent`,
`Livsic`, `Metric`, `TimeOne`), `Entropy/{Partition,Conditional,KolmogorovSinai,Relative,Product}`,
`Examples/CatMap` (with `AdlerWeiss`, `Entropy`, `Suspension`), `Krieger/{Tower,SMB,Coding}`,
`Livsic/{BiShift,Rigidity,Flow}`, `Lyapunov/{Filtration,Forward,Ruelle}`,
`Lyapunov/Singular` (with `Kernel`, `Rank`, `Borel`; the former top-level `Singular/` moved
to `Lyapunov/Singular/Borel`), `Multifractal/{Bernoulli,Renyi,Flow}` (`Multifractal/Source`
became `Multifractal/Flow`), `OperatorEntropy/{DataProcessing,Petz}`.

| Old module | New module | Kind |
|---|---|---|
| `ErgodicTheory.Continuous.FlowAbramov` | `ErgodicTheory.Continuous.Entropy.Abramov` | moved |
| `ErgodicTheory.Continuous.FlowCondEntropyShift` | `ErgodicTheory.Continuous.Entropy.CondEntropyShift` | moved |
| `ErgodicTheory.Continuous.FlowEntropyContinuity` | `ErgodicTheory.Continuous.Entropy.Continuity` | moved |
| `ErgodicTheory.Continuous.QuotientFlowCocycle` | `ErgodicTheory.Continuous.Suspension.Cocycle.Quotient` | renamed |
| `ErgodicTheory.Continuous.ReturnTimeExponent` | `ErgodicTheory.Continuous.Suspension.Exponent.ReturnTime` | moved |
| `ErgodicTheory.Continuous.ReturnTimeTopExponent` | `ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeTop` | moved |
| `ErgodicTheory.Continuous.Suspension` | `ErgodicTheory.Continuous.Suspension.Basic` | moved |
| `ErgodicTheory.Continuous.SuspensionBddRoofExponent` | `ErgodicTheory.Continuous.Suspension.Exponent.BoundedRoof` | renamed |
| `ErgodicTheory.Continuous.SuspensionBetweenReturns` | `ErgodicTheory.Continuous.Suspension.Cocycle.BetweenReturns` | moved |
| `ErgodicTheory.Continuous.SuspensionCoboundary` | `ErgodicTheory.Continuous.Suspension.Livsic.PeriodicObstruction` | renamed |
| `ErgodicTheory.Continuous.SuspensionCocycle` | `ErgodicTheory.Continuous.Suspension.Cocycle.Return` | renamed |
| `ErgodicTheory.Continuous.SuspensionCoverCocycle` | `ErgodicTheory.Continuous.Suspension.Cocycle.Cover` | moved |
| `ErgodicTheory.Continuous.SuspensionCoverFlow` | `ErgodicTheory.Continuous.Suspension.Cocycle.CoverFlow` | moved |
| `ErgodicTheory.Continuous.SuspensionDescent` | `ErgodicTheory.Continuous.Suspension.Cocycle.Descent` | moved |
| `ErgodicTheory.Continuous.SuspensionDisintegration` | `ErgodicTheory.Continuous.Suspension.Disintegration` | moved |
| `ErgodicTheory.Continuous.SuspensionEntropyDescent` | `ErgodicTheory.Continuous.Suspension.TimeOne.Entropy` | renamed |
| `ErgodicTheory.Continuous.SuspensionExponentDescent` | `ErgodicTheory.Continuous.Suspension.Exponent.QuotientDescent` | renamed |
| `ErgodicTheory.Continuous.SuspensionExponentSetEquiv` | `ErgodicTheory.Continuous.Suspension.Exponent.ExponentSet` | merged |
| `ErgodicTheory.Continuous.SuspensionExponentSetMeasurable` | `ErgodicTheory.Continuous.Suspension.Exponent.ExponentSet` | merged |
| `ErgodicTheory.Continuous.SuspensionFactor` | `ErgodicTheory.Continuous.Suspension.Factor` | moved |
| `ErgodicTheory.Continuous.SuspensionFlow` | `ErgodicTheory.Continuous.Suspension.Flow` | moved |
| `ErgodicTheory.Continuous.SuspensionFlowCocycle` | `ErgodicTheory.Continuous.Suspension.Cocycle.Section` | renamed |
| `ErgodicTheory.Continuous.SuspensionFlowExponent` | `ErgodicTheory.Continuous.Suspension.Exponent.AlongReturns` | renamed |
| `ErgodicTheory.Continuous.SuspensionFlowExponentFinal` | `ErgodicTheory.Continuous.Suspension.Exponent.Unconditional` | merged |
| `ErgodicTheory.Continuous.SuspensionFlowExponentQuotient` | `ErgodicTheory.Continuous.Suspension.Exponent.QuotientFunction` | renamed |
| `ErgodicTheory.Continuous.SuspensionFlowExponentValue` | `ErgodicTheory.Continuous.Suspension.Exponent.Unconditional` | merged |
| `ErgodicTheory.Continuous.SuspensionFlowMP` | `ErgodicTheory.Continuous.Suspension.FlowMeasurePreserving` | renamed |
| `ErgodicTheory.Continuous.SuspensionFullTimeExponent` | `ErgodicTheory.Continuous.Suspension.Exponent.FullTime` | renamed |
| `ErgodicTheory.Continuous.SuspensionGrowthDescent` | `ErgodicTheory.Continuous.Suspension.Exponent.GrowthDescent` | moved |
| `ErgodicTheory.Continuous.SuspensionLapCount` | `ErgodicTheory.Continuous.Suspension.Cocycle.LapCount` | moved |
| `ErgodicTheory.Continuous.SuspensionLivsic` | `ErgodicTheory.Continuous.Suspension.Livsic.ConstRoof` | renamed |
| `ErgodicTheory.Continuous.SuspensionMeasure` | `ErgodicTheory.Continuous.Suspension.Measure` | moved |
| `ErgodicTheory.Continuous.SuspensionMeasureContinuity` | `ErgodicTheory.Continuous.Suspension.MeasureContinuity` | moved |
| `ErgodicTheory.Continuous.SuspensionMeasureTransfer` | `ErgodicTheory.Continuous.Suspension.SectionMeasure` | renamed |
| `ErgodicTheory.Continuous.SuspensionMetric` | `ErgodicTheory.Continuous.Suspension.Metric.BowenWalters` | renamed |
| `ErgodicTheory.Continuous.SuspensionMetricVar` | `ErgodicTheory.Continuous.Suspension.Metric.BowenWaltersVarRoof` | renamed |
| `ErgodicTheory.Continuous.SuspensionNlap` | `ErgodicTheory.Continuous.Suspension.Cocycle.LapNorm` | renamed |
| `ErgodicTheory.Continuous.SuspensionPartialSumExponent` | `ErgodicTheory.Continuous.Suspension.Exponent.FullSpectrum` | renamed |
| `ErgodicTheory.Continuous.SuspensionQuotientImage` | `ErgodicTheory.Continuous.Suspension.Exponent.QuotientImage` | renamed |
| `ErgodicTheory.Continuous.SuspensionRescale` | `ErgodicTheory.Continuous.Suspension.Rescale` | moved |
| `ErgodicTheory.Continuous.SuspensionReturnTimeMeasurable` | `ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeMeasurable` | moved |
| `ErgodicTheory.Continuous.SuspensionRouteDist` | `ErgodicTheory.Continuous.Suspension.Metric.RouteDist` | moved |
| `ErgodicTheory.Continuous.SuspensionSpace` | `ErgodicTheory.Continuous.Suspension.Space` | moved |
| `ErgodicTheory.Continuous.SuspensionSpaceExponent` | `ErgodicTheory.Continuous.Suspension.Exponent.OnQuotient` | renamed |
| `ErgodicTheory.Continuous.SuspensionSpaceExponentValue` | `ErgodicTheory.Continuous.Suspension.Exponent.QuotientValue` | renamed |
| `ErgodicTheory.Continuous.SuspensionStandardBorel` | `ErgodicTheory.Continuous.Suspension.StandardBorel` | moved |
| `ErgodicTheory.Continuous.SuspensionTimeOneCoeff` | `ErgodicTheory.Continuous.Suspension.TimeOne.FourierCoeff` | renamed |
| `ErgodicTheory.Continuous.SuspensionTimeOneErgodic` | `ErgodicTheory.Continuous.Suspension.TimeOne.Ergodic` | moved |
| `ErgodicTheory.Continuous.SuspensionTimeOneParseval` | `ErgodicTheory.Continuous.Suspension.TimeOne.Parseval` | moved |
| `ErgodicTheory.Entropy.CondBlockSubadditive` | `ErgodicTheory.Entropy.Conditional.BlockSubadditive` | moved |
| `ErgodicTheory.Entropy.CondChainRule` | `ErgodicTheory.Entropy.Conditional.ChainRule` | moved |
| `ErgodicTheory.Entropy.CondChainRuleSup` | `ErgodicTheory.Entropy.Conditional.ChainRuleSigmaAlgebra` | renamed |
| `ErgodicTheory.Entropy.CondEntropyContinuous` | `ErgodicTheory.Entropy.Conditional.Continuity` | renamed |
| `ErgodicTheory.Entropy.CondEntropyRefineZero` | `ErgodicTheory.Entropy.Conditional.RefiningLimit` | renamed |
| `ErgodicTheory.Entropy.CondExpEquivariant` | `ErgodicTheory.Entropy.Conditional.CondExpEquivariant` | moved |
| `ErgodicTheory.Entropy.CondGivenPartitionBridge` | `ErgodicTheory.Entropy.Conditional.GivenPartition` | renamed |
| `ErgodicTheory.Entropy.CondJointPullback` | `ErgodicTheory.Entropy.Conditional.JointPullback` | moved |
| `ErgodicTheory.Entropy.CondKSEntropy` | `ErgodicTheory.Entropy.Relative.Basic` | moved |
| `ErgodicTheory.Entropy.CondKSEntropyCondBound` | `ErgodicTheory.Entropy.Relative.CondBound` | moved |
| `ErgodicTheory.Entropy.CondKSEntropyConjugacy` | `ErgodicTheory.Entropy.Relative.Conjugacy` | moved |
| `ErgodicTheory.Entropy.CondKSEntropySystem` | `ErgodicTheory.Entropy.Relative.System` | moved |
| `ErgodicTheory.Entropy.CondKSMovingLimit` | `ErgodicTheory.Entropy.Relative.MovingLimit` | moved |
| `ErgodicTheory.Entropy.CondMono` | `ErgodicTheory.Entropy.Conditional.Mono` | moved |
| `ErgodicTheory.Entropy.CondPartition` | `ErgodicTheory.Entropy.Conditional.Basic` | moved |
| `ErgodicTheory.Entropy.CondProductIdEntropy` | `ErgodicTheory.Entropy.Product.RelativeIdentity` | renamed |
| `ErgodicTheory.Entropy.CondPullback` | `ErgodicTheory.Entropy.Conditional.Pullback` | moved |
| `ErgodicTheory.Entropy.FinJoin` | `ErgodicTheory.Entropy.Partition.FinJoin` | moved |
| `ErgodicTheory.Entropy.Join` | `ErgodicTheory.Entropy.Partition.Join` | moved |
| `ErgodicTheory.Entropy.JoinEntropyCompare` | `ErgodicTheory.Entropy.Partition.JoinCompare` | renamed |
| `ErgodicTheory.Entropy.JoinSigmaAlgebra` | `ErgodicTheory.Entropy.Partition.JoinSigmaAlgebra` | moved |
| `ErgodicTheory.Entropy.JoinSubadditive` | `ErgodicTheory.Entropy.Partition.JoinSubadditive` | moved |
| `ErgodicTheory.Entropy.KSEntropy` | `ErgodicTheory.Entropy.KolmogorovSinai.Basic` | moved |
| `ErgodicTheory.Entropy.KSEntropyBounds` | `ErgodicTheory.Entropy.KolmogorovSinai.Bounds` | moved |
| `ErgodicTheory.Entropy.KSEntropyCondBound` | `ErgodicTheory.Entropy.KolmogorovSinai.CondBound` | moved |
| `ErgodicTheory.Entropy.KSEntropyConjugacy` | `ErgodicTheory.Entropy.KolmogorovSinai.Conjugacy` | moved |
| `ErgodicTheory.Entropy.KSEntropyJoin` | `ErgodicTheory.Entropy.KolmogorovSinai.Join` | moved |
| `ErgodicTheory.Entropy.KSEntropyMono` | `ErgodicTheory.Entropy.KolmogorovSinai.Mono` | moved |
| `ErgodicTheory.Entropy.KSEntropyPow` | `ErgodicTheory.Entropy.KolmogorovSinai.Pow` | moved |
| `ErgodicTheory.Entropy.KSEntropyProps` | `ErgodicTheory.Entropy.KolmogorovSinai.Infimum` | renamed |
| `ErgodicTheory.Entropy.KSEntropySystem` | `ErgodicTheory.Entropy.KolmogorovSinai.System` | moved |
| `ErgodicTheory.Entropy.LowerBoundGlue` | `ErgodicTheory.Entropy.KolmogorovSinai.AtomDecayLowerBound` | renamed |
| `ErgodicTheory.Entropy.MargulisRuelleSharpened` | `ErgodicTheory.Entropy.Ruelle.PositivePartProduct` | renamed |
| `ErgodicTheory.Entropy.Partition` | `ErgodicTheory.Entropy.Partition.Basic` | moved |
| `ErgodicTheory.Entropy.PreimageInvariance` | `ErgodicTheory.Entropy.Partition.PreimageInvariance` | moved |
| `ErgodicTheory.Entropy.ProductFactorEntropy` | `ErgodicTheory.Entropy.Product.FactorBound` | renamed |
| `ErgodicTheory.Entropy.ProductIdEntropy` | `ErgodicTheory.Entropy.Product.Identity` | renamed |
| `ErgodicTheory.Entropy.ProductRectangleEntropy` | `ErgodicTheory.Entropy.Product.Rectangle` | moved |
| `ErgodicTheory.Entropy.PullbackPartition` | `ErgodicTheory.Entropy.Partition.Pullback` | moved |
| `ErgodicTheory.Entropy.RateEngine` | `ErgodicTheory.Entropy.BoundedRate` | renamed |
| `ErgodicTheory.Ergodic.Kingman.Core` | `ErgodicTheory.Ergodic.Kingman.Convergence` | renamed |
| `ErgodicTheory.Examples.CatMapAWContraction` | `ErgodicTheory.Examples.CatMap.AdlerWeiss.Contraction` | moved |
| `ErgodicTheory.Examples.CatMapAdlerWeiss` | `ErgodicTheory.Examples.CatMap.AdlerWeiss.Geometry` | renamed |
| `ErgodicTheory.Examples.CatMapAdlerWeissCount` | `ErgodicTheory.Examples.CatMap.AdlerWeiss.PathCount` | renamed |
| `ErgodicTheory.Examples.CatMapAdlerWeissFactor` | `ErgodicTheory.Examples.CatMap.AdlerWeiss.Factor` | moved |
| `ErgodicTheory.Examples.CatMapAdlerWeissGenerator` | `ErgodicTheory.Examples.CatMap.AdlerWeiss.Generator` | moved |
| `ErgodicTheory.Examples.CatMapAdlerWeissMeasure` | `ErgodicTheory.Examples.CatMap.AdlerWeiss.MeasurePartition` | renamed |
| `ErgodicTheory.Examples.CatMapClosing` | `ErgodicTheory.Examples.CatMap.Closing` | moved |
| `ErgodicTheory.Examples.CatMapCoarsePartition` | `ErgodicTheory.Examples.CatMap.AdlerWeiss.CoarsePartition` | moved |
| `ErgodicTheory.Examples.CatMapCoarsePositivity` | `ErgodicTheory.Examples.CatMap.AdlerWeiss.CoarsePositivity` | moved |
| `ErgodicTheory.Examples.CatMapCorrExpansion` | `ErgodicTheory.Examples.CatMap.CorrelationExpansion` | renamed |
| `ErgodicTheory.Examples.CatMapCover` | `ErgodicTheory.Examples.CatMap.Cover` | moved |
| `ErgodicTheory.Examples.CatMapCoverMeasure` | `ErgodicTheory.Examples.CatMap.CoverMeasure` | moved |
| `ErgodicTheory.Examples.CatMapDecay` | `ErgodicTheory.Examples.CatMap.CorrelationDecay` | renamed |
| `ErgodicTheory.Examples.CatMapDerivativeCocycle` | `ErgodicTheory.Examples.CatMap.DerivativeCocycle` | moved |
| `ErgodicTheory.Examples.CatMapEigenShadow` | `ErgodicTheory.Examples.CatMap.EigenShadow` | moved |
| `ErgodicTheory.Examples.CatMapEigenfunction` | `ErgodicTheory.Examples.CatMap.Eigenfunction` | moved |
| `ErgodicTheory.Examples.CatMapEntropy` | `ErgodicTheory.Examples.CatMap.Entropy` | moved |
| `ErgodicTheory.Examples.CatMapEntropyLower` | `ErgodicTheory.Examples.CatMap.Entropy.LowerBound` | renamed |
| `ErgodicTheory.Examples.CatMapExponentRate` | `ErgodicTheory.Examples.CatMap.ExponentRate` | moved |
| `ErgodicTheory.Examples.CatMapFlowCoboundary` | `ErgodicTheory.Examples.CatMap.Suspension.Coboundary` | renamed |
| `ErgodicTheory.Examples.CatMapFourierDecay` | `ErgodicTheory.Examples.CatMap.FourierDecay` | moved |
| `ErgodicTheory.Examples.CatMapGreenKubo` | `ErgodicTheory.Examples.CatMap.GreenKubo` | moved |
| `ErgodicTheory.Examples.CatMapGridPartition` | `ErgodicTheory.Examples.CatMap.Entropy.GridPartition` | moved |
| `ErgodicTheory.Examples.CatMapMixing` | `ErgodicTheory.Examples.CatMap.Mixing` | moved |
| `ErgodicTheory.Examples.CatMapNormForm` | `ErgodicTheory.Examples.CatMap.NormForm` | moved |
| `ErgodicTheory.Examples.CatMapOrbit` | `ErgodicTheory.Examples.CatMap.Orbit` | moved |
| `ErgodicTheory.Examples.CatMapPerPartition` | `ErgodicTheory.Examples.CatMap.RuelleBound` | renamed |
| `ErgodicTheory.Examples.CatMapQuotientFlowCocycle` | `ErgodicTheory.Examples.CatMap.Suspension.QuotientCocycle` | renamed |
| `ErgodicTheory.Examples.CatMapStatistics` | `ErgodicTheory.Examples.CatMap.Statistics` | moved |
| `ErgodicTheory.Examples.CatMapSuspensionDecay` | `ErgodicTheory.Examples.CatMap.Suspension.CorrelationDecay` | renamed |
| `ErgodicTheory.Examples.CatMapSuspensionFlow` | `ErgodicTheory.Examples.CatMap.Suspension.Flow` | moved |
| `ErgodicTheory.Examples.CatMapSuspensionFlowQuotient` | `ErgodicTheory.Examples.CatMap.Suspension.FlowExponentFunction` | renamed |
| `ErgodicTheory.Examples.CatMapSuspensionHolderLivsic` | `ErgodicTheory.Examples.CatMap.Suspension.HolderLivsic` | moved |
| `ErgodicTheory.Examples.CatMapSuspensionLivsic` | `ErgodicTheory.Examples.CatMap.Suspension.Livsic` | moved |
| `ErgodicTheory.Examples.CatMapSuspensionOseledets` | `ErgodicTheory.Examples.CatMap.Suspension.Oseledets` | moved |
| `ErgodicTheory.Examples.CatMapSuspensionTimeOneErgodic` | `ErgodicTheory.Examples.CatMap.Suspension.TimeOneErgodic` | moved |
| `ErgodicTheory.Examples.CatMapSymbolicTower` | `ErgodicTheory.Examples.CatMap.SymbolicTower` | moved |
| `ErgodicTheory.Examples.CatMapTelescope` | `ErgodicTheory.Examples.CatMap.Telescope` | moved |
| `ErgodicTheory.Examples.CatMapToral` | `ErgodicTheory.Examples.CatMap.Toral` | moved |
| `ErgodicTheory.Examples.CatMapTowerPositivity` | `ErgodicTheory.Examples.CatMap.TowerPositivity` | moved |
| `ErgodicTheory.Examples.CatMapVarRoofHolderLivsic` | `ErgodicTheory.Examples.CatMap.Suspension.VarRoofHolderLivsic` | moved |
| `ErgodicTheory.Examples.Rokhlin.AbstractEqui` | `ErgodicTheory.Examples.Rokhlin.UniformJoin` | renamed |
| `ErgodicTheory.Examples.Rokhlin.DoublingCrux` | `ErgodicTheory.Examples.Rokhlin.DoublingJoinCells` | renamed |
| `ErgodicTheory.Krieger.Coding` | `ErgodicTheory.Krieger.GeneratingMod0` | renamed |
| `ErgodicTheory.Krieger.CodingConstruction` | `ErgodicTheory.Krieger.Coding.StageCode` | renamed |
| `ErgodicTheory.Krieger.CodingEstimates` | `ErgodicTheory.Krieger.Coding.Estimates` | moved |
| `ErgodicTheory.Krieger.CodingMeasurable` | `ErgodicTheory.Krieger.Coding.Measurable` | moved |
| `ErgodicTheory.Krieger.CodingStep` | `ErgodicTheory.Krieger.Coding.EntropyBookkeeping` | renamed |
| `ErgodicTheory.Krieger.CodingStepProof` | `ErgodicTheory.Krieger.FiniteGenerator` | renamed |
| `ErgodicTheory.Krieger.FirstReturn` | `ErgodicTheory.Krieger.Tower.FirstReturn` | moved |
| `ErgodicTheory.Krieger.InfoFunction` | `ErgodicTheory.Krieger.SMB.InfoFunction` | moved |
| `ErgodicTheory.Krieger.Krieger` | `ErgodicTheory.Krieger.StageLemma` | renamed |
| `ErgodicTheory.Krieger.MarkerDecode` | `ErgodicTheory.Krieger.Coding.MarkerDecode` | moved |
| `ErgodicTheory.Krieger.MarkerLayout` | `ErgodicTheory.Krieger.Coding.MarkerLayout` | moved |
| `ErgodicTheory.Krieger.NameCount` | `ErgodicTheory.Krieger.SMB.AlgoetCover` | renamed |
| `ErgodicTheory.Krieger.NameCountSharp` | `ErgodicTheory.Krieger.SMB.NameCovering` | renamed |
| `ErgodicTheory.Krieger.RokhlinTower` | `ErgodicTheory.Krieger.Tower.Rokhlin` | moved |
| `ErgodicTheory.Krieger.SMB` | `ErgodicTheory.Krieger.SMB.Basic` | moved |
| `ErgodicTheory.Krieger.SMBLeaves` | `ErgodicTheory.Krieger.SMB.ChungMaker` | renamed |
| `ErgodicTheory.Krieger.SMBPointwise` | `ErgodicTheory.Krieger.SMB.Pointwise` | moved |
| `ErgodicTheory.Krieger.SMBSharp` | `ErgodicTheory.Krieger.SMB.Sharp` | moved |
| `ErgodicTheory.Krieger.Skyscraper` | `ErgodicTheory.Krieger.Tower.Skyscraper` | moved |
| `ErgodicTheory.Krieger.TowerBase` | `ErgodicTheory.Krieger.Tower.CompleteBlockBase` | renamed |
| `ErgodicTheory.Krieger.TypicalNames` | `ErgodicTheory.Krieger.SMB.TypicalNames` | moved |
| `ErgodicTheory.Krieger.TypicalTower` | `ErgodicTheory.Krieger.Tower.TypicalBase` | renamed |
| `ErgodicTheory.Krieger.UpperSMB` | `ErgodicTheory.Krieger.SMB.BreimanTelescoping` | renamed |
| `ErgodicTheory.Livsic.BiShiftClosing` | `ErgodicTheory.Livsic.BiShift.Closing` | moved |
| `ErgodicTheory.Livsic.BiShiftDenseOrbit` | `ErgodicTheory.Livsic.BiShift.DenseOrbit` | moved |
| `ErgodicTheory.Livsic.BiShiftFactor` | `ErgodicTheory.Livsic.BiShift.Factor` | moved |
| `ErgodicTheory.Livsic.BiShiftFull` | `ErgodicTheory.Livsic.BiShift.FullShift` | renamed |
| `ErgodicTheory.Livsic.BiShiftMeasurableRigidity` | `ErgodicTheory.Livsic.BiShift.MeasurableRigidity` | moved |
| `ErgodicTheory.Livsic.BiShiftMetric` | `ErgodicTheory.Livsic.BiShift.Metric` | moved |
| `ErgodicTheory.Livsic.BiShiftProductStructure` | `ErgodicTheory.Livsic.BiShift.ProductStructure` | moved |
| `ErgodicTheory.Livsic.BiShiftStableOscillation` | `ErgodicTheory.Livsic.BiShift.StableOscillation` | moved |
| `ErgodicTheory.Livsic.BiShiftUnstableOscillation` | `ErgodicTheory.Livsic.BiShift.UnstableOscillation` | moved |
| `ErgodicTheory.Livsic.BoundedRigidity` | `ErgodicTheory.Livsic.Rigidity.Bounded` | moved |
| `ErgodicTheory.Livsic.ContinuousRigidity` | `ErgodicTheory.Livsic.Rigidity.Continuous` | moved |
| `ErgodicTheory.Livsic.FlowCoboundary` | `ErgodicTheory.Livsic.Flow.Coboundary` | moved |
| `ErgodicTheory.Livsic.HolderFlowCoboundary` | `ErgodicTheory.Livsic.Flow.HolderConstRoof` | renamed |
| `ErgodicTheory.Livsic.HolderFlowCoboundaryVar` | `ErgodicTheory.Livsic.Flow.HolderVarRoof` | renamed |
| `ErgodicTheory.Livsic.MeasurableRigidity` | `ErgodicTheory.Livsic.Rigidity.Measurable` | moved |
| `ErgodicTheory.Livsic.MeasurableRigidityFull` | `ErgodicTheory.Livsic.Rigidity.MeasurableBernoulli` | renamed |
| `ErgodicTheory.Lyapunov.Extensions.Singular` | `ErgodicTheory.Lyapunov.Singular.Basic` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularBandLimit` | `ErgodicTheory.Lyapunov.Singular.BandLimit` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularDet` | `ErgodicTheory.Lyapunov.Singular.Det` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularDimMeasurable` | `ErgodicTheory.Lyapunov.Singular.DimMeasurable` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularEventualKernel` | `ErgodicTheory.Lyapunov.Singular.Kernel.Eventual` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularEventualKernelProjector` | `ErgodicTheory.Lyapunov.Singular.Kernel.EventualProjector` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularExponent` | `ErgodicTheory.Lyapunov.Singular.Exponent` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularExponentBounds` | `ErgodicTheory.Lyapunov.Singular.ExponentBounds` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularExponentTop` | `ErgodicTheory.Lyapunov.Singular.ExponentTop` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularFiltration` | `ErgodicTheory.Lyapunov.Singular.Filtration` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularGraded` | `ErgodicTheory.Lyapunov.Singular.GradedOverlap` | renamed |
| `ErgodicTheory.Lyapunov.Extensions.SingularIndexExponent` | `ErgodicTheory.Lyapunov.Singular.IndexExponent` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularKernelEquivariant` | `ErgodicTheory.Lyapunov.Singular.Kernel.Equivariant` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularKernelMeasurableGraph` | `ErgodicTheory.Lyapunov.Singular.Kernel.MeasurableGraph` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularKernelProjector` | `ErgodicTheory.Lyapunov.Singular.Kernel.Projector` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularKernelStratum` | `ErgodicTheory.Lyapunov.Singular.Kernel.Stratum` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularKernelSubmodule` | `ErgodicTheory.Lyapunov.Singular.Kernel.Submodule` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularLambdaBarFiltration` | `ErgodicTheory.Lyapunov.Singular.LambdaBarFiltration` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularOseledets` | `ErgodicTheory.Lyapunov.Singular.Oseledets` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularRank` | `ErgodicTheory.Lyapunov.Singular.Rank.Basic` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularRankMeasurable` | `ErgodicTheory.Lyapunov.Singular.Rank.Measurable` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularRankMeasurable2` | `ErgodicTheory.Lyapunov.Singular.Rank.Minor` | merged |
| `ErgodicTheory.Lyapunov.Extensions.SingularRankMinor` | `ErgodicTheory.Lyapunov.Singular.Rank.Minor` | merged |
| `ErgodicTheory.Lyapunov.Extensions.SingularSlowSpace` | `ErgodicTheory.Lyapunov.Singular.SlowSpace` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularSpectralValues` | `ErgodicTheory.Lyapunov.Singular.SpectralValues` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularSpectrumConstant` | `ErgodicTheory.Lyapunov.Singular.SpectrumConstant` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularSublevelEventual` | `ErgodicTheory.Lyapunov.Singular.SublevelEventual` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularSublevelProjector` | `ErgodicTheory.Lyapunov.Singular.SublevelProjector` | moved |
| `ErgodicTheory.Lyapunov.Extensions.SingularSubspaceDist` | `ErgodicTheory.Lyapunov.Singular.SubspaceDist` | moved |
| `ErgodicTheory.Lyapunov.FiltrationFromInterfaces` | `ErgodicTheory.Lyapunov.Filtration.FromInterfaces` | moved |
| `ErgodicTheory.Lyapunov.FiltrationFromSpectralIdent` | `ErgodicTheory.Lyapunov.Filtration.FromSpectralIdent` | moved |
| `ErgodicTheory.Lyapunov.FiltrationFromSpectralUpper` | `ErgodicTheory.Lyapunov.Filtration.FromSpectralUpper` | moved |
| `ErgodicTheory.Lyapunov.FiltrationFromTopGapEnvelope` | `ErgodicTheory.Lyapunov.Filtration.FromTopGapEnvelope` | moved |
| `ErgodicTheory.Lyapunov.FiltrationInterfaceReduction` | `ErgodicTheory.Lyapunov.Filtration.InterfaceReduction` | moved |
| `ErgodicTheory.Lyapunov.ForwardAngle` | `ErgodicTheory.Lyapunov.Forward.Angle` | moved |
| `ErgodicTheory.Lyapunov.ForwardGradedOverlap` | `ErgodicTheory.Lyapunov.Forward.GradedOverlap` | moved |
| `ErgodicTheory.Lyapunov.ForwardGradedOverlapTopGap` | `ErgodicTheory.Lyapunov.Forward.GradedOverlapTopGap` | moved |
| `ErgodicTheory.Lyapunov.ForwardMeasurable` | `ErgodicTheory.Lyapunov.Forward.MeasurableProjector` | renamed |
| `ErgodicTheory.Lyapunov.ForwardV` | `ErgodicTheory.Lyapunov.Forward.SpectralFiltration` | renamed |
| `ErgodicTheory.Lyapunov.RuelleCore` | `ErgodicTheory.Lyapunov.Ruelle.SpectralUpperBound` | renamed |
| `ErgodicTheory.Lyapunov.RuelleReverse` | `ErgodicTheory.Lyapunov.Ruelle.ReverseEntryBound` | renamed |
| `ErgodicTheory.Lyapunov.SpectrumResiduals` | `ErgodicTheory.Lyapunov.SpectrumStratumBounds` | renamed |
| `ErgodicTheory.Multifractal.BernoulliDimension` | `ErgodicTheory.Multifractal.Bernoulli.Dimension` | moved |
| `ErgodicTheory.Multifractal.BernoulliEntropy` | `ErgodicTheory.Multifractal.Bernoulli.Entropy` | moved |
| `ErgodicTheory.Multifractal.BernoulliErgodic` | `ErgodicTheory.Multifractal.Bernoulli.Ergodic` | moved |
| `ErgodicTheory.Multifractal.BernoulliHeterogeneous` | `ErgodicTheory.Multifractal.Bernoulli.Heterogeneous` | moved |
| `ErgodicTheory.Multifractal.BernoulliSuspensionCondEntropy` | `ErgodicTheory.Multifractal.Bernoulli.Suspension.CondEntropy` | moved |
| `ErgodicTheory.Multifractal.BernoulliSuspensionEntropy` | `ErgodicTheory.Multifractal.Bernoulli.Suspension.TimeOneEntropy` | renamed |
| `ErgodicTheory.Multifractal.BernoulliSuspensionFlow` | `ErgodicTheory.Multifractal.Bernoulli.Suspension.FlowEntropy` | renamed |
| `ErgodicTheory.Multifractal.BernoulliSuspensionFlowErgodic` | `ErgodicTheory.Multifractal.Bernoulli.Suspension.FlowErgodic` | moved |
| `ErgodicTheory.Multifractal.BernoulliSuspensionTimeOneErgodic` | `ErgodicTheory.Multifractal.Bernoulli.Suspension.TimeOneErgodic` | moved |
| `ErgodicTheory.Multifractal.BernoulliSuspensionWitness` | `ErgodicTheory.Multifractal.Bernoulli.Suspension.MultifractalWitness` | renamed |
| `ErgodicTheory.Multifractal.BernoulliTwoSided` | `ErgodicTheory.Multifractal.Bernoulli.TwoSided.Basic` | moved |
| `ErgodicTheory.Multifractal.BernoulliTwoSidedEntropy` | `ErgodicTheory.Multifractal.Bernoulli.TwoSided.Entropy` | moved |
| `ErgodicTheory.Multifractal.BernoulliTwoSidedErgodic` | `ErgodicTheory.Multifractal.Bernoulli.TwoSided.Ergodic` | moved |
| `ErgodicTheory.Multifractal.BernoulliTwoSidedGenerating` | `ErgodicTheory.Multifractal.Bernoulli.TwoSided.Generating` | moved |
| `ErgodicTheory.Multifractal.BernoulliTwoSidedMixing` | `ErgodicTheory.Multifractal.Bernoulli.TwoSided.Mixing` | moved |
| `ErgodicTheory.Multifractal.BernoulliTwoSidedSystemEntropy` | `ErgodicTheory.Multifractal.Bernoulli.TwoSided.SystemEntropy` | moved |
| `ErgodicTheory.Multifractal.RenyiBernoulli` | `ErgodicTheory.Multifractal.Renyi.Bernoulli` | moved |
| `ErgodicTheory.Multifractal.RenyiEntropy` | `ErgodicTheory.Multifractal.Renyi.Entropy` | moved |
| `ErgodicTheory.Multifractal.RenyiRate` | `ErgodicTheory.Multifractal.Renyi.Rate` | moved |
| `ErgodicTheory.Multifractal.Source.FlowEmpirical` | `ErgodicTheory.Multifractal.Flow.Empirical` | moved |
| `ErgodicTheory.Multifractal.Source.FlowPartition` | `ErgodicTheory.Multifractal.Flow.Partition` | moved |
| `ErgodicTheory.Multifractal.SymbolicDimensionBernoulli` | `ErgodicTheory.Multifractal.Bernoulli.SymbolicDimension` | moved |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianCornerFull` | `ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianCornerSystem` | renamed |
| `ErgodicTheory.OperatorEntropy.GrowingTower.SealLift` | `ErgodicTheory.OperatorEntropy.GrowingTower.DephasingLift` | renamed |
| `ErgodicTheory.OperatorEntropy.GrowingTower.World` | `ErgodicTheory.OperatorEntropy.GrowingTower.FaithfulBlocks` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.ChoiLoewner` | `ErgodicTheory.OperatorEntropy.Petz.ChoiLoewner` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.ContractionRigidity` | `ErgodicTheory.OperatorEntropy.Petz.ContractionRigidity` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.DataProcessing` | `ErgodicTheory.OperatorEntropy.DataProcessing.Twirl` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.DataProcessingCPTP` | `ErgodicTheory.OperatorEntropy.DataProcessing.Channels` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.DataProcessingGeneral` | `ErgodicTheory.OperatorEntropy.DataProcessing.GeneralInput` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.DataProcessingKraus` | `ErgodicTheory.OperatorEntropy.DataProcessing.Kraus` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.IsometryRigidity` | `ErgodicTheory.OperatorEntropy.Petz.IsometryRigidity` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.MixedAncillaDilation` | `ErgodicTheory.OperatorEntropy.DataProcessing.MixedAncillaDilation` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzAnalyticContinuation` | `ErgodicTheory.OperatorEntropy.Petz.AnalyticContinuation` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzChannelContraction` | `ErgodicTheory.OperatorEntropy.Petz.ChannelContraction` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzCompression` | `ErgodicTheory.OperatorEntropy.Petz.Compression` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzEqualityGeneral` | `ErgodicTheory.OperatorEntropy.Petz.KrausSufficiency` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzEqualityIntertwine` | `ErgodicTheory.OperatorEntropy.Petz.ModularIntertwining` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzEqualityKernel` | `ErgodicTheory.OperatorEntropy.Petz.QuadraticFormKernel` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzEqualityMixedAncilla` | `ErgodicTheory.OperatorEntropy.Petz.MixedAncillaSufficiency` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzEqualitySufficiency` | `ErgodicTheory.OperatorEntropy.Petz.PartialTraceSufficiency` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzKadison` | `ErgodicTheory.OperatorEntropy.Petz.KadisonSchwarz` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzReconciliation` | `ErgodicTheory.OperatorEntropy.Petz.TwistedIsometry` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzSupport` | `ErgodicTheory.OperatorEntropy.Petz.Support` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzTheorem` | `ErgodicTheory.OperatorEntropy.Petz.Theorem` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.PetzVecBridge` | `ErgodicTheory.OperatorEntropy.Petz.Vectorisation` | renamed |
| `ErgodicTheory.OperatorEntropy.Lieb.RectOperatorJensen` | `ErgodicTheory.OperatorEntropy.Petz.RectOperatorJensen` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.ResolventSpan` | `ErgodicTheory.OperatorEntropy.Petz.ResolventSpan` | moved |
| `ErgodicTheory.OperatorEntropy.Lieb.StrictLog` | `ErgodicTheory.OperatorEntropy.Petz.StrictLog` | moved |
| `ErgodicTheory.OperatorEntropy.PetzRecovery` | `ErgodicTheory.OperatorEntropy.Petz.RecoveryMap` | renamed |
| `ErgodicTheory.OperatorEntropy.QuantumSeal` | `ErgodicTheory.OperatorEntropy.DephasingNoRecovery` | renamed |
| `ErgodicTheory.OperatorEntropy.StinespringReduction` | `ErgodicTheory.OperatorEntropy.DataProcessing.StinespringReduction` | moved |
| `ErgodicTheory.Singular.JointMeasurableLambdaBar` | `ErgodicTheory.Lyapunov.Singular.Borel.JointMeasurableLambdaBar` | moved |
| `ErgodicTheory.Singular.LambdaBarEReal` | `ErgodicTheory.Lyapunov.Singular.Borel.LambdaBarEReal` | moved |
| `ErgodicTheory.Singular.MeasurableProjection` | `ErgodicTheory.Lyapunov.Singular.Borel.MeasurableProjection` | moved |
| `ErgodicTheory.Singular.SingularFiltrationBorel` | `ErgodicTheory.Lyapunov.Singular.Borel.Filtration` | moved |
| `ErgodicTheory.Singular.SingularFiltrationMeasurable` | `ErgodicTheory.Lyapunov.Singular.Borel.FiltrationAEMeasurable` | renamed |
| `ErgodicTheory.Singular.StarProjectionPolar` | `ErgodicTheory.Lyapunov.Singular.Borel.StarProjectionPolar` | moved |
| `ErgodicTheory.TwoSided.SplittingAssembly` | `ErgodicTheory.TwoSided.Splitting` | renamed |
| `ErgodicTheory.TwoSided.StrongExport` | `ErgodicTheory.TwoSided.ForwardFiltration` | renamed |

## Phase-6 audit renames (part 6c)

| Old module | New module | Kind |
|---|---|---|
| `ErgodicTheory.Continuous.Suspension.Exponent.Unconditional` | `ErgodicTheory.Continuous.Suspension.Exponent.SpaceLevel` | renamed |
| `ErgodicTheory.Multifractal.Bernoulli.Suspension.MultifractalWitness` | `ErgodicTheory.Multifractal.Bernoulli.Suspension.RenyiDimension` | renamed |

## Phase-6 audit renames (part 6d)

| Old module | New module | Kind |
|---|---|---|
| `OperatorEntropy.AlickiFannes.ReservoirSaturation` | `OperatorEntropy.AlickiFannes.PauliPartition` | renamed |
| `OperatorEntropy.AlickiFannes.NonCommutativeCertificate` | `OperatorEntropy.AlickiFannes.NoCommonMasa` | renamed |
| `OperatorEntropy.GrowingTower.FaithfulBlocks` | `OperatorEntropy.GrowingTower.BlockPosDef` | renamed |
| `OperatorEntropy.GrowingTower.DephasingLift` | `OperatorEntropy.GrowingTower.PartialDephasing` | renamed |

New modules: `OperatorEntropy.Lieb.JointConvexityStates`,
`ErgodicTheory.Examples.Rokhlin.DoublingAlickiFannes`.

## The `OperatorEntropy` library

After the reorganisation above, the finite-dimensional quantum layer became a separate Lean
library `OperatorEntropy` (sources in the top-level directory `OperatorEntropy/`, root module
`OperatorEntropy`). Unlike the moves above, this one also changes namespaces, by a prefix only:

- declarations `ErgodicTheory.OperatorEntropy.*` are now `OperatorEntropy.*`;
- the declarations of the three modules that use Kolmogorov–Sinai entropy (`AbelianCorner`,
  `AbelianCornerSystem`, `AbelianFekete`) moved from `ErgodicTheory.OperatorEntropy.AlickiFannes.*`
  to `ErgodicTheory.Quantum.*` and stay in the `ErgodicTheory` library;
- `ErgodicTheory.rate_to_zero_of_cumulative_bounded` and `ErgodicTheory.sum_negMulLog_le_log_card`,
  used only by the quantum layer, are now `OperatorEntropy.rate_to_zero_of_cumulative_bounded` and
  `OperatorEntropy.sum_negMulLog_le_log_card`.

No declaration was otherwise renamed, removed or changed.

| Old module | New module |
|---|---|
| `ErgodicTheory.Entropy.BoundedRate` | `OperatorEntropy.Analysis.BoundedRate` |
| `ErgodicTheory.Entropy.NegMulLogBound` | `OperatorEntropy.Analysis.NegMulLogBound` |
| `ErgodicTheory.OperatorEntropy` | `OperatorEntropy` |
| `ErgodicTheory.OperatorEntropy.Additivity` | `OperatorEntropy.Additivity` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianCorner` | `ErgodicTheory.Quantum.AbelianCorner` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianCornerSystem` | `ErgodicTheory.Quantum.AbelianCornerSystem` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianFekete` | `ErgodicTheory.Quantum.AbelianFekete` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianRestriction` | `OperatorEntropy.AlickiFannes.AbelianRestriction` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.Construction` | `OperatorEntropy.AlickiFannes.Construction` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.FiniteDimZero` | `OperatorEntropy.AlickiFannes.FiniteDimZero` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.GramFactorization` | `OperatorEntropy.AlickiFannes.GramFactorization` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.NonCommutativeCertificate` | `OperatorEntropy.AlickiFannes.NonCommutativeCertificate` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.Refinement` | `OperatorEntropy.AlickiFannes.Refinement` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.ReservoirSaturation` | `OperatorEntropy.AlickiFannes.ReservoirSaturation` |
| `ErgodicTheory.OperatorEntropy.AlickiFannes.SubadditivityCounterexample` | `OperatorEntropy.AlickiFannes.SubadditivityCounterexample` |
| `ErgodicTheory.OperatorEntropy.Basic` | `OperatorEntropy.Basic` |
| `ErgodicTheory.OperatorEntropy.DataProcessing.Channels` | `OperatorEntropy.DataProcessing.Channels` |
| `ErgodicTheory.OperatorEntropy.DataProcessing.GeneralInput` | `OperatorEntropy.DataProcessing.GeneralInput` |
| `ErgodicTheory.OperatorEntropy.DataProcessing.Kraus` | `OperatorEntropy.DataProcessing.Kraus` |
| `ErgodicTheory.OperatorEntropy.DataProcessing.MixedAncillaDilation` | `OperatorEntropy.DataProcessing.MixedAncillaDilation` |
| `ErgodicTheory.OperatorEntropy.DataProcessing.StinespringReduction` | `OperatorEntropy.DataProcessing.StinespringReduction` |
| `ErgodicTheory.OperatorEntropy.DataProcessing.Twirl` | `OperatorEntropy.DataProcessing.Twirl` |
| `ErgodicTheory.OperatorEntropy.DephasingNoRecovery` | `OperatorEntropy.DephasingNoRecovery` |
| `ErgodicTheory.OperatorEntropy.DiagonalSpectrum` | `OperatorEntropy.DiagonalSpectrum` |
| `ErgodicTheory.OperatorEntropy.EntropyPure` | `OperatorEntropy.EntropyPure` |
| `ErgodicTheory.OperatorEntropy.EntropyRank` | `OperatorEntropy.EntropyRank` |
| `ErgodicTheory.OperatorEntropy.EntropyStrictPos` | `OperatorEntropy.EntropyStrictPos` |
| `ErgodicTheory.OperatorEntropy.GrowingTower.ChainAlgebra` | `OperatorEntropy.GrowingTower.ChainAlgebra` |
| `ErgodicTheory.OperatorEntropy.GrowingTower.ChainState` | `OperatorEntropy.GrowingTower.ChainState` |
| `ErgodicTheory.OperatorEntropy.GrowingTower.DephasingLift` | `OperatorEntropy.GrowingTower.DephasingLift` |
| `ErgodicTheory.OperatorEntropy.GrowingTower.FaithfulBlocks` | `OperatorEntropy.GrowingTower.FaithfulBlocks` |
| `ErgodicTheory.OperatorEntropy.GrowingTower.ModularClock` | `OperatorEntropy.GrowingTower.ModularClock` |
| `ErgodicTheory.OperatorEntropy.GrowingTower.QuantumBernoulli` | `OperatorEntropy.GrowingTower.QuantumBernoulli` |
| `ErgodicTheory.OperatorEntropy.GrowingTower.Tower` | `OperatorEntropy.GrowingTower.Tower` |
| `ErgodicTheory.OperatorEntropy.Klein` | `OperatorEntropy.Klein` |
| `ErgodicTheory.OperatorEntropy.KroneckerSpectrum` | `OperatorEntropy.KroneckerSpectrum` |
| `ErgodicTheory.OperatorEntropy.Lieb.Dilation` | `OperatorEntropy.Lieb.Dilation` |
| `ErgodicTheory.OperatorEntropy.Lieb.JointConvexity` | `OperatorEntropy.Lieb.JointConvexity` |
| `ErgodicTheory.OperatorEntropy.Lieb.ModularOperator` | `OperatorEntropy.Lieb.ModularOperator` |
| `ErgodicTheory.OperatorEntropy.Lieb.OperatorConvex` | `OperatorEntropy.Lieb.OperatorConvex` |
| `ErgodicTheory.OperatorEntropy.Lieb.Perspective` | `OperatorEntropy.Lieb.Perspective` |
| `ErgodicTheory.OperatorEntropy.Lieb.UnitaryCompletion` | `OperatorEntropy.Lieb.UnitaryCompletion` |
| `ErgodicTheory.OperatorEntropy.PartialTrace` | `OperatorEntropy.PartialTrace` |
| `ErgodicTheory.OperatorEntropy.PartialTraceKraus` | `OperatorEntropy.PartialTraceKraus` |
| `ErgodicTheory.OperatorEntropy.Petz.AnalyticContinuation` | `OperatorEntropy.Petz.AnalyticContinuation` |
| `ErgodicTheory.OperatorEntropy.Petz.ChannelContraction` | `OperatorEntropy.Petz.ChannelContraction` |
| `ErgodicTheory.OperatorEntropy.Petz.ChoiLoewner` | `OperatorEntropy.Petz.ChoiLoewner` |
| `ErgodicTheory.OperatorEntropy.Petz.Compression` | `OperatorEntropy.Petz.Compression` |
| `ErgodicTheory.OperatorEntropy.Petz.ContractionRigidity` | `OperatorEntropy.Petz.ContractionRigidity` |
| `ErgodicTheory.OperatorEntropy.Petz.IsometryRigidity` | `OperatorEntropy.Petz.IsometryRigidity` |
| `ErgodicTheory.OperatorEntropy.Petz.KadisonSchwarz` | `OperatorEntropy.Petz.KadisonSchwarz` |
| `ErgodicTheory.OperatorEntropy.Petz.KrausSufficiency` | `OperatorEntropy.Petz.KrausSufficiency` |
| `ErgodicTheory.OperatorEntropy.Petz.MixedAncillaSufficiency` | `OperatorEntropy.Petz.MixedAncillaSufficiency` |
| `ErgodicTheory.OperatorEntropy.Petz.ModularIntertwining` | `OperatorEntropy.Petz.ModularIntertwining` |
| `ErgodicTheory.OperatorEntropy.Petz.PartialTraceSufficiency` | `OperatorEntropy.Petz.PartialTraceSufficiency` |
| `ErgodicTheory.OperatorEntropy.Petz.QuadraticFormKernel` | `OperatorEntropy.Petz.QuadraticFormKernel` |
| `ErgodicTheory.OperatorEntropy.Petz.RecoveryMap` | `OperatorEntropy.Petz.RecoveryMap` |
| `ErgodicTheory.OperatorEntropy.Petz.RectOperatorJensen` | `OperatorEntropy.Petz.RectOperatorJensen` |
| `ErgodicTheory.OperatorEntropy.Petz.ResolventSpan` | `OperatorEntropy.Petz.ResolventSpan` |
| `ErgodicTheory.OperatorEntropy.Petz.StrictLog` | `OperatorEntropy.Petz.StrictLog` |
| `ErgodicTheory.OperatorEntropy.Petz.Support` | `OperatorEntropy.Petz.Support` |
| `ErgodicTheory.OperatorEntropy.Petz.Theorem` | `OperatorEntropy.Petz.Theorem` |
| `ErgodicTheory.OperatorEntropy.Petz.TwistedIsometry` | `OperatorEntropy.Petz.TwistedIsometry` |
| `ErgodicTheory.OperatorEntropy.Petz.Vectorisation` | `OperatorEntropy.Petz.Vectorisation` |
| `ErgodicTheory.OperatorEntropy.RelEntropyAdditivity` | `OperatorEntropy.RelEntropyAdditivity` |
| `ErgodicTheory.OperatorEntropy.RelativeEntropy` | `OperatorEntropy.RelativeEntropy` |
| `ErgodicTheory.OperatorEntropy.Subadditivity` | `OperatorEntropy.Subadditivity` |
