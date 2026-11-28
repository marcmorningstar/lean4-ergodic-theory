/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Cocycle.Basic
import ErgodicTheory.Cocycle.Norm
import ErgodicTheory.Cocycle.FurstenbergKesten
import ErgodicTheory.Cocycle.FurstenbergKestenLimit
import ErgodicTheory.Ergodic.MaximalErgodic
import ErgodicTheory.Ergodic.Birkhoff
import ErgodicTheory.Ergodic.Kingman.Core
import ErgodicTheory.Ergodic.EigenvalueMixing
import ErgodicTheory.Lyapunov.ExteriorNorm.Weyl
import ErgodicTheory.Lyapunov.MeasurableSubspace
import ErgodicTheory.Lyapunov.Measurable
import ErgodicTheory.Lyapunov.Ultrametric
import ErgodicTheory.Lyapunov.GrowthFunction
import ErgodicTheory.Lyapunov.Filtration
import ErgodicTheory.Lyapunov.OseledetsLimit.Limit
import ErgodicTheory.Lyapunov.Forward
import ErgodicTheory.Lyapunov.ForwardAngle
import ErgodicTheory.Lyapunov.ForwardMeasurable
import ErgodicTheory.Lyapunov.ForwardV
import ErgodicTheory.Lyapunov.SpectralMeasurable
import ErgodicTheory.MultiplicativeErgodic
import ErgodicTheory.Lyapunov.FiltrationFromInterfaces
import ErgodicTheory.Lyapunov.FiltrationInterfaceReduction
import ErgodicTheory.Lyapunov.SlowFiltrationMeasurable
import ErgodicTheory.Lyapunov.SpectrumConstancy
import ErgodicTheory.Lyapunov.RuelleCore
import ErgodicTheory.Lyapunov.StratumLogGrowthBounds
import ErgodicTheory.Lyapunov.FiltrationFromSpectralUpper
import ErgodicTheory.Lyapunov.SpectrumResiduals
import ErgodicTheory.Lyapunov.RuelleReverse
import ErgodicTheory.Lyapunov.LimitSlowSpaceSpectralBound
import ErgodicTheory.Lyapunov.LimitEigenbasis
import ErgodicTheory.Lyapunov.FiltrationFromSpectralIdent
import ErgodicTheory.Lyapunov.SpectralIdentification
import ErgodicTheory.Lyapunov.ForwardGradedOverlap
import ErgodicTheory.Lyapunov.FastIndexSpectralEnvelope
import ErgodicTheory.Lyapunov.DimZero
import ErgodicTheory.Lyapunov.ChainRecursion
import ErgodicTheory.Lyapunov.ForwardGradedOverlapTopGap
import ErgodicTheory.Lyapunov.FiltrationFromTopGapEnvelope
import ErgodicTheory.Lyapunov.TopGapEnvelope
import ErgodicTheory.Lyapunov.Extensions.Corollaries
import ErgodicTheory.Lyapunov.Extensions.Spectrum
import ErgodicTheory.Lyapunov.Extensions.ExponentSums
import ErgodicTheory.Lyapunov.Extensions.ExteriorCocycle
import ErgodicTheory.Lyapunov.Extensions.DetIdentity
import ErgodicTheory.Lyapunov.Extensions.Inverse
import ErgodicTheory.Lyapunov.Extensions.Restriction
import ErgodicTheory.Lyapunov.Extensions.NonErgodic
import ErgodicTheory.Lyapunov.Extensions.Regularity
import ErgodicTheory.Lyapunov.Extensions.Singular
import ErgodicTheory.Lyapunov.Extensions.SingularExponent
import ErgodicTheory.Lyapunov.Extensions.SingularExponentBounds
import ErgodicTheory.Lyapunov.Extensions.SingularExponentTop
import ErgodicTheory.Lyapunov.Extensions.SingularDet
import ErgodicTheory.Lyapunov.Extensions.SingularKernelStratum
import ErgodicTheory.Lyapunov.Extensions.SingularRank
import ErgodicTheory.Lyapunov.Extensions.SingularKernelSubmodule
import ErgodicTheory.Lyapunov.Extensions.SingularEventualKernel
import ErgodicTheory.Lyapunov.Extensions.SingularKernelEquivariant
import ErgodicTheory.Lyapunov.Extensions.SingularRankMeasurable
import ErgodicTheory.Lyapunov.Extensions.SingularRankMeasurable2
import ErgodicTheory.Lyapunov.Extensions.SingularRankMinor
import ErgodicTheory.Lyapunov.Extensions.SingularDimMeasurable
import ErgodicTheory.Lyapunov.Extensions.SingularKernelMeasurableGraph
import ErgodicTheory.Lyapunov.Extensions.SingularKernelProjector
import ErgodicTheory.Lyapunov.Extensions.SingularEventualKernelProjector
import ErgodicTheory.Lyapunov.Extensions.SingularSublevelProjector
import ErgodicTheory.Lyapunov.Extensions.SingularSublevelEventual
import ErgodicTheory.Lyapunov.Extensions.SingularSubspaceDist
import ErgodicTheory.Lyapunov.Extensions.SingularSpectralValues
import ErgodicTheory.Lyapunov.Extensions.SingularSpectrumConstant
import ErgodicTheory.Lyapunov.Extensions.SingularSlowSpace
import ErgodicTheory.Lyapunov.Extensions.SingularIndexExponent
import ErgodicTheory.Lyapunov.Extensions.SingularBandLimit
import ErgodicTheory.Lyapunov.Extensions.SingularGraded
import ErgodicTheory.Lyapunov.Extensions.SingularFiltration
import ErgodicTheory.Lyapunov.Extensions.SingularOseledets
import ErgodicTheory.Lyapunov.Extensions.SingularLambdaBarFiltration
import ErgodicTheory.Lyapunov.Extensions.ConstantCocycle
import ErgodicTheory.TwoSided.Invertible
import ErgodicTheory.TwoSided.SpectralRank
import ErgodicTheory.TwoSided.MeasurableInf
import ErgodicTheory.TwoSided.StrongExport
import ErgodicTheory.Ergodic.Kingman.Limit
import ErgodicTheory.TwoSided.Reflection
import ErgodicTheory.TwoSided.RestrictedCocycle
import ErgodicTheory.TwoSided.RestrictedExponent
import ErgodicTheory.TwoSided.Transversality
import ErgodicTheory.TwoSided.SplittingAssembly
import ErgodicTheory.TwoSided.SplittingAngle
import ErgodicTheory.TwoSided.CocycleZ
import ErgodicTheory.Continuous.Flow
import ErgodicTheory.Continuous.FlowCondEntropyShift
import ErgodicTheory.Continuous.FlowEntropyContinuity
import ErgodicTheory.Continuous.Reduction
import ErgodicTheory.Continuous.BetweenTimes
import ErgodicTheory.Continuous.Equivariance
import ErgodicTheory.Continuous.StrictEquivariance
import ErgodicTheory.Continuous.ErgodicFlow
import ErgodicTheory.Continuous.MultiplicativeErgodicFlow
import ErgodicTheory.Continuous.Suspension
import ErgodicTheory.Continuous.SuspensionMeasure
import ErgodicTheory.Continuous.SuspensionMeasureContinuity
import ErgodicTheory.Continuous.SuspensionSpace
import ErgodicTheory.Continuous.SuspensionFlow
import ErgodicTheory.Continuous.SuspensionFlowMP
import ErgodicTheory.Continuous.ReturnTimeExponent
import ErgodicTheory.Continuous.ReturnTimeTopExponent
import ErgodicTheory.Continuous.SuspensionCocycle
import ErgodicTheory.Continuous.SuspensionLapCount
import ErgodicTheory.Continuous.SuspensionFlowCocycle
import ErgodicTheory.Continuous.SuspensionCoverCocycle
import ErgodicTheory.Continuous.SuspensionCoverFlow
import ErgodicTheory.Continuous.SuspensionDescent
import ErgodicTheory.Continuous.SuspensionNlap
import ErgodicTheory.Continuous.SuspensionFlowExponent
import ErgodicTheory.Continuous.SuspensionBetweenReturns
import ErgodicTheory.Continuous.SuspensionFullTimeExponent
import ErgodicTheory.Continuous.SuspensionBddRoofExponent
import ErgodicTheory.Continuous.SuspensionMeasureTransfer
import ErgodicTheory.Continuous.SuspensionDisintegration
import ErgodicTheory.Continuous.SuspensionGrowthDescent
import ErgodicTheory.Continuous.SuspensionExponentDescent
import ErgodicTheory.Continuous.SuspensionSpaceExponent
import ErgodicTheory.Continuous.SuspensionSpaceExponentValue
import ErgodicTheory.Continuous.SuspensionQuotientImage
import ErgodicTheory.Continuous.SuspensionFlowExponentValue
import ErgodicTheory.Continuous.SuspensionReturnTimeMeasurable
import ErgodicTheory.Continuous.SuspensionExponentSetEquiv
import ErgodicTheory.Continuous.SuspensionExponentSetMeasurable
import ErgodicTheory.Continuous.SuspensionFlowExponentFinal
import ErgodicTheory.Continuous.SuspensionFlowExponentQuotient
import ErgodicTheory.Continuous.SuspensionStandardBorel
import ErgodicTheory.Continuous.SuspensionCoboundary
import ErgodicTheory.Continuous.SuspensionTimeOneCoeff
import ErgodicTheory.Continuous.SuspensionTimeOneParseval
import ErgodicTheory.Continuous.SuspensionTimeOneErgodic
import ErgodicTheory.Continuous.SuspensionRescale
import ErgodicTheory.Continuous.SuspensionEntropyDescent
import ErgodicTheory.Continuous.FlowAbramov
import ErgodicTheory.Continuous.SuspensionLivsic
import ErgodicTheory.Continuous.SuspensionRouteDist
import ErgodicTheory.Continuous.SuspensionMetric
import ErgodicTheory.Continuous.SuspensionMetricVar
import ErgodicTheory.Continuous.QuotientFlowCocycle
import ErgodicTheory.Continuous.SuspensionFactor
import ErgodicTheory.Smooth.DerivativeCocycle
import ErgodicTheory.Smooth.Expanding
import ErgodicTheory.Smooth.RokhlinExpanding
import ErgodicTheory.Smooth.Pesin.SRBData
import ErgodicTheory.Smooth.Pesin.ManeLowerBound
import ErgodicTheory.Smooth.Pesin.PesinFormula
import ErgodicTheory.Examples.Elementary
import ErgodicTheory.Entropy.Partition
import ErgodicTheory.Entropy.Join
import ErgodicTheory.Entropy.JoinEntropyCompare
import ErgodicTheory.Entropy.PreimageInvariance
import ErgodicTheory.Entropy.JoinSubadditive
import ErgodicTheory.Entropy.PullbackPartition
import ErgodicTheory.Entropy.KSEntropy
import ErgodicTheory.Entropy.KSEntropyBounds
import ErgodicTheory.Entropy.KSEntropySystem
import ErgodicTheory.Entropy.KSEntropyProps
import ErgodicTheory.Entropy.KSEntropyJoin
import ErgodicTheory.Entropy.KSEntropyMono
import ErgodicTheory.Entropy.KSEntropyPow
import ErgodicTheory.Entropy.MargulisRuelleSharpened
-- Conditional / relative entropy + Abramov–Rokhlin
import ErgodicTheory.Entropy.CondPartition
import ErgodicTheory.Entropy.CondExpEquivariant
import ErgodicTheory.Entropy.CondPullback
import ErgodicTheory.Entropy.CondMono
import ErgodicTheory.Entropy.CondEntropyContinuous
import ErgodicTheory.Entropy.CondChainRule
import ErgodicTheory.Entropy.CondJointPullback
import ErgodicTheory.Entropy.CondKSEntropy
import ErgodicTheory.Entropy.CondKSEntropySystem
import ErgodicTheory.Entropy.FactorMap
import ErgodicTheory.Entropy.Generator
import ErgodicTheory.Entropy.FactorEntropy
import ErgodicTheory.Entropy.FactorGeneratorSaturate
import ErgodicTheory.Entropy.FinJoin
import ErgodicTheory.Entropy.CondGivenPartitionBridge
import ErgodicTheory.Entropy.AbramovRokhlinPartition
import ErgodicTheory.Entropy.AbramovRokhlin
import ErgodicTheory.Entropy.AbramovRokhlinDefect
import ErgodicTheory.Entropy.CondBlockSubadditive
import ErgodicTheory.Entropy.JoinSigmaAlgebra
import ErgodicTheory.Entropy.CondKSMovingLimit
import ErgodicTheory.Entropy.GeneratorTheorem
import ErgodicTheory.Entropy.GeneratorTheoremTwoSided
import ErgodicTheory.Entropy.LowerBoundGlue
import ErgodicTheory.Entropy.KSEntropyCondBound
import ErgodicTheory.Entropy.ProductRectangleEntropy
import ErgodicTheory.Entropy.ProductFactorEntropy
import ErgodicTheory.Entropy.CondEntropyRefineZero
import ErgodicTheory.Entropy.KSEntropyConjugacy
import ErgodicTheory.Entropy.ProductIdEntropy
import ErgodicTheory.MeasureTheory.CoveringFromVolume
import ErgodicTheory.MeasureTheory.AnalyticUniversallyMeasurable
import ErgodicTheory.MeasureTheory.LusinContinuousOn
import ErgodicTheory.MeasureTheory.AnalyticSetLemmas
import ErgodicTheory.MeasureTheory.NovikovSeparation
import ErgodicTheory.MeasureTheory.CoanalyticReduction
import ErgodicTheory.MeasureTheory.KunuguiNovikov
import ErgodicTheory.MeasureTheory.CompactSectionProjection
import ErgodicTheory.MeasureTheory.ProbabilityMeasurePolish
import ErgodicTheory.MeasureTheory.PushforwardContinuous
import ErgodicTheory.MeasureTheory.SectionExistenceAnalytic
import ErgodicTheory.Entropy.Ruelle.AtomCount
import ErgodicTheory.Entropy.Ruelle.VolumeDistortion
import ErgodicTheory.Entropy.Ruelle.Crude
import ErgodicTheory.Entropy.Ruelle.TransitionCount
import ErgodicTheory.Entropy.Ruelle.GridPartition
import ErgodicTheory.Entropy.Ruelle.LocalCount
import ErgodicTheory.Entropy.Ruelle.SharpCovering
import ErgodicTheory.Entropy.Ruelle.MargulisRuelleSharp
import ErgodicTheory.Entropy.Ruelle.PosAtomCount
import ErgodicTheory.Singular.StarProjectionPolar
import ErgodicTheory.Singular.JointMeasurableLambdaBar
import ErgodicTheory.Singular.LambdaBarEReal
import ErgodicTheory.Singular.MeasurableProjection
import ErgodicTheory.Singular.SingularFiltrationMeasurable
import ErgodicTheory.Singular.SingularFiltrationBorel
import ErgodicTheory.Lyapunov.Extensions.ConstantCocycleSpectralRadius
import ErgodicTheory.Continuous.SuspensionPartialSumExponent
import ErgodicTheory.Examples.RuelleDoubling
import ErgodicTheory.Examples.CatMapOrbit
import ErgodicTheory.Examples.CatMapToral
import ErgodicTheory.Examples.CatMapEigenfunction
import ErgodicTheory.Examples.CatMapDerivativeCocycle
import ErgodicTheory.Examples.CatMapPerPartition
import ErgodicTheory.Examples.CatMapSuspensionFlow
import ErgodicTheory.Examples.CatMapSuspensionFlowQuotient
import ErgodicTheory.Examples.CatMapSuspensionTimeOneErgodic
import ErgodicTheory.Examples.CatMapCover
import ErgodicTheory.Examples.CatMapEigenShadow
import ErgodicTheory.Examples.CatMapClosing
import ErgodicTheory.Examples.CatMapFlowCoboundary
import ErgodicTheory.Examples.CatMapSuspensionLivsic
import ErgodicTheory.Examples.CatMapSuspensionHolderLivsic
import ErgodicTheory.Examples.CatMapVarRoofHolderLivsic
import ErgodicTheory.Examples.CatMapMixing
import ErgodicTheory.Examples.CatMapQuotientFlowCocycle
import ErgodicTheory.Examples.CatMapSuspensionOseledets
import ErgodicTheory.Examples.CatMapAdlerWeiss
import ErgodicTheory.Examples.CatMapAdlerWeissMeasure
import ErgodicTheory.Examples.CatMapAWContraction
import ErgodicTheory.Examples.CatMapAdlerWeissGenerator
import ErgodicTheory.Examples.CatMapCoverMeasure
import ErgodicTheory.Examples.CatMapTelescope
import ErgodicTheory.Examples.CatMapGridPartition
import ErgodicTheory.Examples.CatMapEntropyLower
import ErgodicTheory.Examples.CatMapAdlerWeissCount
import ErgodicTheory.Examples.CatMapEntropy
import ErgodicTheory.Examples.CatMapCorrExpansion
import ErgodicTheory.Examples.CatMapDecay
import ErgodicTheory.Examples.CatMapExponentRate
import ErgodicTheory.Examples.CatMapFourierDecay
import ErgodicTheory.Examples.CatMapGreenKubo
import ErgodicTheory.Examples.CatMapNormForm
import ErgodicTheory.Examples.CatMapStatistics
import ErgodicTheory.Examples.CatMapSuspensionDecay
import ErgodicTheory.Examples.CatMapAdlerWeissFactor
import ErgodicTheory.Examples.CatMapCoarsePartition
import ErgodicTheory.Examples.CatMapCoarsePositivity
import ErgodicTheory.Examples.CatMapSymbolicTower
import ErgodicTheory.Examples.CatMapTowerPositivity
import ErgodicTheory.Examples.Rokhlin.AbstractEqui
import ErgodicTheory.Examples.Rokhlin.DoublingCrux
import ErgodicTheory.Examples.Rokhlin.DoublingEquality
import ErgodicTheory.Examples.Rokhlin.DoublingPesin
import ErgodicTheory.Examples.ChebyshevPesin
import ErgodicTheory.Examples.SingularDiagonal
import ErgodicTheory.Krieger.ZIterate
import ErgodicTheory.Krieger.SmallSet
import ErgodicTheory.Krieger.FirstReturn
import ErgodicTheory.Krieger.InfoFunction
import ErgodicTheory.Krieger.NameCount
import ErgodicTheory.Krieger.Skyscraper
import ErgodicTheory.Krieger.TowerBase
import ErgodicTheory.Krieger.RokhlinTower
import ErgodicTheory.Krieger.Coding
import ErgodicTheory.Krieger.Krieger
import ErgodicTheory.Krieger.Fano
import ErgodicTheory.Krieger.CodingStep
import ErgodicTheory.Krieger.TypicalTower
import ErgodicTheory.Krieger.TypicalNames
import ErgodicTheory.Krieger.MarkerLayout
import ErgodicTheory.Krieger.MarkerDecode
import ErgodicTheory.Krieger.CodingConstruction
import ErgodicTheory.Krieger.CodingMeasurable
import ErgodicTheory.Krieger.CodingEstimates
import ErgodicTheory.Krieger.CodingStepProof
import ErgodicTheory.Krieger.CountableEntropy
import ErgodicTheory.Krieger.SMB
import ErgodicTheory.Krieger.SMBSharp
import ErgodicTheory.Krieger.CodeMap
import ErgodicTheory.Krieger.NameCountSharp
import ErgodicTheory.Krieger.SMBPointwise
import ErgodicTheory.Krieger.SMBLeaves
import ErgodicTheory.Krieger.UpperSMB
import ErgodicTheory.Krieger.GeneratingOfSeparating
import ErgodicTheory.Krieger.GeneratorEntropy
import ErgodicTheory.Multifractal
import ErgodicTheory.Livsic
import ErgodicTheory.OperatorEntropy
import ErgodicTheory.OperatorEntropy.RelativeEntropy
import ErgodicTheory.OperatorEntropy.PetzRecovery
import ErgodicTheory.OperatorEntropy.Lieb.OperatorConvex
import ErgodicTheory.OperatorEntropy.RelEntropyAdditivity
import ErgodicTheory.OperatorEntropy.StinespringReduction
import ErgodicTheory.OperatorEntropy.Lieb.UnitaryCompletion
import ErgodicTheory.OperatorEntropy.Lieb.Dilation
import ErgodicTheory.OperatorEntropy.Lieb.Perspective
import ErgodicTheory.OperatorEntropy.Lieb.JointConvexity
import ErgodicTheory.OperatorEntropy.Lieb.DataProcessing
import ErgodicTheory.OperatorEntropy.Lieb.DataProcessingGeneral
import ErgodicTheory.OperatorEntropy.Lieb.DataProcessingCPTP
import ErgodicTheory.OperatorEntropy.Lieb.PetzEqualityMixedAncilla
import ErgodicTheory.OperatorEntropy.Lieb.PetzEqualitySufficiency
import ErgodicTheory.OperatorEntropy.Lieb.PetzEqualityGeneral
import ErgodicTheory.Entropy.RateEngine
import ErgodicTheory.OperatorEntropy.AlickiFannes.ReservoirSaturation
import ErgodicTheory.OperatorEntropy.AlickiFannes.FiniteDimZero
import ErgodicTheory.OperatorEntropy.GrowingTower.Tower
import ErgodicTheory.OperatorEntropy.GrowingTower.SealLift
import ErgodicTheory.OperatorEntropy.GrowingTower.World
import ErgodicTheory.OperatorEntropy.GrowingTower.ChainAlgebra
import ErgodicTheory.OperatorEntropy.GrowingTower.ChainState
import ErgodicTheory.OperatorEntropy.GrowingTower.ModularClock
import ErgodicTheory.OperatorEntropy.GrowingTower.QuantumBernoulli

/-!
# ErgodicTheory

Root module of the `ErgodicTheory` library: a Lean 4 + Mathlib formalization of the
**Oseledets multiplicative ergodic theorem (MET)** and a broad layer of results built on the same
cocycle/matrix infrastructure. It covers the discrete forward filtration MET
(`ErgodicTheory.oseledets_filtration`) with its additive/geometric extensions (Lyapunov spectrum,
exponent sums, exterior-power growth, trace–det identity, inverse/time-reversal, restriction,
non-ergodic and singular forms), the **two-sided splitting** (`ErgodicTheory.oseledets_splitting`),
the **continuous-flow MET** (`ErgodicTheory.oseledets_flow`), and a finite-dimensional
**quantum-information layer** (`ErgodicTheory.OperatorEntropy.*`: von Neumann and Umegaki relative
entropy, Klein/Lieb joint convexity, the CPTP data-processing inequality, CNT dynamical entropy,
and Petz's recovery/equality theorem). It also includes the entropy layer (Kolmogorov–Sinai,
Abramov–Rokhlin, Margulis–Ruelle), Krieger's generator theorem, and multifractal/smooth-dynamics
modules.

This module imports the whole development.

## Layout (principal entry points)

* `ErgodicTheory.Cocycle.Basic` — the iterated linear cocycle and its basic API.
* `ErgodicTheory.Cocycle.Norm` — measurability of the L2 operator norm and matrix inverse.
* `ErgodicTheory.Cocycle.FurstenbergKesten` — the extremal Lyapunov exponents.
* `ErgodicTheory.Ergodic.MaximalErgodic` — the maximal ergodic inequality.
* `ErgodicTheory.Ergodic.Birkhoff` — the pointwise Birkhoff ergodic theorem.
* `ErgodicTheory.Ergodic.Kingman.Core` — Kingman's subadditive ergodic theorem.
* `ErgodicTheory.Lyapunov.MeasurableSubspace` — measurably-varying subspaces.
* `ErgodicTheory.Lyapunov.*` — the Lyapunov-exponent / filtration layers and the
  final assembly chain (`OseledetsLimit`, `TopGapEnvelope`, `FiltrationFromTopGapEnvelope`, …).
* `ErgodicTheory.MultiplicativeErgodic` — the target theorem `oseledets_filtration`.
* `ErgodicTheory.Lyapunov.Extensions.*` — companion results and additive extensions (multiplicities,
  spectrum uniqueness, top-exponent norm growth, exponent sums, exterior/singular forms).
* `ErgodicTheory.TwoSided.*` — the two-sided splitting `oseledets_splitting`.
* `ErgodicTheory.Continuous.*` — the continuous-flow MET `oseledets_flow` and its special-flow
  (suspension) layer.
* `ErgodicTheory.OperatorEntropy.*` — the finite-dimensional quantum-information layer.
* `ErgodicTheory.Livsic.*` — the Livšic cohomological rigidity theorem (`livsic_fullShift`) for the
  one-sided full shift, with its continuous- and bounded-measurable rigidity tiers.

The target theorem `ErgodicTheory.oseledets_filtration`, the two-sided `oseledets_splitting`,
the flow
`oseledets_flow`, and each quantum-information headline are proved using only the standard axioms
`propext`, `Classical.choice`, `Quot.sound`. This is **enforced**: `test/AxiomAudit.lean` is a
default `lake` build target (`defaultTargets` in `lakefile.toml`), so every `lake build` re-checks
these axiom sets via `#guard_msgs in #print axioms` and fails the build on any drift.
-/
