/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Cocycle.Basic
import ErgodicTheory.Cocycle.FurstenbergKesten
import ErgodicTheory.Cocycle.FurstenbergKestenLimit
import ErgodicTheory.Cocycle.Norm
import ErgodicTheory.Continuous.BetweenTimes
import ErgodicTheory.Continuous.Entropy.Abramov
import ErgodicTheory.Continuous.Entropy.CondEntropyShift
import ErgodicTheory.Continuous.Entropy.Continuity
import ErgodicTheory.Continuous.Equivariance
import ErgodicTheory.Continuous.ErgodicFlow
import ErgodicTheory.Continuous.Flow
import ErgodicTheory.Continuous.MultiplicativeErgodicFlow
import ErgodicTheory.Continuous.Reduction
import ErgodicTheory.Continuous.StrictEquivariance
import ErgodicTheory.Continuous.Suspension.Basic
import ErgodicTheory.Continuous.Suspension.Cocycle.BetweenReturns
import ErgodicTheory.Continuous.Suspension.Cocycle.Cover
import ErgodicTheory.Continuous.Suspension.Cocycle.CoverFlow
import ErgodicTheory.Continuous.Suspension.Cocycle.Descent
import ErgodicTheory.Continuous.Suspension.Cocycle.LapCount
import ErgodicTheory.Continuous.Suspension.Cocycle.LapNorm
import ErgodicTheory.Continuous.Suspension.Cocycle.Quotient
import ErgodicTheory.Continuous.Suspension.Cocycle.Return
import ErgodicTheory.Continuous.Suspension.Cocycle.Section
import ErgodicTheory.Continuous.Suspension.Disintegration
import ErgodicTheory.Continuous.Suspension.Exponent.AlongReturns
import ErgodicTheory.Continuous.Suspension.Exponent.BoundedRoof
import ErgodicTheory.Continuous.Suspension.Exponent.ExponentSet
import ErgodicTheory.Continuous.Suspension.Exponent.FullSpectrum
import ErgodicTheory.Continuous.Suspension.Exponent.FullTime
import ErgodicTheory.Continuous.Suspension.Exponent.GrowthDescent
import ErgodicTheory.Continuous.Suspension.Exponent.OnQuotient
import ErgodicTheory.Continuous.Suspension.Exponent.QuotientDescent
import ErgodicTheory.Continuous.Suspension.Exponent.QuotientFunction
import ErgodicTheory.Continuous.Suspension.Exponent.QuotientImage
import ErgodicTheory.Continuous.Suspension.Exponent.QuotientValue
import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTime
import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeMeasurable
import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeTop
import ErgodicTheory.Continuous.Suspension.Exponent.Unconditional
import ErgodicTheory.Continuous.Suspension.Factor
import ErgodicTheory.Continuous.Suspension.Flow
import ErgodicTheory.Continuous.Suspension.FlowMeasurePreserving
import ErgodicTheory.Continuous.Suspension.Livsic.ConstRoof
import ErgodicTheory.Continuous.Suspension.Livsic.PeriodicObstruction
import ErgodicTheory.Continuous.Suspension.Measure
import ErgodicTheory.Continuous.Suspension.MeasureContinuity
import ErgodicTheory.Continuous.Suspension.Metric.BowenWalters
import ErgodicTheory.Continuous.Suspension.Metric.BowenWaltersVarRoof
import ErgodicTheory.Continuous.Suspension.Metric.RouteDist
import ErgodicTheory.Continuous.Suspension.Rescale
import ErgodicTheory.Continuous.Suspension.SectionMeasure
import ErgodicTheory.Continuous.Suspension.Space
import ErgodicTheory.Continuous.Suspension.StandardBorel
import ErgodicTheory.Continuous.Suspension.TimeOne.Entropy
import ErgodicTheory.Continuous.Suspension.TimeOne.Ergodic
import ErgodicTheory.Continuous.Suspension.TimeOne.FourierCoeff
import ErgodicTheory.Continuous.Suspension.TimeOne.Parseval
import ErgodicTheory.Entropy.AbramovRokhlin
import ErgodicTheory.Entropy.AbramovRokhlinDefect
import ErgodicTheory.Entropy.AbramovRokhlinPartition
import ErgodicTheory.Entropy.BoundedRate
import ErgodicTheory.Entropy.Conditional.Basic
import ErgodicTheory.Entropy.Conditional.BlockSubadditive
import ErgodicTheory.Entropy.Conditional.ChainRule
import ErgodicTheory.Entropy.Conditional.CondExpEquivariant
import ErgodicTheory.Entropy.Conditional.Continuity
import ErgodicTheory.Entropy.Conditional.GivenPartition
import ErgodicTheory.Entropy.Conditional.JointPullback
import ErgodicTheory.Entropy.Conditional.Mono
import ErgodicTheory.Entropy.Conditional.Pullback
import ErgodicTheory.Entropy.Conditional.RefiningLimit
import ErgodicTheory.Entropy.FactorEntropy
import ErgodicTheory.Entropy.FactorGeneratorSaturate
import ErgodicTheory.Entropy.FactorMap
import ErgodicTheory.Entropy.Generator
import ErgodicTheory.Entropy.GeneratorTheorem
import ErgodicTheory.Entropy.GeneratorTheoremTwoSided
import ErgodicTheory.Entropy.KolmogorovSinai.AtomDecayLowerBound
import ErgodicTheory.Entropy.KolmogorovSinai.Basic
import ErgodicTheory.Entropy.KolmogorovSinai.Bounds
import ErgodicTheory.Entropy.KolmogorovSinai.CondBound
import ErgodicTheory.Entropy.KolmogorovSinai.Conjugacy
import ErgodicTheory.Entropy.KolmogorovSinai.Infimum
import ErgodicTheory.Entropy.KolmogorovSinai.Join
import ErgodicTheory.Entropy.KolmogorovSinai.Mono
import ErgodicTheory.Entropy.KolmogorovSinai.Pow
import ErgodicTheory.Entropy.KolmogorovSinai.System
import ErgodicTheory.Entropy.Partition.Basic
import ErgodicTheory.Entropy.Partition.FinJoin
import ErgodicTheory.Entropy.Partition.Join
import ErgodicTheory.Entropy.Partition.JoinCompare
import ErgodicTheory.Entropy.Partition.JoinSigmaAlgebra
import ErgodicTheory.Entropy.Partition.JoinSubadditive
import ErgodicTheory.Entropy.Partition.PreimageInvariance
import ErgodicTheory.Entropy.Partition.Pullback
import ErgodicTheory.Entropy.Product.FactorBound
import ErgodicTheory.Entropy.Product.Identity
import ErgodicTheory.Entropy.Product.Rectangle
import ErgodicTheory.Entropy.Relative.Basic
import ErgodicTheory.Entropy.Relative.MovingLimit
import ErgodicTheory.Entropy.Relative.System
import ErgodicTheory.Entropy.Ruelle.AtomCount
import ErgodicTheory.Entropy.Ruelle.Crude
import ErgodicTheory.Entropy.Ruelle.GridPartition
import ErgodicTheory.Entropy.Ruelle.LocalCount
import ErgodicTheory.Entropy.Ruelle.MargulisRuelleSharp
import ErgodicTheory.Entropy.Ruelle.PosAtomCount
import ErgodicTheory.Entropy.Ruelle.PositivePartProduct
import ErgodicTheory.Entropy.Ruelle.SharpCovering
import ErgodicTheory.Entropy.Ruelle.TransitionCount
import ErgodicTheory.Entropy.Ruelle.VolumeDistortion
import ErgodicTheory.Ergodic.Birkhoff
import ErgodicTheory.Ergodic.EigenvalueMixing
import ErgodicTheory.Ergodic.Kingman.Convergence
import ErgodicTheory.Ergodic.Kingman.Limit
import ErgodicTheory.Ergodic.MaximalErgodic
import ErgodicTheory.Examples.CatMap.AdlerWeiss.CoarsePartition
import ErgodicTheory.Examples.CatMap.AdlerWeiss.CoarsePositivity
import ErgodicTheory.Examples.CatMap.AdlerWeiss.Contraction
import ErgodicTheory.Examples.CatMap.AdlerWeiss.Factor
import ErgodicTheory.Examples.CatMap.AdlerWeiss.Generator
import ErgodicTheory.Examples.CatMap.AdlerWeiss.Geometry
import ErgodicTheory.Examples.CatMap.AdlerWeiss.MeasurePartition
import ErgodicTheory.Examples.CatMap.AdlerWeiss.PathCount
import ErgodicTheory.Examples.CatMap.Closing
import ErgodicTheory.Examples.CatMap.CorrelationDecay
import ErgodicTheory.Examples.CatMap.CorrelationExpansion
import ErgodicTheory.Examples.CatMap.Cover
import ErgodicTheory.Examples.CatMap.CoverMeasure
import ErgodicTheory.Examples.CatMap.DerivativeCocycle
import ErgodicTheory.Examples.CatMap.EigenShadow
import ErgodicTheory.Examples.CatMap.Eigenfunction
import ErgodicTheory.Examples.CatMap.Entropy
import ErgodicTheory.Examples.CatMap.Entropy.GridPartition
import ErgodicTheory.Examples.CatMap.Entropy.LowerBound
import ErgodicTheory.Examples.CatMap.ExponentRate
import ErgodicTheory.Examples.CatMap.FourierDecay
import ErgodicTheory.Examples.CatMap.GreenKubo
import ErgodicTheory.Examples.CatMap.Mixing
import ErgodicTheory.Examples.CatMap.NormForm
import ErgodicTheory.Examples.CatMap.Orbit
import ErgodicTheory.Examples.CatMap.RuelleBound
import ErgodicTheory.Examples.CatMap.Statistics
import ErgodicTheory.Examples.CatMap.Suspension.Coboundary
import ErgodicTheory.Examples.CatMap.Suspension.CorrelationDecay
import ErgodicTheory.Examples.CatMap.Suspension.Flow
import ErgodicTheory.Examples.CatMap.Suspension.FlowExponentFunction
import ErgodicTheory.Examples.CatMap.Suspension.HolderLivsic
import ErgodicTheory.Examples.CatMap.Suspension.Livsic
import ErgodicTheory.Examples.CatMap.Suspension.Oseledets
import ErgodicTheory.Examples.CatMap.Suspension.QuotientCocycle
import ErgodicTheory.Examples.CatMap.Suspension.TimeOneErgodic
import ErgodicTheory.Examples.CatMap.Suspension.VarRoofHolderLivsic
import ErgodicTheory.Examples.CatMap.SymbolicTower
import ErgodicTheory.Examples.CatMap.Telescope
import ErgodicTheory.Examples.CatMap.Toral
import ErgodicTheory.Examples.CatMap.TowerPositivity
import ErgodicTheory.Examples.ChebyshevPesin
import ErgodicTheory.Examples.Elementary
import ErgodicTheory.Examples.Rokhlin.DoublingEquality
import ErgodicTheory.Examples.Rokhlin.DoublingJoinCells
import ErgodicTheory.Examples.Rokhlin.DoublingPesin
import ErgodicTheory.Examples.Rokhlin.UniformJoin
import ErgodicTheory.Examples.RuelleDoubling
import ErgodicTheory.Examples.SingularDiagonal
import ErgodicTheory.Krieger.CodeMap
import ErgodicTheory.Krieger.Coding.EntropyBookkeeping
import ErgodicTheory.Krieger.Coding.Estimates
import ErgodicTheory.Krieger.Coding.MarkerDecode
import ErgodicTheory.Krieger.Coding.MarkerLayout
import ErgodicTheory.Krieger.Coding.Measurable
import ErgodicTheory.Krieger.Coding.StageCode
import ErgodicTheory.Krieger.CountableEntropy
import ErgodicTheory.Krieger.Fano
import ErgodicTheory.Krieger.FiniteGenerator
import ErgodicTheory.Krieger.GeneratingMod0
import ErgodicTheory.Krieger.GeneratingOfSeparating
import ErgodicTheory.Krieger.GeneratorEntropy
import ErgodicTheory.Krieger.SMB.AlgoetCover
import ErgodicTheory.Krieger.SMB.Basic
import ErgodicTheory.Krieger.SMB.BreimanTelescoping
import ErgodicTheory.Krieger.SMB.ChungMaker
import ErgodicTheory.Krieger.SMB.InfoFunction
import ErgodicTheory.Krieger.SMB.NameCovering
import ErgodicTheory.Krieger.SMB.Pointwise
import ErgodicTheory.Krieger.SMB.Sharp
import ErgodicTheory.Krieger.SMB.TypicalNames
import ErgodicTheory.Krieger.SmallSet
import ErgodicTheory.Krieger.StageLemma
import ErgodicTheory.Krieger.Tower.CompleteBlockBase
import ErgodicTheory.Krieger.Tower.FirstReturn
import ErgodicTheory.Krieger.Tower.Rokhlin
import ErgodicTheory.Krieger.Tower.Skyscraper
import ErgodicTheory.Krieger.Tower.TypicalBase
import ErgodicTheory.Krieger.ZIterate
import ErgodicTheory.Livsic
import ErgodicTheory.Lyapunov.ChainRecursion
import ErgodicTheory.Lyapunov.DimZero
import ErgodicTheory.Lyapunov.Extensions.ConstantCocycle
import ErgodicTheory.Lyapunov.Extensions.ConstantCocycleSpectralRadius
import ErgodicTheory.Lyapunov.Extensions.Corollaries
import ErgodicTheory.Lyapunov.Extensions.DetIdentity
import ErgodicTheory.Lyapunov.Extensions.ExponentSums
import ErgodicTheory.Lyapunov.Extensions.ExteriorCocycle
import ErgodicTheory.Lyapunov.Extensions.Inverse
import ErgodicTheory.Lyapunov.Extensions.NonErgodic
import ErgodicTheory.Lyapunov.Extensions.Regularity
import ErgodicTheory.Lyapunov.Extensions.Restriction
import ErgodicTheory.Lyapunov.Extensions.Spectrum
import ErgodicTheory.Lyapunov.ExteriorNorm.Weyl
import ErgodicTheory.Lyapunov.FastIndexSpectralEnvelope
import ErgodicTheory.Lyapunov.Filtration
import ErgodicTheory.Lyapunov.Filtration.FromInterfaces
import ErgodicTheory.Lyapunov.Filtration.FromSpectralIdent
import ErgodicTheory.Lyapunov.Filtration.FromSpectralUpper
import ErgodicTheory.Lyapunov.Filtration.FromTopGapEnvelope
import ErgodicTheory.Lyapunov.Filtration.InterfaceReduction
import ErgodicTheory.Lyapunov.Forward
import ErgodicTheory.Lyapunov.Forward.Angle
import ErgodicTheory.Lyapunov.Forward.GradedOverlap
import ErgodicTheory.Lyapunov.Forward.GradedOverlapTopGap
import ErgodicTheory.Lyapunov.Forward.MeasurableProjector
import ErgodicTheory.Lyapunov.Forward.SpectralFiltration
import ErgodicTheory.Lyapunov.GrowthFunction
import ErgodicTheory.Lyapunov.LimitEigenbasis
import ErgodicTheory.Lyapunov.LimitSlowSpaceSpectralBound
import ErgodicTheory.Lyapunov.Measurable
import ErgodicTheory.Lyapunov.MeasurableSubspace
import ErgodicTheory.Lyapunov.OseledetsLimit.Limit
import ErgodicTheory.Lyapunov.Ruelle.ReverseEntryBound
import ErgodicTheory.Lyapunov.Ruelle.SpectralUpperBound
import ErgodicTheory.Lyapunov.Singular.BandLimit
import ErgodicTheory.Lyapunov.Singular.Basic
import ErgodicTheory.Lyapunov.Singular.Borel.Filtration
import ErgodicTheory.Lyapunov.Singular.Borel.FiltrationAEMeasurable
import ErgodicTheory.Lyapunov.Singular.Borel.JointMeasurableLambdaBar
import ErgodicTheory.Lyapunov.Singular.Borel.LambdaBarEReal
import ErgodicTheory.Lyapunov.Singular.Borel.MeasurableProjection
import ErgodicTheory.Lyapunov.Singular.Borel.StarProjectionPolar
import ErgodicTheory.Lyapunov.Singular.Det
import ErgodicTheory.Lyapunov.Singular.DimMeasurable
import ErgodicTheory.Lyapunov.Singular.Exponent
import ErgodicTheory.Lyapunov.Singular.ExponentBounds
import ErgodicTheory.Lyapunov.Singular.ExponentTop
import ErgodicTheory.Lyapunov.Singular.Filtration
import ErgodicTheory.Lyapunov.Singular.GradedOverlap
import ErgodicTheory.Lyapunov.Singular.IndexExponent
import ErgodicTheory.Lyapunov.Singular.Kernel.Equivariant
import ErgodicTheory.Lyapunov.Singular.Kernel.Eventual
import ErgodicTheory.Lyapunov.Singular.Kernel.EventualProjector
import ErgodicTheory.Lyapunov.Singular.Kernel.MeasurableGraph
import ErgodicTheory.Lyapunov.Singular.Kernel.Projector
import ErgodicTheory.Lyapunov.Singular.Kernel.Stratum
import ErgodicTheory.Lyapunov.Singular.Kernel.Submodule
import ErgodicTheory.Lyapunov.Singular.LambdaBarFiltration
import ErgodicTheory.Lyapunov.Singular.Oseledets
import ErgodicTheory.Lyapunov.Singular.Rank.Basic
import ErgodicTheory.Lyapunov.Singular.Rank.Measurable
import ErgodicTheory.Lyapunov.Singular.Rank.Minor
import ErgodicTheory.Lyapunov.Singular.SlowSpace
import ErgodicTheory.Lyapunov.Singular.SpectralValues
import ErgodicTheory.Lyapunov.Singular.SpectrumConstant
import ErgodicTheory.Lyapunov.Singular.SublevelEventual
import ErgodicTheory.Lyapunov.Singular.SublevelProjector
import ErgodicTheory.Lyapunov.Singular.SubspaceDist
import ErgodicTheory.Lyapunov.SlowFiltrationMeasurable
import ErgodicTheory.Lyapunov.SpectralIdentification
import ErgodicTheory.Lyapunov.SpectralMeasurable
import ErgodicTheory.Lyapunov.SpectrumConstancy
import ErgodicTheory.Lyapunov.SpectrumStratumBounds
import ErgodicTheory.Lyapunov.StratumLogGrowthBounds
import ErgodicTheory.Lyapunov.TopGapEnvelope
import ErgodicTheory.Lyapunov.Ultrametric
import ErgodicTheory.MeasureTheory.AnalyticSetLemmas
import ErgodicTheory.MeasureTheory.AnalyticUniversallyMeasurable
import ErgodicTheory.MeasureTheory.CoanalyticReduction
import ErgodicTheory.MeasureTheory.CompactSectionProjection
import ErgodicTheory.MeasureTheory.CoveringFromVolume
import ErgodicTheory.MeasureTheory.KunuguiNovikov
import ErgodicTheory.MeasureTheory.LusinContinuousOn
import ErgodicTheory.MeasureTheory.NovikovSeparation
import ErgodicTheory.MeasureTheory.ProbabilityMeasurePolish
import ErgodicTheory.MeasureTheory.PushforwardContinuous
import ErgodicTheory.MeasureTheory.SectionExistenceAnalytic
import ErgodicTheory.Multifractal
import ErgodicTheory.MultiplicativeErgodic
import ErgodicTheory.OperatorEntropy
import ErgodicTheory.OperatorEntropy.AlickiFannes.FiniteDimZero
import ErgodicTheory.OperatorEntropy.AlickiFannes.ReservoirSaturation
import ErgodicTheory.OperatorEntropy.DataProcessing.Channels
import ErgodicTheory.OperatorEntropy.DataProcessing.GeneralInput
import ErgodicTheory.OperatorEntropy.DataProcessing.StinespringReduction
import ErgodicTheory.OperatorEntropy.DataProcessing.Twirl
import ErgodicTheory.OperatorEntropy.GrowingTower.ChainAlgebra
import ErgodicTheory.OperatorEntropy.GrowingTower.ChainState
import ErgodicTheory.OperatorEntropy.GrowingTower.DephasingLift
import ErgodicTheory.OperatorEntropy.GrowingTower.FaithfulBlocks
import ErgodicTheory.OperatorEntropy.GrowingTower.ModularClock
import ErgodicTheory.OperatorEntropy.GrowingTower.QuantumBernoulli
import ErgodicTheory.OperatorEntropy.GrowingTower.Tower
import ErgodicTheory.OperatorEntropy.Lieb.Dilation
import ErgodicTheory.OperatorEntropy.Lieb.JointConvexity
import ErgodicTheory.OperatorEntropy.Lieb.OperatorConvex
import ErgodicTheory.OperatorEntropy.Lieb.Perspective
import ErgodicTheory.OperatorEntropy.Lieb.UnitaryCompletion
import ErgodicTheory.OperatorEntropy.Petz.KrausSufficiency
import ErgodicTheory.OperatorEntropy.Petz.MixedAncillaSufficiency
import ErgodicTheory.OperatorEntropy.Petz.PartialTraceSufficiency
import ErgodicTheory.OperatorEntropy.Petz.RecoveryMap
import ErgodicTheory.OperatorEntropy.RelEntropyAdditivity
import ErgodicTheory.OperatorEntropy.RelativeEntropy
import ErgodicTheory.Smooth.DerivativeCocycle
import ErgodicTheory.Smooth.Expanding
import ErgodicTheory.Smooth.Pesin.ManeLowerBound
import ErgodicTheory.Smooth.Pesin.PesinFormula
import ErgodicTheory.Smooth.Pesin.SRBData
import ErgodicTheory.Smooth.RokhlinExpanding
import ErgodicTheory.TwoSided.CocycleZ
import ErgodicTheory.TwoSided.ForwardFiltration
import ErgodicTheory.TwoSided.Invertible
import ErgodicTheory.TwoSided.MeasurableInf
import ErgodicTheory.TwoSided.Reflection
import ErgodicTheory.TwoSided.RestrictedCocycle
import ErgodicTheory.TwoSided.RestrictedExponent
import ErgodicTheory.TwoSided.SpectralRank
import ErgodicTheory.TwoSided.Splitting
import ErgodicTheory.TwoSided.SplittingAngle
import ErgodicTheory.TwoSided.Transversality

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
* `ErgodicTheory.Ergodic.Kingman.Convergence` — Kingman's subadditive ergodic theorem.
* `ErgodicTheory.Lyapunov.MeasurableSubspace` — measurably-varying subspaces.
* `ErgodicTheory.Lyapunov.*` — the Lyapunov-exponent / filtration layers and the
  final assembly chain (`OseledetsLimit`, `TopGapEnvelope`, `Filtration.FromTopGapEnvelope`, …).
* `ErgodicTheory.MultiplicativeErgodic` — the target theorem `oseledets_filtration`.
* `ErgodicTheory.Lyapunov.Extensions.*` — companion results and additive extensions (multiplicities,
  spectrum uniqueness, top-exponent norm growth, exponent sums, exterior forms).
* `ErgodicTheory.Lyapunov.Singular.*` — the Oseledets theorem for singular (non-invertible)
  cocycles, with the kernel, rank and Borel-measurability layers.
* `ErgodicTheory.TwoSided.*` — the two-sided splitting `oseledets_splitting`.
* `ErgodicTheory.Continuous.*` — the continuous-flow MET `oseledets_flow`, flow entropy, and the
  special-flow (suspension) layer `ErgodicTheory.Continuous.Suspension.*`.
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
