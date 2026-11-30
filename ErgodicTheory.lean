/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Cocycle.Basic
public import ErgodicTheory.Cocycle.FurstenbergKesten
public import ErgodicTheory.Cocycle.FurstenbergKestenLimit
public import ErgodicTheory.Cocycle.Norm
public import ErgodicTheory.Continuous.AddAction
public import ErgodicTheory.Continuous.BetweenTimes
public import ErgodicTheory.Continuous.Entropy.Abramov
public import ErgodicTheory.Continuous.Entropy.CondEntropyShift
public import ErgodicTheory.Continuous.Entropy.Continuity
public import ErgodicTheory.Continuous.Equivariance
public import ErgodicTheory.Continuous.ErgodicFlow
public import ErgodicTheory.Continuous.Flow
public import ErgodicTheory.Continuous.MultiplicativeErgodicFlow
public import ErgodicTheory.Continuous.Reduction
public import ErgodicTheory.Continuous.StrictEquivariance
public import ErgodicTheory.Continuous.Suspension.Basic
public import ErgodicTheory.Continuous.Suspension.Cocycle.BetweenReturns
public import ErgodicTheory.Continuous.Suspension.Cocycle.Cover
public import ErgodicTheory.Continuous.Suspension.Cocycle.CoverFlow
public import ErgodicTheory.Continuous.Suspension.Cocycle.Descent
public import ErgodicTheory.Continuous.Suspension.Cocycle.LapCount
public import ErgodicTheory.Continuous.Suspension.Cocycle.LapNorm
public import ErgodicTheory.Continuous.Suspension.Cocycle.Quotient
public import ErgodicTheory.Continuous.Suspension.Cocycle.Return
public import ErgodicTheory.Continuous.Suspension.Cocycle.Section
public import ErgodicTheory.Continuous.Suspension.Disintegration
public import ErgodicTheory.Continuous.Suspension.Exponent.AlongReturns
public import ErgodicTheory.Continuous.Suspension.Exponent.BoundedRoof
public import ErgodicTheory.Continuous.Suspension.Exponent.ExponentSet
public import ErgodicTheory.Continuous.Suspension.Exponent.FullSpectrum
public import ErgodicTheory.Continuous.Suspension.Exponent.FullTime
public import ErgodicTheory.Continuous.Suspension.Exponent.GrowthDescent
public import ErgodicTheory.Continuous.Suspension.Exponent.OnQuotient
public import ErgodicTheory.Continuous.Suspension.Exponent.QuotientDescent
public import ErgodicTheory.Continuous.Suspension.Exponent.QuotientFunction
public import ErgodicTheory.Continuous.Suspension.Exponent.QuotientImage
public import ErgodicTheory.Continuous.Suspension.Exponent.QuotientValue
public import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTime
public import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeMeasurable
public import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeTop
public import ErgodicTheory.Continuous.Suspension.Exponent.SpaceLevel
public import ErgodicTheory.Continuous.Suspension.Factor
public import ErgodicTheory.Continuous.Suspension.Flow
public import ErgodicTheory.Continuous.Suspension.FlowMeasurePreserving
public import ErgodicTheory.Continuous.Suspension.Livsic.ConstRoof
public import ErgodicTheory.Continuous.Suspension.Livsic.PeriodicObstruction
public import ErgodicTheory.Continuous.Suspension.Measure
public import ErgodicTheory.Continuous.Suspension.MeasureContinuity
public import ErgodicTheory.Continuous.Suspension.Metric.BowenWalters
public import ErgodicTheory.Continuous.Suspension.Metric.BowenWaltersVarRoof
public import ErgodicTheory.Continuous.Suspension.Metric.RouteDist
public import ErgodicTheory.Continuous.Suspension.Rescale
public import ErgodicTheory.Continuous.Suspension.SectionMeasure
public import ErgodicTheory.Continuous.Suspension.Space
public import ErgodicTheory.Continuous.Suspension.StandardBorel
public import ErgodicTheory.Continuous.Suspension.TimeOne.Entropy
public import ErgodicTheory.Continuous.Suspension.TimeOne.Ergodic
public import ErgodicTheory.Continuous.Suspension.TimeOne.FourierCoeff
public import ErgodicTheory.Continuous.Suspension.TimeOne.Parseval
public import ErgodicTheory.Entropy.AbramovRokhlin
public import ErgodicTheory.Entropy.AbramovRokhlinDefect
public import ErgodicTheory.Entropy.AbramovRokhlinPartition
public import ErgodicTheory.Entropy.Conditional.Basic
public import ErgodicTheory.Entropy.Conditional.BlockSubadditive
public import ErgodicTheory.Entropy.Conditional.ChainRule
public import ErgodicTheory.Entropy.Conditional.CondExpEquivariant
public import ErgodicTheory.Entropy.Conditional.Continuity
public import ErgodicTheory.Entropy.Conditional.GivenPartition
public import ErgodicTheory.Entropy.Conditional.JointPullback
public import ErgodicTheory.Entropy.Conditional.Mono
public import ErgodicTheory.Entropy.Conditional.Pullback
public import ErgodicTheory.Entropy.Conditional.RefiningLimit
public import ErgodicTheory.Entropy.FactorEntropy
public import ErgodicTheory.Entropy.FactorGeneratorSaturate
public import ErgodicTheory.Entropy.FactorMap
public import ErgodicTheory.Entropy.Generator
public import ErgodicTheory.Entropy.GeneratorTheorem
public import ErgodicTheory.Entropy.GeneratorTheoremTwoSided
public import ErgodicTheory.Entropy.KolmogorovSinai.AtomDecayLowerBound
public import ErgodicTheory.Entropy.KolmogorovSinai.Basic
public import ErgodicTheory.Entropy.KolmogorovSinai.Bounds
public import ErgodicTheory.Entropy.KolmogorovSinai.CondBound
public import ErgodicTheory.Entropy.KolmogorovSinai.Conjugacy
public import ErgodicTheory.Entropy.KolmogorovSinai.Infimum
public import ErgodicTheory.Entropy.KolmogorovSinai.Join
public import ErgodicTheory.Entropy.KolmogorovSinai.Mono
public import ErgodicTheory.Entropy.KolmogorovSinai.Pow
public import ErgodicTheory.Entropy.KolmogorovSinai.System
public import ErgodicTheory.Entropy.Partition.Basic
public import ErgodicTheory.Entropy.Partition.FinJoin
public import ErgodicTheory.Entropy.Partition.Join
public import ErgodicTheory.Entropy.Partition.JoinCompare
public import ErgodicTheory.Entropy.Partition.JoinSigmaAlgebra
public import ErgodicTheory.Entropy.Partition.JoinSubadditive
public import ErgodicTheory.Entropy.Partition.PreimageInvariance
public import ErgodicTheory.Entropy.Partition.Pullback
public import ErgodicTheory.Entropy.Product.FactorBound
public import ErgodicTheory.Entropy.Product.Identity
public import ErgodicTheory.Entropy.Product.Rectangle
public import ErgodicTheory.Entropy.Relative.Basic
public import ErgodicTheory.Entropy.Relative.MovingLimit
public import ErgodicTheory.Entropy.Relative.System
public import ErgodicTheory.Entropy.Ruelle.AtomCount
public import ErgodicTheory.Entropy.Ruelle.Crude
public import ErgodicTheory.Entropy.Ruelle.GridPartition
public import ErgodicTheory.Entropy.Ruelle.LocalCount
public import ErgodicTheory.Entropy.Ruelle.MargulisRuelleSharp
public import ErgodicTheory.Entropy.Ruelle.PosAtomCount
public import ErgodicTheory.Entropy.Ruelle.PositivePartProduct
public import ErgodicTheory.Entropy.Ruelle.SharpCovering
public import ErgodicTheory.Entropy.Ruelle.TransitionCount
public import ErgodicTheory.Entropy.Ruelle.VolumeDistortion
public import ErgodicTheory.Ergodic.Birkhoff
public import ErgodicTheory.Ergodic.EigenvalueMixing
public import ErgodicTheory.Ergodic.Kingman.Convergence
public import ErgodicTheory.Ergodic.Kingman.Limit
public import ErgodicTheory.Ergodic.MaximalErgodic
public import ErgodicTheory.Examples.CatMap.AdlerWeiss.CoarsePartition
public import ErgodicTheory.Examples.CatMap.AdlerWeiss.CoarsePositivity
public import ErgodicTheory.Examples.CatMap.AdlerWeiss.Contraction
public import ErgodicTheory.Examples.CatMap.AdlerWeiss.Factor
public import ErgodicTheory.Examples.CatMap.AdlerWeiss.Generator
public import ErgodicTheory.Examples.CatMap.AdlerWeiss.Geometry
public import ErgodicTheory.Examples.CatMap.AdlerWeiss.MeasurePartition
public import ErgodicTheory.Examples.CatMap.AdlerWeiss.PathCount
public import ErgodicTheory.Examples.CatMap.Closing
public import ErgodicTheory.Examples.CatMap.CorrelationDecay
public import ErgodicTheory.Examples.CatMap.CorrelationExpansion
public import ErgodicTheory.Examples.CatMap.Cover
public import ErgodicTheory.Examples.CatMap.CoverMeasure
public import ErgodicTheory.Examples.CatMap.DerivativeCocycle
public import ErgodicTheory.Examples.CatMap.EigenShadow
public import ErgodicTheory.Examples.CatMap.Eigenfunction
public import ErgodicTheory.Examples.CatMap.Entropy
public import ErgodicTheory.Examples.CatMap.Entropy.GridPartition
public import ErgodicTheory.Examples.CatMap.Entropy.LowerBound
public import ErgodicTheory.Examples.CatMap.ExponentRate
public import ErgodicTheory.Examples.CatMap.FourierDecay
public import ErgodicTheory.Examples.CatMap.Krieger
public import ErgodicTheory.Examples.CatMap.GreenKubo
public import ErgodicTheory.Examples.CatMap.Mixing
public import ErgodicTheory.Examples.CatMap.NormForm
public import ErgodicTheory.Examples.CatMap.Orbit
public import ErgodicTheory.Examples.CatMap.RuelleBound
public import ErgodicTheory.Examples.CatMap.Statistics
public import ErgodicTheory.Examples.CatMap.Suspension.Coboundary
public import ErgodicTheory.Examples.CatMap.Suspension.CorrelationDecay
public import ErgodicTheory.Examples.CatMap.Suspension.Flow
public import ErgodicTheory.Examples.CatMap.Suspension.FlowExponentFunction
public import ErgodicTheory.Examples.CatMap.Suspension.HolderLivsic
public import ErgodicTheory.Examples.CatMap.Suspension.Livsic
public import ErgodicTheory.Examples.CatMap.Suspension.Oseledets
public import ErgodicTheory.Examples.CatMap.Suspension.QuotientCocycle
public import ErgodicTheory.Examples.CatMap.Suspension.TimeOneErgodic
public import ErgodicTheory.Examples.CatMap.Suspension.VarRoofHolderLivsic
public import ErgodicTheory.Examples.CatMap.Splitting
public import ErgodicTheory.Examples.CatMap.SymbolicTower
public import ErgodicTheory.Examples.CatMap.Telescope
public import ErgodicTheory.Examples.CatMap.Toral
public import ErgodicTheory.Examples.CatMap.TowerPositivity
public import ErgodicTheory.Examples.ChebyshevDegree
public import ErgodicTheory.Examples.ChebyshevPesin
public import ErgodicTheory.Examples.ChebyshevProduct
public import ErgodicTheory.Examples.Elementary
public import ErgodicTheory.Examples.Rokhlin.DoublingAlickiFannes
public import ErgodicTheory.Examples.Rokhlin.DoublingEquality
public import ErgodicTheory.Examples.Rokhlin.DoublingInterval
public import ErgodicTheory.Examples.Rokhlin.DoublingJoinCells
public import ErgodicTheory.Examples.Rokhlin.DoublingPesin
public import ErgodicTheory.Examples.Rokhlin.UniformJoin
public import ErgodicTheory.Examples.RuelleDoubling
public import ErgodicTheory.Examples.SingularDiagonal
public import ErgodicTheory.Krieger.CodeMap
public import ErgodicTheory.Krieger.Coding.EntropyBookkeeping
public import ErgodicTheory.Krieger.Coding.Estimates
public import ErgodicTheory.Krieger.Coding.MarkerDecode
public import ErgodicTheory.Krieger.Coding.MarkerLayout
public import ErgodicTheory.Krieger.Coding.Measurable
public import ErgodicTheory.Krieger.Coding.StageCode
public import ErgodicTheory.Krieger.CountableEntropy
public import ErgodicTheory.Krieger.Fano
public import ErgodicTheory.Krieger.FiniteGenerator
public import ErgodicTheory.Krieger.GeneratingMod0
public import ErgodicTheory.Krieger.GeneratingOfSeparating
public import ErgodicTheory.Krieger.GeneratorEntropy
public import ErgodicTheory.Krieger.SMB.AlgoetCover
public import ErgodicTheory.Krieger.SMB.Basic
public import ErgodicTheory.Krieger.SMB.BreimanTelescoping
public import ErgodicTheory.Krieger.SMB.ChungMaker
public import ErgodicTheory.Krieger.SMB.InfoFunction
public import ErgodicTheory.Krieger.SMB.NameCovering
public import ErgodicTheory.Krieger.SMB.Pointwise
public import ErgodicTheory.Krieger.SMB.Sharp
public import ErgodicTheory.Krieger.SMB.TypicalNames
public import ErgodicTheory.Krieger.SmallSet
public import ErgodicTheory.Krieger.StageLemma
public import ErgodicTheory.Krieger.Tower.CompleteBlockBase
public import ErgodicTheory.Krieger.Tower.FirstReturn
public import ErgodicTheory.Krieger.Tower.Rokhlin
public import ErgodicTheory.Krieger.Tower.Skyscraper
public import ErgodicTheory.Krieger.Tower.TypicalBase
public import ErgodicTheory.Krieger.ZIterate
public import ErgodicTheory.Livsic
public import ErgodicTheory.Lyapunov.ChainRecursion
public import ErgodicTheory.Lyapunov.DimZero
public import ErgodicTheory.Lyapunov.Extensions.BottomExponent
public import ErgodicTheory.Lyapunov.Extensions.ConstantCocycle
public import ErgodicTheory.Lyapunov.Extensions.ConstantCocycleSpectralRadius
public import ErgodicTheory.Lyapunov.Extensions.Corollaries
public import ErgodicTheory.Lyapunov.Extensions.DetIdentity
public import ErgodicTheory.Lyapunov.Extensions.ExponentSums
public import ErgodicTheory.Lyapunov.Extensions.ExteriorCocycle
public import ErgodicTheory.Lyapunov.Extensions.Inverse
public import ErgodicTheory.Lyapunov.Extensions.NonErgodic
public import ErgodicTheory.Lyapunov.Extensions.Regularity
public import ErgodicTheory.Lyapunov.Extensions.Restriction
public import ErgodicTheory.Lyapunov.Extensions.Spectrum
public import ErgodicTheory.Lyapunov.ExteriorNorm.Weyl
public import ErgodicTheory.Lyapunov.FastIndexSpectralEnvelope
public import ErgodicTheory.Lyapunov.Filtration
public import ErgodicTheory.Lyapunov.Filtration.FromInterfaces
public import ErgodicTheory.Lyapunov.Filtration.FromSpectralIdent
public import ErgodicTheory.Lyapunov.Filtration.FromSpectralUpper
public import ErgodicTheory.Lyapunov.Filtration.FromTopGapEnvelope
public import ErgodicTheory.Lyapunov.Filtration.InterfaceReduction
public import ErgodicTheory.Lyapunov.Forward
public import ErgodicTheory.Lyapunov.Forward.Angle
public import ErgodicTheory.Lyapunov.Forward.GradedOverlap
public import ErgodicTheory.Lyapunov.Forward.GradedOverlapTopGap
public import ErgodicTheory.Lyapunov.Forward.MeasurableProjector
public import ErgodicTheory.Lyapunov.Forward.SpectralFiltration
public import ErgodicTheory.Lyapunov.GrowthFunction
public import ErgodicTheory.Lyapunov.NormedSpace
public import ErgodicTheory.Lyapunov.LimitEigenbasis
public import ErgodicTheory.Lyapunov.LimitSlowSpaceSpectralBound
public import ErgodicTheory.Lyapunov.Measurable
public import ErgodicTheory.Lyapunov.MeasurableSubspace
public import ErgodicTheory.Lyapunov.OseledetsLimit.Limit
public import ErgodicTheory.Lyapunov.Ruelle.ReverseEntryBound
public import ErgodicTheory.Lyapunov.Ruelle.SpectralUpperBound
public import ErgodicTheory.Lyapunov.Singular.BandLimit
public import ErgodicTheory.Lyapunov.Singular.Basic
public import ErgodicTheory.Lyapunov.Singular.Borel.Filtration
public import ErgodicTheory.Lyapunov.Singular.Borel.FiltrationAEMeasurable
public import ErgodicTheory.Lyapunov.Singular.Borel.JointMeasurableLambdaBar
public import ErgodicTheory.Lyapunov.Singular.Borel.LambdaBarEReal
public import ErgodicTheory.Lyapunov.Singular.Borel.MeasurableProjection
public import ErgodicTheory.Lyapunov.Singular.Borel.StarProjectionPolar
public import ErgodicTheory.Lyapunov.Singular.Det
public import ErgodicTheory.Lyapunov.Singular.DimMeasurable
public import ErgodicTheory.Lyapunov.Singular.Exponent
public import ErgodicTheory.Lyapunov.Singular.ExponentBounds
public import ErgodicTheory.Lyapunov.Singular.ExponentTop
public import ErgodicTheory.Lyapunov.Singular.Filtration
public import ErgodicTheory.Lyapunov.Singular.GradedOverlap
public import ErgodicTheory.Lyapunov.Singular.IndexExponent
public import ErgodicTheory.Lyapunov.Singular.Kernel.Equivariant
public import ErgodicTheory.Lyapunov.Singular.Kernel.Eventual
public import ErgodicTheory.Lyapunov.Singular.Kernel.EventualProjector
public import ErgodicTheory.Lyapunov.Singular.Kernel.MeasurableGraph
public import ErgodicTheory.Lyapunov.Singular.Kernel.Projector
public import ErgodicTheory.Lyapunov.Singular.Kernel.Stratum
public import ErgodicTheory.Lyapunov.Singular.Kernel.Submodule
public import ErgodicTheory.Lyapunov.Singular.LambdaBarFiltration
public import ErgodicTheory.Lyapunov.Singular.Oseledets
public import ErgodicTheory.Lyapunov.Singular.Rank.Basic
public import ErgodicTheory.Lyapunov.Singular.Rank.Measurable
public import ErgodicTheory.Lyapunov.Singular.Rank.Minor
public import ErgodicTheory.Lyapunov.Singular.SlowSpace
public import ErgodicTheory.Lyapunov.Singular.SpectralValues
public import ErgodicTheory.Lyapunov.Singular.SpectrumConstant
public import ErgodicTheory.Lyapunov.Singular.SublevelEventual
public import ErgodicTheory.Lyapunov.Singular.SublevelProjector
public import ErgodicTheory.Lyapunov.Singular.SubspaceDist
public import ErgodicTheory.Lyapunov.SlowFiltrationMeasurable
public import ErgodicTheory.Lyapunov.SpectralIdentification
public import ErgodicTheory.Lyapunov.SpectralMeasurable
public import ErgodicTheory.Lyapunov.SpectrumConstancy
public import ErgodicTheory.Lyapunov.SpectrumStratumBounds
public import ErgodicTheory.Lyapunov.StratumLogGrowthBounds
public import ErgodicTheory.Lyapunov.TopGapEnvelope
public import ErgodicTheory.Lyapunov.Ultrametric
public import ErgodicTheory.MeasureTheory.AnalyticSetLemmas
public import ErgodicTheory.MeasureTheory.AnalyticUniversallyMeasurable
public import ErgodicTheory.MeasureTheory.CoanalyticReduction
public import ErgodicTheory.MeasureTheory.CompactSectionProjection
public import ErgodicTheory.MeasureTheory.CoveringFromVolume
public import ErgodicTheory.MeasureTheory.KunuguiNovikov
public import ErgodicTheory.MeasureTheory.LusinContinuousOn
public import ErgodicTheory.MeasureTheory.NovikovSeparation
public import ErgodicTheory.MeasureTheory.ProbabilityMeasurePolish
public import ErgodicTheory.MeasureTheory.PushforwardContinuous
public import ErgodicTheory.MeasureTheory.SectionExistenceAnalytic
public import ErgodicTheory.Multifractal
public import ErgodicTheory.MultiplicativeErgodic
public import ErgodicTheory.Quantum.AbelianCorner
public import ErgodicTheory.Quantum.AbelianCornerSystem
public import ErgodicTheory.Quantum.AbelianFekete
public import ErgodicTheory.Quantum.ClassicalIndicator
public import ErgodicTheory.Quantum.ClassicalPartition
public import ErgodicTheory.Quantum.ClassicalSimple
public import ErgodicTheory.Quantum.ClassicalUpperBound
public import ErgodicTheory.Smooth.DerivativeCocycle
public import ErgodicTheory.Smooth.Expanding
public import ErgodicTheory.Smooth.Pesin.ManeLowerBound
public import ErgodicTheory.Smooth.Pesin.PesinFormula
public import ErgodicTheory.Smooth.Pesin.SRBData
public import ErgodicTheory.Smooth.Pesin.UnstableJacobian
public import ErgodicTheory.Smooth.RokhlinExpanding
public import ErgodicTheory.TwoSided.CocycleZ
public import ErgodicTheory.TwoSided.ForwardFiltration
public import ErgodicTheory.TwoSided.Invertible
public import ErgodicTheory.TwoSided.MeasurableInf
public import ErgodicTheory.TwoSided.Reflection
public import ErgodicTheory.TwoSided.RestrictedCocycle
public import ErgodicTheory.TwoSided.RestrictedExponent
public import ErgodicTheory.TwoSided.SpectralRank
public import ErgodicTheory.TwoSided.Splitting
public import ErgodicTheory.TwoSided.SplittingAngle
public import ErgodicTheory.TwoSided.Transversality

/-!
# ErgodicTheory

Root module of the `ErgodicTheory` library: a Lean 4 + Mathlib formalization of the
Oseledets multiplicative ergodic theorem (MET) and of results built on the same cocycle and matrix
infrastructure. It covers the discrete forward filtration MET
(`ErgodicTheory.oseledets_filtration`) with its additive/geometric extensions (Lyapunov spectrum,
exponent sums, exterior-power growth, trace–det identity, inverse/time-reversal, restriction,
non-ergodic and singular forms), the two-sided splitting (`ErgodicTheory.oseledets_splitting`),
and the continuous-flow MET (`ErgodicTheory.oseledets_flow`). It also includes the entropy
layer (Kolmogorov–Sinai, Abramov–Rokhlin, Margulis–Ruelle), Krieger's generator theorem,
multifractal/smooth-dynamics modules, and `ErgodicTheory.Quantum.*`, which compares the
Alicki–Fannes entropy of the separate `OperatorEntropy` library with Kolmogorov–Sinai entropy.

This module imports the whole development.

## Layout (principal entry points)

* `ErgodicTheory.Cocycle.Basic` — the iterated linear cocycle and its basic API.
* `ErgodicTheory.Cocycle.Norm` — measurability of the L2 operator norm and matrix inverse.
* `ErgodicTheory.Cocycle.FurstenbergKesten` — the extremal Lyapunov exponents.
* `ErgodicTheory.Ergodic.MaximalErgodic` — the maximal ergodic inequality.
* `ErgodicTheory.Ergodic.Birkhoff` — the pointwise Birkhoff ergodic theorem.
* `ErgodicTheory.Ergodic.Kingman.Convergence` — Kingman's subadditive ergodic theorem.
* `ErgodicTheory.Lyapunov.MeasurableSubspace` — measurably-varying subspaces.
* `ErgodicTheory.Lyapunov.*` — Lyapunov exponents, the filtration, and the
  assembly of the theorem (`OseledetsLimit`, `TopGapEnvelope`, `Filtration.FromTopGapEnvelope`, …).
* `ErgodicTheory.MultiplicativeErgodic` — the theorem `oseledets_filtration`.
* `ErgodicTheory.Lyapunov.Extensions.*` — companion results and additive extensions (multiplicities,
  spectrum uniqueness, top-exponent norm growth, exponent sums, exterior forms).
* `ErgodicTheory.Lyapunov.Singular.*` — the Oseledets theorem for singular (non-invertible)
  cocycles, with the kernel, rank and Borel-measurability layers.
* `ErgodicTheory.TwoSided.*` — the two-sided splitting `oseledets_splitting`.
* `ErgodicTheory.Continuous.*` — the continuous-flow MET `oseledets_flow`, flow entropy, and the
  special-flow (suspension) layer `ErgodicTheory.Continuous.Suspension.*`.
* `ErgodicTheory.Quantum.*` — Alicki–Fannes entropy of classical systems compared with
  Kolmogorov–Sinai entropy; the only modules that import the `OperatorEntropy` library.
* `ErgodicTheory.Livsic.*` — the Livšic cohomological rigidity theorem (`livsic_fullShift`) for the
  one-sided full shift, for continuous and for bounded measurable solutions.

The main theorems (`ErgodicTheory.oseledets_filtration`, `oseledets_splitting`, `oseledets_flow`
and the others listed in `test/AxiomAudit.lean`) depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. `test/AxiomAudit.lean` is a default `lake` build target
(`defaultTargets` in `lakefile.toml`); it checks these axiom sets with
`#guard_msgs in #print axioms`, so `lake build` fails if they change.
-/
