/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.MultiplicativeErgodic
import ErgodicTheory.Lyapunov.NormedSpace
import ErgodicTheory.Continuous.AddAction
import ErgodicTheory.Lyapunov.Extensions.Corollaries
import ErgodicTheory.Lyapunov.Extensions.Spectrum
import ErgodicTheory.Lyapunov.Extensions.ExponentSums
import ErgodicTheory.Lyapunov.Extensions.ExteriorCocycle
import ErgodicTheory.Lyapunov.Extensions.DetIdentity
import ErgodicTheory.Lyapunov.Extensions.Inverse
import ErgodicTheory.Lyapunov.Extensions.Restriction
import ErgodicTheory.Lyapunov.Extensions.NonErgodic
import ErgodicTheory.Lyapunov.Extensions.Regularity
import ErgodicTheory.Lyapunov.Singular.Basic
import ErgodicTheory.Lyapunov.Singular.Exponent
import ErgodicTheory.Lyapunov.Singular.ExponentBounds
import ErgodicTheory.Lyapunov.Singular.ExponentTop
import ErgodicTheory.Lyapunov.Singular.Det
import ErgodicTheory.Lyapunov.Singular.Kernel.Stratum
import ErgodicTheory.Lyapunov.Singular.Rank.Basic
import ErgodicTheory.Lyapunov.Singular.Kernel.Submodule
import ErgodicTheory.Lyapunov.Singular.Kernel.Eventual
import ErgodicTheory.Lyapunov.Singular.Kernel.Equivariant
import ErgodicTheory.Lyapunov.Singular.Rank.Measurable
import ErgodicTheory.Lyapunov.Singular.Rank.Minor
import ErgodicTheory.Lyapunov.Singular.DimMeasurable
import ErgodicTheory.Lyapunov.Singular.Kernel.MeasurableGraph
import ErgodicTheory.Lyapunov.Singular.Kernel.Projector
import ErgodicTheory.Lyapunov.Singular.Kernel.EventualProjector
import ErgodicTheory.Lyapunov.Singular.SublevelProjector
import ErgodicTheory.Lyapunov.Singular.SublevelEventual
import ErgodicTheory.Lyapunov.Singular.SubspaceDist
import ErgodicTheory.Lyapunov.Singular.SpectralValues
import ErgodicTheory.Lyapunov.Singular.SpectrumConstant
import ErgodicTheory.Lyapunov.Singular.SlowSpace
import ErgodicTheory.Lyapunov.Singular.IndexExponent
import ErgodicTheory.Lyapunov.Singular.BandLimit
import ErgodicTheory.Lyapunov.Singular.GradedOverlap
import ErgodicTheory.Lyapunov.Singular.Filtration
import ErgodicTheory.Lyapunov.Singular.Oseledets
import ErgodicTheory.Examples.SingularDiagonal
import ErgodicTheory.Lyapunov.Singular.LambdaBarFiltration
import ErgodicTheory.Lyapunov.Extensions.ConstantCocycle
import ErgodicTheory.TwoSided.Invertible
import ErgodicTheory.TwoSided.SpectralRank
import ErgodicTheory.TwoSided.MeasurableInf
import ErgodicTheory.TwoSided.ForwardFiltration
import ErgodicTheory.Ergodic.Kingman.Limit
import ErgodicTheory.Cocycle.FurstenbergKestenLimit
import ErgodicTheory.TwoSided.Reflection
import ErgodicTheory.TwoSided.RestrictedCocycle
import ErgodicTheory.TwoSided.RestrictedExponent
import ErgodicTheory.TwoSided.Transversality
import ErgodicTheory.TwoSided.Splitting
import ErgodicTheory.TwoSided.SplittingAngle
import ErgodicTheory.Continuous.Flow
import ErgodicTheory.Continuous.Reduction
import ErgodicTheory.Continuous.BetweenTimes
import ErgodicTheory.Continuous.Equivariance
import ErgodicTheory.Continuous.MultiplicativeErgodicFlow
import ErgodicTheory.Continuous.Suspension.Basic
import ErgodicTheory.Continuous.Suspension.Measure
import ErgodicTheory.Continuous.Suspension.Space
import ErgodicTheory.Continuous.Suspension.Flow
import ErgodicTheory.Continuous.Suspension.FlowMeasurePreserving
import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTime
import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeTop
import ErgodicTheory.Continuous.Suspension.Cocycle.Return
import ErgodicTheory.Continuous.Suspension.Cocycle.LapCount
import ErgodicTheory.Continuous.Suspension.Cocycle.Section
import ErgodicTheory.Continuous.Suspension.Cocycle.Cover
import ErgodicTheory.Continuous.Suspension.Cocycle.CoverFlow
import ErgodicTheory.Continuous.Suspension.Cocycle.Descent
import ErgodicTheory.Continuous.Suspension.Cocycle.LapNorm
import ErgodicTheory.Continuous.Suspension.Exponent.AlongReturns
import ErgodicTheory.Continuous.Suspension.Cocycle.BetweenReturns
import ErgodicTheory.Continuous.Suspension.Exponent.FullTime
import ErgodicTheory.Continuous.Suspension.Exponent.BoundedRoof
import ErgodicTheory.Continuous.Suspension.SectionMeasure
import ErgodicTheory.Continuous.Suspension.Disintegration
import ErgodicTheory.Continuous.Suspension.Exponent.GrowthDescent
import ErgodicTheory.Continuous.Suspension.Exponent.QuotientDescent
import ErgodicTheory.Continuous.Suspension.Exponent.OnQuotient
import ErgodicTheory.Continuous.Suspension.Exponent.QuotientValue
import ErgodicTheory.Continuous.Suspension.Exponent.QuotientImage
import ErgodicTheory.Continuous.Suspension.Exponent.SpaceLevel
import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeMeasurable
import ErgodicTheory.Continuous.Suspension.Exponent.ExponentSet
import ErgodicTheory.Smooth.DerivativeCocycle
import ErgodicTheory.Smooth.Expanding
import ErgodicTheory.Smooth.RokhlinExpanding
import ErgodicTheory.Smooth.Pesin.SRBData
import ErgodicTheory.Smooth.Pesin.UnstableJacobian
import ErgodicTheory.Smooth.Pesin.ManeLowerBound
import ErgodicTheory.Smooth.Pesin.PesinFormula
import ErgodicTheory.Examples.Elementary
import ErgodicTheory.Entropy.Partition.Basic
import ErgodicTheory.Entropy.Partition.Join
import ErgodicTheory.Entropy.Partition.PreimageInvariance
import ErgodicTheory.Entropy.Partition.JoinSubadditive
import ErgodicTheory.Entropy.Partition.Pullback
import ErgodicTheory.Entropy.KolmogorovSinai.Basic
import ErgodicTheory.Entropy.KolmogorovSinai.Bounds
import ErgodicTheory.Entropy.KolmogorovSinai.System
import ErgodicTheory.Entropy.KolmogorovSinai.Infimum
import ErgodicTheory.Entropy.KolmogorovSinai.Join
import ErgodicTheory.Entropy.KolmogorovSinai.Mono
import ErgodicTheory.Entropy.Ruelle.PositivePartProduct
import ErgodicTheory.MeasureTheory.CoveringFromVolume
import ErgodicTheory.MeasureTheory.AnalyticUniversallyMeasurable
import ErgodicTheory.Entropy.Ruelle.TransitionCount
import ErgodicTheory.Entropy.Ruelle.GridPartition
import ErgodicTheory.Entropy.Ruelle.LocalCount
import ErgodicTheory.Entropy.Ruelle.SharpCovering
import ErgodicTheory.Entropy.Ruelle.MargulisRuelleSharp
import ErgodicTheory.Lyapunov.Singular.Borel.FiltrationAEMeasurable
import ErgodicTheory.Lyapunov.Extensions.ConstantCocycleSpectralRadius
import ErgodicTheory.Continuous.Suspension.Exponent.FullSpectrum
import ErgodicTheory.Examples.RuelleDoubling
import ErgodicTheory.Examples.CatMap.Orbit
import ErgodicTheory.Examples.CatMap.Toral
import ErgodicTheory.Examples.CatMap.Krieger
import ErgodicTheory.Examples.CatMap.DerivativeCocycle
import ErgodicTheory.Examples.CatMap.Splitting
import ErgodicTheory.Examples.CatMap.RuelleBound
import ErgodicTheory.Examples.Rokhlin.UniformJoin
import ErgodicTheory.Examples.Rokhlin.DoublingJoinCells
import ErgodicTheory.Examples.Rokhlin.DoublingEquality
import ErgodicTheory.Examples.Rokhlin.DoublingPesin
import ErgodicTheory.Examples.Rokhlin.DoublingInterval
import ErgodicTheory.Examples.Rokhlin.DoublingAlickiFannes
import ErgodicTheory.Examples.ChebyshevPesin
import ErgodicTheory.Examples.ChebyshevDegree
import ErgodicTheory.Examples.ChebyshevProduct
import ErgodicTheory.Lyapunov.Extensions.BottomExponent
import ErgodicTheory.Entropy.Conditional.ChainRule
import ErgodicTheory.Entropy.Conditional.Pullback
import ErgodicTheory.Entropy.Conditional.JointPullback
import ErgodicTheory.Entropy.Conditional.Mono
import ErgodicTheory.Entropy.Conditional.Continuity
import ErgodicTheory.Entropy.Relative.System
import ErgodicTheory.Entropy.FactorEntropy
import ErgodicTheory.Entropy.FactorGeneratorSaturate
import ErgodicTheory.Entropy.Conditional.GivenPartition
import ErgodicTheory.Entropy.AbramovRokhlin
import ErgodicTheory.Entropy.AbramovRokhlinPartition
import ErgodicTheory.Entropy.Relative.MovingLimit
import ErgodicTheory.Entropy.GeneratorTheorem
import ErgodicTheory.Krieger.ZIterate
import ErgodicTheory.Krieger.SMB.InfoFunction
import ErgodicTheory.Krieger.SMB.AlgoetCover
import ErgodicTheory.Krieger.Tower.Rokhlin
import ErgodicTheory.Krieger.GeneratingMod0
import ErgodicTheory.Krieger.StageLemma
import ErgodicTheory.Krieger.Coding.EntropyBookkeeping
import ErgodicTheory.Krieger.FiniteGenerator
import ErgodicTheory.Krieger.CountableEntropy
import ErgodicTheory.Krieger.SMB.Basic
import ErgodicTheory.Krieger.SMB.Sharp
import ErgodicTheory.Krieger.CodeMap
import ErgodicTheory.Krieger.SMB.NameCovering
import ErgodicTheory.Krieger.SMB.Pointwise
import ErgodicTheory.Krieger.SMB.ChungMaker
import ErgodicTheory.Krieger.SMB.BreimanTelescoping
import ErgodicTheory.Multifractal
-- Direct imports of the `Multifractal` modules whose declarations are audited below (they are
-- also re-exported by the `ErgodicTheory.Multifractal` umbrella above; importing them directly
-- keeps the audit independent of that umbrella).
import ErgodicTheory.Multifractal.Bernoulli.Dimension
import ErgodicTheory.Multifractal.Bernoulli.Entropy
import ErgodicTheory.Multifractal.Bernoulli.Ergodic
import ErgodicTheory.Multifractal.Bernoulli.Heterogeneous
import ErgodicTheory.Multifractal.Bernoulli.Suspension.FlowEntropy
import ErgodicTheory.Multifractal.Bernoulli.Suspension.FlowErgodic
import ErgodicTheory.Multifractal.Bernoulli.Suspension.RenyiDimension
import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Ergodic
import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Generating
import ErgodicTheory.Multifractal.Bernoulli.TwoSided.SystemEntropy
import ErgodicTheory.Multifractal.Degeneracy
import ErgodicTheory.Multifractal.HausdorffDimension
import ErgodicTheory.Multifractal.LocalDimension
import ErgodicTheory.Multifractal.LogConvex
import ErgodicTheory.Multifractal.Measure
import ErgodicTheory.Multifractal.Monotone
import ErgodicTheory.Multifractal.RefiningLimit
import ErgodicTheory.Multifractal.Flow.Empirical
import ErgodicTheory.Multifractal.Flow.Partition
import ErgodicTheory.Multifractal.SymbolicDimension
import ErgodicTheory.Entropy.GeneratorTheoremTwoSided
import ErgodicTheory.Continuous.Suspension.StandardBorel
import ErgodicTheory.Entropy.Product.Identity
import ErgodicTheory.Multifractal.Bernoulli.Suspension.TimeOneEntropy
import ErgodicTheory.Multifractal.Bernoulli.Suspension.CondEntropy
import ErgodicTheory.Entropy.Product.RelativeIdentity
import ErgodicTheory.Entropy.Conditional.ChainRuleSigmaAlgebra
import ErgodicTheory.Entropy.Relative.Conjugacy
import OperatorEntropy
-- Direct imports of the `OperatorEntropy` modules whose declarations are audited below (they are
-- also re-exported by the `OperatorEntropy` umbrella above).
import OperatorEntropy.Basic
import OperatorEntropy.PartialTrace
import OperatorEntropy.KroneckerSpectrum
import OperatorEntropy.Klein
import OperatorEntropy.Additivity
import OperatorEntropy.Subadditivity
import OperatorEntropy.DiagonalSpectrum
import OperatorEntropy.EntropyRank
import OperatorEntropy.EntropyStrictPos
import OperatorEntropy.PartialTraceKraus
import OperatorEntropy.AlickiFannes.Refinement
import OperatorEntropy.AlickiFannes.Construction
import ErgodicTheory.Quantum.AbelianCorner
import OperatorEntropy.AlickiFannes.GramFactorization
import OperatorEntropy.Analysis.BoundedRate
import OperatorEntropy.AlickiFannes.FiniteDimZero
import OperatorEntropy.AlickiFannes.PauliPartition
import ErgodicTheory.Quantum.AbelianCornerSystem
import ErgodicTheory.Quantum.AbelianFekete
import ErgodicTheory.Quantum.ClassicalPartition
import ErgodicTheory.Quantum.ClassicalIndicator
import ErgodicTheory.Quantum.ClassicalSimple
import ErgodicTheory.Quantum.ClassicalUpperBound
import OperatorEntropy.GramEntropy
import OperatorEntropy.MixtureEntropy
import OperatorEntropy.AlickiFannes.SubadditivityCounterexample
import OperatorEntropy.RelativeEntropy
import OperatorEntropy.Petz.RecoveryMap
import OperatorEntropy.Lieb.OperatorConvex
import OperatorEntropy.RelEntropyAdditivity
import OperatorEntropy.DataProcessing.StinespringReduction
import OperatorEntropy.Lieb.UnitaryCompletion
import OperatorEntropy.Lieb.Dilation
import OperatorEntropy.Lieb.Perspective
import OperatorEntropy.Lieb.JointConvexity
import OperatorEntropy.Lieb.JointConvexityStates
import OperatorEntropy.DataProcessing.Twirl
import OperatorEntropy.DataProcessing.GeneralInput
import OperatorEntropy.DataProcessing.Kraus
import OperatorEntropy.DataProcessing.Channels
import OperatorEntropy.Petz.MixedAncillaSufficiency
import OperatorEntropy.Petz.PartialTraceSufficiency
import OperatorEntropy.Petz.KrausSufficiency
import OperatorEntropy.Petz.Theorem
import OperatorEntropy.Petz.Support
import OperatorEntropy.Petz.Compression
-- Direct imports of the cat-map suspension-flow module and the Livšic modules whose declarations
-- are audited below.
import ErgodicTheory.Examples.CatMap.Suspension.Flow
import ErgodicTheory.Livsic.Defs
import ErgodicTheory.Livsic.HolderExtend
import ErgodicTheory.Livsic.Abstract
import ErgodicTheory.Livsic.FullShiftClosing
import ErgodicTheory.Livsic.DenseOrbit
import ErgodicTheory.Livsic.Rigidity.Continuous
import ErgodicTheory.Livsic.Rigidity.Bounded
import ErgodicTheory.Livsic.FullShift
-- Direct imports of the Livšic modules for the two-sided shift, subshifts of finite type, the cat
-- map and the doubling map, whose declarations are guarded below.
import ErgodicTheory.Livsic.ErgodicDenseOrbit
import ErgodicTheory.Livsic.DoublingClosing
import ErgodicTheory.Livsic.Doubling
import ErgodicTheory.Livsic.SubshiftFiniteType
import ErgodicTheory.Livsic.SubshiftDenseOrbit
import ErgodicTheory.Livsic.BiShift.Metric
import ErgodicTheory.Livsic.BiShift.Closing
import ErgodicTheory.Livsic.BiShift.DenseOrbit
import ErgodicTheory.Livsic.BiShift.FullShift
import ErgodicTheory.Examples.CatMap.Cover
import ErgodicTheory.Examples.CatMap.EigenShadow
import ErgodicTheory.Examples.CatMap.Closing
-- Direct imports of the modules for the flow exponent on the suspension space (`flowExponentAt`,
-- defined on the quotient) and its cat-map instance.
import ErgodicTheory.Continuous.Suspension.Exponent.QuotientFunction
import ErgodicTheory.Examples.CatMap.Suspension.FlowExponentFunction
-- Direct imports of the Livšic theory for flows: flow coboundaries without regularity
-- assumptions, the periodic-orbit obstruction, and its form for suspension flows.
import ErgodicTheory.Livsic.Flow.Coboundary
import ErgodicTheory.Continuous.Suspension.Livsic.PeriodicObstruction
import ErgodicTheory.Examples.CatMap.Suspension.Coboundary
import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Mixing
import ErgodicTheory.Ergodic.EigenvalueMixing
import ErgodicTheory.Continuous.Suspension.TimeOne.FourierCoeff
import ErgodicTheory.Continuous.Suspension.TimeOne.Parseval
import ErgodicTheory.Continuous.Suspension.TimeOne.Ergodic
import ErgodicTheory.Multifractal.Bernoulli.Suspension.TimeOneErgodic
-- Direct imports of the cat-map spectral-rigidity modules (vanishing of eigenfunctions, and
-- ergodicity of the time-`1` map for a constant irrational roof).
import ErgodicTheory.Examples.CatMap.Eigenfunction
import ErgodicTheory.Examples.CatMap.Suspension.TimeOneErgodic
import ErgodicTheory.Entropy.KolmogorovSinai.Pow
import ErgodicTheory.Continuous.Suspension.Rescale
import ErgodicTheory.Continuous.Suspension.TimeOne.Entropy
-- Direct imports for the measurable Livšic theorem with unbounded solutions (Katok–Hasselblatt
-- 19.2.4): the Lusin theorem, the two-sided natural extension as a factor and the past ⊗ future
-- product structure, the stable/unstable essential-oscillation bounds, the Fubini step, and the
-- measurable rigidity equivalence.
import ErgodicTheory.MeasureTheory.LusinContinuousOn
import ErgodicTheory.Livsic.Rigidity.Measurable
import ErgodicTheory.Livsic.BiShift.Factor
import ErgodicTheory.Livsic.BiShift.ProductStructure
import ErgodicTheory.Livsic.BiShift.StableOscillation
import ErgodicTheory.Livsic.BiShift.UnstableOscillation
import ErgodicTheory.Livsic.BiShift.MeasurableRigidity
import ErgodicTheory.Livsic.Rigidity.MeasurableBernoulli

-- Direct imports for the Arsenin–Kunugui theory: closure properties of analytic sets, the
-- generalized first separation and coanalytic weak-reduction theorems, the Saint Raymond /
-- Kunugui–Novikov section theorems, the projection theorem for Borel sets with compact sections
-- (Novikov, Srivastava 4.7.11), and the everywhere-Borel singular filtration.
import ErgodicTheory.MeasureTheory.AnalyticSetLemmas
import ErgodicTheory.MeasureTheory.NovikovSeparation
import ErgodicTheory.MeasureTheory.CoanalyticReduction
import ErgodicTheory.MeasureTheory.KunuguiNovikov
import ErgodicTheory.MeasureTheory.CompactSectionProjection
import ErgodicTheory.Lyapunov.Singular.Borel.Filtration
import ErgodicTheory.Entropy.Partition.FinJoin
import ErgodicTheory.Entropy.Partition.JoinCompare
import ErgodicTheory.Continuous.Entropy.CondEntropyShift
import ErgodicTheory.Continuous.Entropy.Continuity
import ErgodicTheory.Continuous.Suspension.MeasureContinuity
import ErgodicTheory.Continuous.Entropy.Abramov
-- Direct imports of the Livšic theorem for constant-roof suspension flows and the cat-map
-- toral-mixing / eigenfunction-rigidity modules whose declarations are audited below.
import ErgodicTheory.Continuous.Suspension.Livsic.ConstRoof
import ErgodicTheory.Examples.CatMap.Suspension.Livsic
import ErgodicTheory.Examples.CatMap.Mixing
-- Direct imports of the cat-map entropy (Adler–Weiss) and quotient-level
-- suspension FlowCocycle modules whose declarations are guarded below.
import ErgodicTheory.Examples.CatMap.Entropy
import ErgodicTheory.Examples.CatMap.Entropy.LowerBound
import ErgodicTheory.Examples.CatMap.AdlerWeiss.Generator
import ErgodicTheory.Examples.CatMap.AdlerWeiss.PathCount
import ErgodicTheory.Examples.CatMap.Suspension.QuotientCocycle
import ErgodicTheory.Examples.CatMap.Suspension.Oseledets
import ErgodicTheory.Examples.CatMap.CorrelationDecay
import ErgodicTheory.Examples.CatMap.NormForm
import ErgodicTheory.Examples.CatMap.ExponentRate
import ErgodicTheory.Examples.CatMap.Statistics
import ErgodicTheory.Continuous.Suspension.Cocycle.Quotient
import ErgodicTheory.Krieger.GeneratingOfSeparating
import ErgodicTheory.Krieger.GeneratorEntropy
-- Direct imports of the Hölder Livšic theorem for suspension flows (the metric on the suspension
-- space, constant and variable roofs, and the cat-map instance).
import ErgodicTheory.Continuous.Suspension.Metric.BowenWalters
import ErgodicTheory.Continuous.Suspension.Metric.BowenWaltersVarRoof
import ErgodicTheory.Livsic.Flow.HolderConstRoof
import ErgodicTheory.Livsic.Flow.HolderVarRoof
import ErgodicTheory.Examples.CatMap.Suspension.HolderLivsic
import ErgodicTheory.Examples.CatMap.Suspension.VarRoofHolderLivsic
import ErgodicTheory.Examples.CatMap.AdlerWeiss.Factor
import ErgodicTheory.Examples.CatMap.AdlerWeiss.CoarsePartition
import ErgodicTheory.Examples.CatMap.SymbolicTower
import ErgodicTheory.Examples.CatMap.TowerPositivity
import OperatorEntropy.EntropyPure
import OperatorEntropy.DephasingNoRecovery
import OperatorEntropy.AlickiFannes.AbelianRestriction
import OperatorEntropy.AlickiFannes.NoCommonMasa
import OperatorEntropy.GrowingTower.Tower
import OperatorEntropy.GrowingTower.PartialDephasing
import OperatorEntropy.GrowingTower.BlockPosDef
import OperatorEntropy.GrowingTower.ChainAlgebra
import OperatorEntropy.GrowingTower.ChainState
import OperatorEntropy.GrowingTower.ModularClock
import OperatorEntropy.GrowingTower.QuantumBernoulli
import ErgodicTheory.Multifractal.Renyi.Entropy
import ErgodicTheory.Multifractal.Renyi.Rate
import ErgodicTheory.Multifractal.Renyi.Bernoulli
import ErgodicTheory.MeasureTheory.ProbabilityMeasurePolish
import ErgodicTheory.MeasureTheory.PushforwardContinuous
import ErgodicTheory.MeasureTheory.SectionExistenceAnalytic

/-!
# Axiom audit

Checks that `ErgodicTheory.oseledets_filtration` and the other main declarations of the two
libraries depend only on the standard axioms of Lean and Mathlib, and in particular not on
`sorryAx`.  The audited declarations cover the Oseledets filtration and its corollaries, the
additive, exterior, inverse and singular extensions of the Lyapunov theory, the two-sided
splitting and the continuous-flow theorem, entropy theory, Krieger's generator theorem,
multifractal analysis, and finite-dimensional quantum entropy (von Neumann and Umegaki relative
entropy, Klein's inequality, Lieb's joint convexity, the data-processing inequality, the
Alicki–Fannes dynamical entropy, and Petz's theorem).

Each guarded block below fixes the axiom set of one declaration (via `guard_msgs`), and the
build fails if it changes.  Most blocks expect `[propext, Classical.choice, Quot.sound]`; a few
(e.g. `ErgodicTheory.goldenMean_proper`, a decidable non-membership fact, which needs only
`[propext]`) expect a smaller set.  `AxiomAudit` is a `defaultTargets` entry (see
`lakefile.toml`), so the check runs on every `lake build`; it produces no output on success.

The audit checks only the axioms used.  It does not check that a declaration states what
its name suggests, nor that its hypotheses are satisfiable; several audited theorems carry
hypotheses, which are documented at their definitions.
-/

/-- info: 'ErgodicTheory.oseledets_filtration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_filtration

/-- info: 'ErgodicTheory.oseledets_filtration_normedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.oseledets_filtration_normedSpace

/-- info: 'ErgodicTheory.cocycle_toEuclideanMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.cocycle_toEuclideanMatrix

/-- info: 'ErgodicTheory.MeasurableSubspace.measurableSet_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurableSubspace.measurableSet_mem

/-- info: 'ErgodicTheory.MeasurePreservingFlow.measurePreserving_vadd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.measurePreserving_vadd

/-- info: 'OperatorEntropy.vonNeumannEntropy_eq_trace_cfc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_eq_trace_cfc

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_eq_lim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_eq_lim

/-- info: 'ErgodicTheory.Entropy.condKsEntropyPartition_eq_lim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.condKsEntropyPartition_eq_lim

/-- info: 'ErgodicTheory.oseledets_filtration'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_filtration'

/-- info: 'ErgodicTheory.oseledets_top_exponent_eq_furstenbergKesten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_top_exponent_eq_furstenbergKesten

/-- info: 'ErgodicTheory.oseledets_filtration_with_multiplicities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_filtration_with_multiplicities

/-- info: 'ErgodicTheory.IsOseledetsFiltration.ae_mem_iff_limsup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.IsOseledetsFiltration.ae_mem_iff_limsup_le

/-- info: 'ErgodicTheory.IsOseledetsFiltration.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.IsOseledetsFiltration.unique

/-- info: 'ErgodicTheory.IsOseledetsFiltration.tendsto_log_opNorm_cocycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.IsOseledetsFiltration.tendsto_log_opNorm_cocycle

/-- info: 'ErgodicTheory.IsOseledetsFiltration.exists_finrank_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.IsOseledetsFiltration.exists_finrank_ae_eq

/-- info: 'ErgodicTheory.IsOseledetsFiltration.exists_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.IsOseledetsFiltration.exists_multiplicity

/-- info: 'ErgodicTheory.IsOseledetsFiltration.k_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.IsOseledetsFiltration.k_pos

-- Additive extensions: the full Lyapunov spectrum object.

/-- info: 'ErgodicTheory.exponents_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exponents_antitone

/-- info: 'ErgodicTheory.exponents_tendsto_log_singularValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exponents_tendsto_log_singularValue

/-- info: 'ErgodicTheory.chosenLam_eq_of_ae_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.chosenLam_eq_of_ae_tendsto

/-- info: 'ErgodicTheory.exponents_eq_of_ae_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exponents_eq_of_ae_tendsto

/-- info: 'ErgodicTheory.exponents_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exponents_eq_iff

/-- info: 'ErgodicTheory.exp_exponents_eq_eigenvalues₀_oseledetsLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exp_exponents_eq_eigenvalues₀_oseledetsLimit

-- Exponent sums, sign/vanishing, and the top-k telescoping.

/-- info: 'ErgodicTheory.sumPosExp_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sumPosExp_nonneg

/-- info: 'ErgodicTheory.sumPosExp_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sumPosExp_eq_zero_iff

/-- info: 'ErgodicTheory.sumPosExp_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sumPosExp_pos_iff

/-- info: 'ErgodicTheory.sumNegExp_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sumNegExp_nonpos

/-- info: 'ErgodicTheory.sumNegExp_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sumNegExp_eq_zero_iff

/-- info: 'ErgodicTheory.sumNegExp_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sumNegExp_neg_iff

/-- info: 'ErgodicTheory.gammaK_eq_sum_top_exponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.gammaK_eq_sum_top_exponents

-- Exterior/wedge growth and the trace/determinant identity.

/-- info: 'ErgodicTheory.cocycle_extGen_eq_compound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycle_extGen_eq_compound

/-- info: 'ErgodicTheory.tendsto_log_opNorm_compound_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_log_opNorm_compound_cocycle

/-- info: 'ErgodicTheory.sumPosExp_eq_gammaK_card_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sumPosExp_eq_gammaK_card_pos

/-- info: 'ErgodicTheory.sumAllExp_eq_integral_log_abs_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sumAllExp_eq_integral_log_abs_det

/-- info: 'ErgodicTheory.tendsto_log_abs_det_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_log_abs_det_cocycle

/-- info: 'ErgodicTheory.tendsto_abs_det_cocycle_atTop_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_abs_det_cocycle_atTop_zero

-- Inverse / time reversal.

/-- info: 'ErgodicTheory.singularValues_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.singularValues_inv

/-- info: 'ErgodicTheory.tendsto_log_singularValue_inv_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_log_singularValue_inv_cocycle

/-- info: 'ErgodicTheory.topExponent_inv_eq_neg_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.topExponent_inv_eq_neg_bot

-- Restriction to an invariant subbundle.

/-- info: 'ErgodicTheory.restrictedSpectrum_subset_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restrictedSpectrum_subset_ae

/-- info: 'ErgodicTheory.restricted_multiplicity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_multiplicity_le

/-- info: 'ErgodicTheory.restricted_finrank_invariant_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_finrank_invariant_ae

-- The Oseledets filtration of the cocycle restricted to an invariant subbundle.

/-- info: 'ErgodicTheory.restricted_inf_measurableSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_inf_measurableSubspace

/-- info: 'ErgodicTheory.restricted_inf_witness_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_inf_witness_equivariant

/-- info: 'ErgodicTheory.restricted_inf_witness_finrank_invariant_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_inf_witness_finrank_invariant_ae

/-- info: 'ErgodicTheory.restricted_inf_finrank_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_inf_finrank_ae_eq

/-- info: 'ErgodicTheory.restricted_flag_structure_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_flag_structure_ae

/-- info: 'ErgodicTheory.restricted_strict_filtration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_strict_filtration

-- Non-ergodic version.

/-- info: 'ErgodicTheory.tendsto_gammaK_nonergodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_gammaK_nonergodic

/-- info: 'ErgodicTheory.exists_exponents_nonergodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exists_exponents_nonergodic

/-- info: 'ErgodicTheory.exists_sumPosExp_nonergodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exists_sumPosExp_nonergodic

-- Regularity in the generator: Fekete infimum and upper/lower semicontinuity.

/-- info: 'ErgodicTheory.gammaK_eq_gammaKInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.gammaK_eq_gammaKInf

/-- info: 'ErgodicTheory.gammaK_eq_iInf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.gammaK_eq_iInf

/-- info: 'ErgodicTheory.gammaK_upperSemicontinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.gammaK_upperSemicontinuous

/-- info: 'ErgodicTheory.topExponent_upperSemicontinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.topExponent_upperSemicontinuous

/-- info: 'ErgodicTheory.botExp_lowerSemicontinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.botExp_lowerSemicontinuous

/-- info: 'ErgodicTheory.botExp_eq_exponents_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.botExp_eq_exponents_last

-- Continuity in the generator under a.e. convergence and uniform integrability (Vitali).

/-- info: 'ErgodicTheory.ae_tendsto_logSprod_of_ae_tendsto_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_tendsto_logSprod_of_ae_tendsto_generator

/-- info: 'ErgodicTheory.tendsto_integral_logSprod_of_unifIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_integral_logSprod_of_unifIntegrable

/-- info: 'ErgodicTheory.tendsto_integral_logSprod_of_ae_unifIntegrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_integral_logSprod_of_ae_unifIntegrable

/-- info: 'ErgodicTheory.gammaK_upperSemicontinuous_of_ae_unifIntegrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.gammaK_upperSemicontinuous_of_ae_unifIntegrable

-- Singular / one-sided upper bounds without invertibility.

/-- info: 'ErgodicTheory.limsup_logNorm_le_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.limsup_logNorm_le_top

/-- info: 'ErgodicTheory.limsup_logSprod_le_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.limsup_logSprod_le_top

-- Singular / one-sided: EReal lift of the log⁺ limits and the limsup = exponent sharpening.

/-- info: 'ErgodicTheory.tendsto_top_posLogNorm_ereal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_top_posLogNorm_ereal

/-- info: 'ErgodicTheory.limsup_eq_liminf_posLogNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.limsup_eq_liminf_posLogNorm

/-- info: 'ErgodicTheory.limsup_logNorm_eq_top_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.limsup_logNorm_eq_top_of_pos

/-- info: 'ErgodicTheory.tendsto_top_posLogSprod_ereal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_top_posLogSprod_ereal

/-- info: 'ErgodicTheory.limsup_logSprod_eq_top_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.limsup_logSprod_eq_top_of_pos

-- Singular: the EReal-valued forward singular exponent γ_k (no invertibility assumed).

/-- info: 'ErgodicTheory.measurable_forwardSingularExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_forwardSingularExponent

/-- info: 'ErgodicTheory.forwardSingularExponent_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.forwardSingularExponent_zero

-- EReal exponent tie-in: the cumulative exponent γ_k is bounded by k · γ_1.

/-- info: 'ErgodicTheory.forwardSingularExponent_le_natCast_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.forwardSingularExponent_le_natCast_mul

-- EReal exponent tie-in: top singular value = L2 opNorm, hence γ_1 = top exponent.

/-- info: 'ErgodicTheory.top_singularValue_eq_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.top_singularValue_eq_opNorm

/-- info: 'ErgodicTheory.sprod_one_eq_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sprod_one_eq_opNorm

/-- info: 'ErgodicTheory.forwardSingularExponent_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.forwardSingularExponent_one_eq

/-- info: 'ErgodicTheory.ae_forwardSingularExponent_one_eq_topExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_forwardSingularExponent_one_eq_topExponent

-- Top cumulative exponent: the full singular product is |det|, hence γ_d via log⁺|det|.

/-- info: 'ErgodicTheory.forwardSingularExponent_full_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.forwardSingularExponent_full_eq

-- Γ_d and determinant growth: a.e. γ_d = ↑Γ_d⁺, and the log⁺|det| growth rate when positive.

-- EReal exponent with log in place of log⁺: the −∞ stratum of volume collapse (Quas,
-- Raghunathan).

-- Kernel stratum: the measurable −∞ volume-collapse set {x | γ_d^log = ⊥}.

/-- info: 'ErgodicTheory.singularKernelSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.singularKernelSet

/-- info: 'ErgodicTheory.measurableSet_singularKernelSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_singularKernelSet

/-- info: 'ErgodicTheory.measurableSet_finiteSingularExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_finiteSingularExponent

/-- info: 'ErgodicTheory.singularKernelSet_compl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.singularKernelSet_compl_eq

-- Rank filtration data: the cocycle rank and its non-increasing rank-drop.

/-- info: 'ErgodicTheory.cocycleRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleRank

/-- info: 'ErgodicTheory.cocycleRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleRank_le

/-- info: 'ErgodicTheory.cocycleRank_add_le_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleRank_add_le_min

-- Filtration flag: the cocycle kernel submodule grows monotonically along the orbit.

/-- info: 'ErgodicTheory.cocycleKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleKer

/-- info: 'ErgodicTheory.cocycleKer_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleKer_le_add

/-- info: 'ErgodicTheory.finrank_cocycleKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.finrank_cocycleKer

/-- info: 'ErgodicTheory.mem_cocycleKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.mem_cocycleKer

-- Filtration flag bottom: the eventual (stabilized) cocycle kernel.

/-- info: 'ErgodicTheory.cocycleKer_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleKer_mono

/-- info: 'ErgodicTheory.eventualKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.eventualKer

/-- info: 'ErgodicTheory.finrank_eventualKer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.finrank_eventualKer_le

-- Filtration flag equivariance: A_x maps the eventual kernel forward along T.

/-- info: 'ErgodicTheory.mapsTo_cocycleKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.mapsTo_cocycleKer

/-- info: 'ErgodicTheory.eventualKer_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.eventualKer_equivariant

-- Measurable flag: determinantal rank measurability — the full-rank stratum.

/-- info: 'Matrix.rank_eq_card_iff_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Matrix.rank_eq_card_iff_det_ne_zero

/-- info: 'ErgodicTheory.measurable_minor_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_minor_det

/-- info: 'ErgodicTheory.measurableSet_cocycleRank_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_cocycleRank_eq_full

-- Rank measurability: minor-nonsingular ⟹ rank ≥ r (easy direction).

/-- info: 'Matrix.le_rank_of_submatrix_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Matrix.le_rank_of_submatrix_det_ne_zero

-- Measurability of the rank: the rank is the largest size of a nonsingular minor.

/-- info: 'Matrix.le_rank_iff_exists_submatrix_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Matrix.le_rank_iff_exists_submatrix_det_ne_zero

/-- info: 'ErgodicTheory.measurableSet_le_cocycleRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_le_cocycleRank

/-- info: 'ErgodicTheory.measurable_cocycleRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_cocycleRank

-- Measurability of the eventual rank and of the dimension of the eventual kernel.

/-- info: 'ErgodicTheory.measurable_eventualRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_eventualRank

/-- info: 'ErgodicTheory.eventualKerDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.eventualKerDim

/-- info: 'ErgodicTheory.measurable_eventualKerDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_eventualKerDim

-- Singular kernel graph: measurable graph of the eventual-kernel subspace family.

/-- info: 'ErgodicTheory.mem_eventualKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.mem_eventualKer

/-- info: 'ErgodicTheory.measurable_cocycleMulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_cocycleMulVec

/-- info: 'ErgodicTheory.measurableSet_graph_cocycleKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_graph_cocycleKer

/-- info: 'ErgodicTheory.measurableSet_graph_eventualKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_graph_eventualKer

/-- info: 'ErgodicTheory.measurableSet_mem_eventualKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_mem_eventualKer

-- Singular kernel projector: Euclidean Gram spectral projector onto the cocycle kernel.

/-- info: 'ErgodicTheory.orthProjMatrix_cocycleKerEuclid_eq_spectralProjector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.orthProjMatrix_cocycleKerEuclid_eq_spectralProjector

/-- info: 'ErgodicTheory.measurable_orthProjMatrix_cocycleKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_orthProjMatrix_cocycleKer

-- Singular eventual-kernel projector: limit projector onto the eventual kernel.

/-- info: 'ErgodicTheory.measurable_orthProjMatrix_eventualKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_orthProjMatrix_eventualKer

/-- info: 'ErgodicTheory.measurableSubspace_eventualKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSubspace_eventualKer

-- Sublevel slow-space stratum: the per-step, per-threshold Gram sublevel spectral
-- subspace (the threshold-`t` generalization of the kernel stratum), and its measurability.

/-- info: 'ErgodicTheory.cocycleSublevelEuclid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleSublevelEuclid

/-- info: 'ErgodicTheory.measurableSubspace_cocycleSublevelEuclid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSubspace_cocycleSublevelEuclid

/-- info: 'ErgodicTheory.measurableSubspace_cocycleSublevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSubspace_cocycleSublevel

-- Two-sided splitting: backward generator and cocycle.

/-- info: 'ErgodicTheory.cocycle_backwardGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycle_backwardGen

/-- info: 'ErgodicTheory.cocycle_backwardGen_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycle_backwardGen_iterate

-- Two-sided splitting: forward dimension formula and measurability of intersections.

/-- info: 'ErgodicTheory.ae_finrank_vslow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_finrank_vslow

/-- info: 'ErgodicTheory.MeasurableSubspace.inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.MeasurableSubspace.inf

/-- info: 'ErgodicTheory.tendsto_pow_orthProj_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_pow_orthProj_inf

-- Two-sided splitting: the one-sided filtration with the dimension formula.

/-- info: 'ErgodicTheory.oseledets_filtration_dims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_filtration_dims

-- Two-sided splitting: identification of the Kingman means.

/-- info: 'ErgodicTheory.tendsto_kingman_ergodic_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_kingman_ergodic_means

-- Two-sided splitting: exponent reflection (backward spectrum = -forward spectrum, reversed).

/-- info: 'ErgodicTheory.sum_mu0_eq_neg_sum_lam0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sum_mu0_eq_neg_sum_lam0

/-- info: 'ErgodicTheory.reflect_of_counting_and_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.reflect_of_counting_and_sum

/-- info: 'ErgodicTheory.expEnum_eq_neg_rev_of_counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.expEnum_eq_neg_rev_of_counting

-- Two-sided splitting: the restricted envelope along backward orbits.

/-- info: 'ErgodicTheory.isSubadditiveCocycle_restLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.isSubadditiveCocycle_restLog

/-- info: 'ErgodicTheory.restLog_eq_on_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restLog_eq_on_good

/-- info: 'ErgodicTheory.restLog_backward_kingman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restLog_backward_kingman

-- Two-sided splitting: the restricted Kingman constant equals λᵢ (backward envelope).

/-- info: 'ErgodicTheory.restricted_const_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_const_eq

-- Two-sided splitting: transversality and the counting bound.

/-- info: 'ErgodicTheory.ae_inf_eq_bot_of_neg_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_inf_eq_bot_of_neg_sum

/-- info: 'ErgodicTheory.ae_counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_counting

/-- info: 'ErgodicTheory.inf_eq_bot_of_neg_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.inf_eq_bot_of_neg_sum

-- Two-sided splitting: the invariant direct-sum decomposition.

/-- info: 'ErgodicTheory.oseledets_splitting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_splitting

-- Two-sided splitting: sub-exponential angles between complementary partial sums.

/-- info: 'ErgodicTheory.tendsto_inv_mul_comp_iterate_of_abs_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.tendsto_inv_mul_comp_iterate_of_abs_sub_le

/-- info: 'ErgodicTheory.tendsto_log_sinMinAngle_of_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.tendsto_log_sinMinAngle_of_splitting

/-- info: 'ErgodicTheory.oseledets_splitting_angle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.oseledets_splitting_angle

-- Continuous-flow MET: flow, cocycle and the reduction identity.

/-- info: 'ErgodicTheory.MeasurePreservingFlow.natCast_eq_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.MeasurePreservingFlow.natCast_eq_iterate

/-- info: 'ErgodicTheory.FlowCocycle.toCocycle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.FlowCocycle.toCocycle_eq

-- Continuous-flow MET: reduction to the discrete theorem for the time-1 map.

/-- info: 'ErgodicTheory.exists_isOseledetsFiltration_timeOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exists_isOseledetsFiltration_timeOne

-- Continuous-flow MET: from integer-time to continuous-time growth (between-times bounds).

/-- info: 'ErgodicTheory.ae_tendsto_flowError_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_tendsto_flowError_zero

/-- info: 'ErgodicTheory.tendsto_log_norm_atTop_of_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_log_norm_atTop_of_discrete

-- Continuous-flow MET: flow equivariance (fixed-time sublinearity, limsup shift).

/-- info: 'ErgodicTheory.ae_tendsto_logNorm_fixedTime_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_tendsto_logNorm_fixedTime_zero

/-- info: 'ErgodicTheory.glim_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.glim_shift

/-- info: 'ErgodicTheory.ae_flow_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_flow_equivariant

-- Continuous-flow MET: flow-equivariant filtration and continuous-time growth.

/-- info: 'ErgodicTheory.oseledets_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_flow

/-- info: 'ErgodicTheory.oseledets_flow_of_ergodic_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_flow_of_ergodic_time

-- Continuous-flow MET, strict equivariance (every point, every time) under joint measurability.

/-- info: 'ErgodicTheory.orthProjMatrix_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.orthProjMatrix_map

/-- info: 'ErgodicTheory.FlowCocycle.map_regularize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.FlowCocycle.map_regularize

/-- info: 'ErgodicTheory.FlowCocycle.measurableSubspace_regularize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.FlowCocycle.measurableSubspace_regularize

/-- info: 'ErgodicTheory.FlowCocycle.ae_regularize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.FlowCocycle.ae_regularize_eq

/-- info: 'ErgodicTheory.oseledets_flow_of_ergodic_time_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_flow_of_ergodic_time_everywhere

-- Continuous-flow MET for an ergodic flow: Pugh–Shub (ergodic flows have ergodic times).

/-- info: 'ErgodicTheory.oseledets_flow_timeOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.oseledets_flow_timeOne

/-- info: 'ErgodicTheory.MeasurePreservingFlow.isErgodic_of_ergodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.isErgodic_of_ergodic

/-- info: 'ErgodicTheory.MeasurePreservingFlow.IsErgodic.ae_eq_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.IsErgodic.ae_eq_const

/-- info: 'ErgodicTheory.MeasurePreservingFlow.isErgodic_iff_ae_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.isErgodic_iff_ae_invariant

/-- info: 'ErgodicTheory.MeasurePreservingFlow.integral_mul_conj_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.integral_mul_conj_eq_zero

/-- info: 'ErgodicTheory.MeasurePreservingFlow.countable_setOf_isEigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.countable_setOf_isEigenvalue

/-- info: 'ErgodicTheory.MeasurePreservingFlow.orbitCoeff_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.orbitCoeff_flow

/-- info: 'ErgodicTheory.MeasurePreservingFlow.tsum_sq_orbitCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.tsum_sq_orbitCoeff

/-- info: 'ErgodicTheory.MeasurePreservingFlow.exists_isEigenvalue_of_not_ergodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.exists_isEigenvalue_of_not_ergodic

/-- info: 'ErgodicTheory.MeasurePreservingFlow.countable_setOf_not_ergodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.countable_setOf_not_ergodic

/-- info: 'ErgodicTheory.MeasurePreservingFlow.IsErgodic.exists_ergodic_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.MeasurePreservingFlow.IsErgodic.exists_ergodic_time

/-- info: 'ErgodicTheory.measurable_suspensionFlow_unitRoof_uncurry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.measurable_suspensionFlow_unitRoof_uncurry

/-- info: 'ErgodicTheory.measurable_quotientFlowCocycle_uncurry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.measurable_quotientFlowCocycle_uncurry

-- constant-cocycle Lyapunov exponents (specialization to a constant generator `A ≡ M`).

/-- info: 'ErgodicTheory.cocycle_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycle_const

/-- info: 'ErgodicTheory.qpow_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.qpow_const

/-- info: 'ErgodicTheory.oseledetsLimit_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledetsLimit_const

/--
info: 'ErgodicTheory.exp_exponents_const_eq_eigenvalues₀_absMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErgodicTheory.exp_exponents_const_eq_eigenvalues₀_absMatrix

/-- info: 'ErgodicTheory.exponents_const_of_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exponents_const_of_symm

-- derivative (tangent) cocycle of a differentiable self-map.

/-- info: 'ErgodicTheory.chainRule_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.chainRule_cocycle

/--
info: 'ErgodicTheory.oseledets_filtration_derivativeCocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_filtration_derivativeCocycle

-- concrete worked examples (doubling map, irrational rotation, Arnold cat-map matrix).

/-- info: 'ErgodicTheory.doublingMap_topExponent_eq_log_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.doublingMap_topExponent_eq_log_two

/-- info: 'ErgodicTheory.irrationalRotation_exponents_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.irrationalRotation_exponents_eq_zero

/-- info: 'ErgodicTheory.catMapMatrix_exponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.catMapMatrix_exponents

/-- info: 'ErgodicTheory.catMapMatrix_exponents_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.catMapMatrix_exponents_sum_eq_zero

-- Shannon entropy of a finite measurable partition.

/-- info: 'ErgodicTheory.Entropy.entropy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_nonneg

/-- info: 'ErgodicTheory.Entropy.entropy_le_log_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_le_log_card

/--
info: 'ErgodicTheory.Entropy.MeasurePartition.sum_toReal_measure_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.MeasurePartition.sum_toReal_measure_eq_one

/-- info: 'ErgodicTheory.Entropy.entropy_le_log_card_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_le_log_card_partition

/-- info: 'ErgodicTheory.isAddFundamentalDomain_suspensionDomain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.isAddFundamentalDomain_suspensionDomain

/-- info: 'ErgodicTheory.suspension_exists_unique_act_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspension_exists_unique_act_mem

/-- info: 'ErgodicTheory.exists_unique_lt_of_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exists_unique_lt_of_strictMono

/-- info: 'ErgodicTheory.roofSum_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.roofSum_add_one

-- Measure layer: the suspension invariant-measure foundation.

/-- info: 'ErgodicTheory.measurePreserving_shear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurePreserving_shear

/-- info: 'ErgodicTheory.measurePreserving_suspensionGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurePreserving_suspensionGen

/-- info: 'ErgodicTheory.measure_suspensionDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measure_suspensionDomain

-- T-invariance of partition entropy.

/-- info: 'ErgodicTheory.Entropy.entropy_comp_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_comp_preimage

-- Subadditivity of entropy: H(α∨β) ≤ H(α)+H(β).

/-- info: 'ErgodicTheory.Entropy.MeasurePartition.measure_eq_sum_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.MeasurePartition.measure_eq_sum_inter

/-- info: 'ErgodicTheory.Entropy.sum_negMulLog_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.sum_negMulLog_le

/-- info: 'ErgodicTheory.Entropy.entropy_join_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_join_le

-- Pullback partition: the T⁻¹ partition and the T-invariance of its entropy.

/-- info: 'ErgodicTheory.Entropy.entropy_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_pullback

-- Fekete limit: the flat Fin-indexed KS join, its subadditive entropy sequence, and
-- the Kolmogorov–Sinai entropy as the Fekete limit.

/-- info: 'ErgodicTheory.Entropy.ksJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksJoin

/-- info: 'ErgodicTheory.Entropy.ksEntropySeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropySeq

/-- info: 'ErgodicTheory.Entropy.ksEntropySeq_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropySeq_subadditive

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition

/-- info: 'ErgodicTheory.Entropy.tendsto_ksEntropySeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.tendsto_ksEntropySeq

-- KS entropy bounds: h(α,T) ≥ 0 and h(α,T) ≤ H(α).

/-- info: 'ErgodicTheory.Entropy.ksEntropySeq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropySeq_one

/-- info: 'ErgodicTheory.Entropy.ksEntropySeq_le_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropySeq_le_nsmul

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_nonneg

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_le_entropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_le_entropy

-- KS entropy of the system: h(T) = ⨆_α h(α,T) as an EReal supremum.

/-- info: 'ErgodicTheory.Entropy.ksEntropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropy

/-- info: 'ErgodicTheory.Entropy.le_ksEntropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.le_ksEntropy

/-- info: 'ErgodicTheory.Entropy.ksEntropy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropy_nonneg

-- KS entropy property: the Fekete inf bound h(α,T) ≤ ksEntropySeq n / n.

/-- info: 'ErgodicTheory.Entropy.bddBelow_ksEntropySeq_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.bddBelow_ksEntropySeq_div

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_le_ksEntropySeq_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_le_ksEntropySeq_div

-- Dynamical subadditivity: h(α∨β,T) ≤ h(α,T) + h(β,T).

/-- info: 'ErgodicTheory.Entropy.joinPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.joinPartition

/-- info: 'ErgodicTheory.Entropy.ksEntropySeq_join_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropySeq_join_le

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_join_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_join_le

-- Entropy refinement-monotonicity: h(α,T) ≤ h(α∨β,T).

/-- info: 'ErgodicTheory.Entropy.entropy_le_entropy_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_le_entropy_join

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_le_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_le_join

-- Quotient layer: the suspension space and its invariant probability measure.

/-- info: 'ErgodicTheory.measurable_suspensionMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_suspensionMk

/-- info: 'ErgodicTheory.suspensionMeasure₀_univ_eq_measure_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionMeasure₀_univ_eq_measure_box

/-- info: 'ErgodicTheory.suspensionMeasure_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionMeasure_univ

/-- info: 'ErgodicTheory.isProbabilityMeasure_suspensionMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.isProbabilityMeasure_suspensionMeasure

-- Flow layer: the suspension flow ζ_t (descent of the vertical translation) on Xᵗ.

/-- info: 'ErgodicTheory.measurePreserving_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurePreserving_translate

/-- info: 'ErgodicTheory.suspensionFlowMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionFlowMap_zero

/-- info: 'ErgodicTheory.suspensionFlowMap_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionFlowMap_add

/-- info: 'ErgodicTheory.measurable_suspensionFlowMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_suspensionFlowMap

-- Flow measure-preservation: the suspension flow is a measure-preserving flow.

/-- info: 'ErgodicTheory.measurePreserving_suspensionFlowMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurePreserving_suspensionFlowMap

/-- info: 'ErgodicTheory.suspensionFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionFlow

-- Return-time exponent: log‖A⁽ⁿ⁾‖ / τ⁽ⁿ⁾ → λ / ∫τ.

/-- info: 'ErgodicTheory.tendsto_div_of_tendsto_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_div_of_tendsto_div

/-- info: 'ErgodicTheory.roofSum_natCast_eq_birkhoffSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.roofSum_natCast_eq_birkhoffSum

/-- info: 'ErgodicTheory.tendsto_roofAverage_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_roofAverage_ae

/-- info: 'ErgodicTheory.integral_roof_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.integral_roof_pos

/-- info: 'ErgodicTheory.returnTime_tendsto_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.returnTime_tendsto_exponent

-- Top-exponent transfer: the MET top exponent transfers as λ_top / ∫τ.

/-- info: 'ErgodicTheory.IsOseledetsFiltration.returnTime_tendsto_topExponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.IsOseledetsFiltration.returnTime_tendsto_topExponent

-- Flow cocycle: the return-indexed suspension cocycle and its multiplicativity.

/-- info: 'ErgodicTheory.suspensionCocycleReturn_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionCocycleReturn_add

/-- info: 'ErgodicTheory.measurable_suspensionCocycleReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_suspensionCocycleReturn

/-- info: 'ErgodicTheory.returnTime_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.returnTime_add

/-- info: 'ErgodicTheory.suspensionCocycleReturn_returnTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionCocycleReturn_returnTime

-- Special-flow lap counter: return times diverge, and the first-passage lap count N(t,x).

/-- info: 'ErgodicTheory.returnTime_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.returnTime_strictMono

/-- info: 'ErgodicTheory.returnTime_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.returnTime_tendsto_atTop

/-- info: 'ErgodicTheory.lapCount_returnTime_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_returnTime_le

/-- info: 'ErgodicTheory.lapCount_lt_returnTime_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_lt_returnTime_succ

-- Flow cocycle on the section: Ψ_t = A^(lapCount t) and the return identity.

/-- info: 'ErgodicTheory.flowCocycleSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.flowCocycleSection

/-- info: 'ErgodicTheory.lapCount_returnTime_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_returnTime_eq

/-- info: 'ErgodicTheory.flowCocycleSection_returnTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.flowCocycleSection_returnTime

/-- info: 'ErgodicTheory.flowCocycleSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.flowCocycleSection_zero

-- Cover extension: lapCount monotone + the off-section lap-count additivity.

/-- info: 'ErgodicTheory.lapCount_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_mono

/-- info: 'ErgodicTheory.lapCount_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_unique

/-- info: 'ErgodicTheory.lapCount_returnTime_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_returnTime_add

-- Cover flow cocycle: the X×ℝ cover cocycle + its section return-boundary identity.

/-- info: 'ErgodicTheory.coverCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle

/-- info: 'ErgodicTheory.coverCocycle_section_returnTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_section_returnTime

-- Descent: the one-lap height reduction and its operator-norm bound.

/-- info: 'ErgodicTheory.coverCocycle_one_lap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_one_lap

-- Flow exponent bridge: cover-cocycle norm = base norm at return times.

/-- info: 'ErgodicTheory.coverCocycle_returnTime_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_returnTime_eq

/-- info: 'ErgodicTheory.coverCocycle_returnTime_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_returnTime_opNorm_le

-- The special-flow Lyapunov exponent along returns = λ_base / ∫τ.

/-- info: 'ErgodicTheory.coverCocycle_returnTime_tendsto_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_returnTime_tendsto_exponent

/-- info: 'ErgodicTheory.IsOseledetsFiltration.coverCocycle_returnTime_tendsto_topExponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.IsOseledetsFiltration.coverCocycle_returnTime_tendsto_topExponent

-- Special-flow structure: the flow cocycle is constant = A^(n) between returns.

/-- info: 'ErgodicTheory.coverCocycle_const_between_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_const_between_returns

-- Full-time reduction: flow-cocycle norm = base norm at the lap count + the sandwich.

/-- info: 'ErgodicTheory.coverCocycle_norm_eq_lapCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_norm_eq_lapCount

/-- info: 'ErgodicTheory.log_coverCocycle_div_eq_lapCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.log_coverCocycle_div_eq_lapCount

-- The special-flow exponent at all times = λ_base/∫τ under a bounded roof.

/-- info: 'ErgodicTheory.lapCount_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_tendsto_atTop

/-- info: 'ErgodicTheory.lapCount_returnTime_div_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_returnTime_div_tendsto_one

/-- info: 'ErgodicTheory.coverCocycle_tendsto_exponent_of_bddRoof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_tendsto_exponent_of_bddRoof

-- Suspension bridge: the cross-section embedding + gluing + section-image exponent.

/-- info: 'ErgodicTheory.suspensionMk_roof_eq_section_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionMk_roof_eq_section_base

/-- info: 'ErgodicTheory.measurable_suspensionSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_suspensionSection

/-- info: 'ErgodicTheory.coverCocycle_tendsto_exponent_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_tendsto_exponent_section

-- Suspension disintegration: base-a.e. → μ̂-a.e. transfer to the suspension measure.

/-- info: 'ErgodicTheory.suspensionMeasure_ae_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionMeasure_ae_iff

/-- info: 'ErgodicTheory.ae_suspensionMeasure_of_ae_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_suspensionMeasure_of_ae_restrict

/-- info: 'ErgodicTheory.ae_restrict_suspensionDomain_of_ae_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_restrict_suspensionDomain_of_ae_base

/-- info: 'ErgodicTheory.ae_suspensionMeasure_of_ae_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_suspensionMeasure_of_ae_base

/-- info: 'ErgodicTheory.ae_suspensionMeasure_section_exponent_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_suspensionMeasure_section_exponent_set

-- Suspension growth-rate descent: orbit re-basing + two-sided bounded op-norm discrepancy.

/-- info: 'ErgodicTheory.coverCocycle_suspensionAct_rebasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_suspensionAct_rebasing

/-- info: 'ErgodicTheory.coverCocycle_suspensionAct_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_suspensionAct_opNorm_le

/-- info: 'ErgodicTheory.coverCocycle_suspensionAct_rebasing_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_suspensionAct_rebasing_inv

/-- info: 'ErgodicTheory.coverCocycle_suspensionAct_opNorm_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_suspensionAct_opNorm_ge

-- Exponent descent: orbit re-basing has bounded log-norm discrepancy ⟹ same exponent.

/-- info: 'ErgodicTheory.norm_pos_of_isUnit_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.norm_pos_of_isUnit_det

/-- info: 'ErgodicTheory.coverCocycle_suspensionAct_log_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_suspensionAct_log_discrepancy

/-- info: 'ErgodicTheory.coverCocycle_suspensionAct_tendsto_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_suspensionAct_tendsto_exponent

-- Flow exponent on the space: the well-defined suspension-space flow exponent predicate.

/-- info: 'ErgodicTheory.HasFlowExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.HasFlowExponent

/-- info: 'ErgodicTheory.tendsto_exponent_iff_of_suspensionAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_exponent_iff_of_suspensionAct

/-- info: 'ErgodicTheory.hasFlowExponent_of_suspensionAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.hasFlowExponent_of_suspensionAct

-- Flow exponent value: the section flow exponent + the μ̂-a.e. flow-exponent statement.

/-- info: 'ErgodicTheory.tendsto_coverCocycle_exponent_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_coverCocycle_exponent_of_section

/-- info: 'ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image

-- Measurability of the quotient image (the hypothesis `hmeas`).

/-- info: 'ErgodicTheory.suspensionActEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionActEquiv

/-- info: 'ErgodicTheory.suspensionActEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionActEquiv_apply

/-- info: 'ErgodicTheory.measurableSet_suspensionAct_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_suspensionAct_image

/-- info: 'ErgodicTheory.preimage_image_suspensionMk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.preimage_image_suspensionMk

/-- info: 'ErgodicTheory.measurableSet_suspensionMk_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_suspensionMk_image

/-- info: 'ErgodicTheory.measurableSet_suspensionMk_exponent_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_suspensionMk_exponent_image

-- The flow exponent on the suspension space without the hypothesis `hmeas`.

/-- info: 'ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurableSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurableSet

/-- info: 'ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_flowOrbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_flowOrbit

-- Measurability of the convergence set of the cover cocycle; the flow exponent on the
-- suspension space assuming only `Measurable A`.

/-- info: 'ErgodicTheory.measurableSet_coverCocycle_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_coverCocycle_exponent

/-- info: 'ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurable

/-- info: 'ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_flowOrbit_of_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_flowOrbit_of_measurable

-- Det-free singular infra: subspace-convergence tool + per-direction EReal exponent.

/-- info: 'ErgodicTheory.cauchySeq_of_summable_subspaceDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cauchySeq_of_summable_subspaceDist

/-- info: 'ErgodicTheory.exists_tendsto_orthProjMatrix_of_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exists_tendsto_orthProjMatrix_of_summable

-- The positive-part singular-value product identity, used for the Margulis–Ruelle inequality.

/-- info: 'ErgodicTheory.Entropy.sum_posLog_singularValues_toEuclideanLin_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.sum_posLog_singularValues_toEuclideanLin_eq

-- Singular Lyapunov spectrum without determinants: the per-direction exponent (with values in
-- [−∞, ∞)) is antitone, measurable and a.e. finite; threshold ladder for the slow-space flag.

/-- info: 'ErgodicTheory.singularSpectralValue_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.singularSpectralValue_antitone

/-- info: 'ErgodicTheory.measurable_singularSpectralValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_singularSpectralValue

/-- info: 'ErgodicTheory.ae_singularSpectralValue_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_singularSpectralValue_lt_top

/-- info: 'ErgodicTheory.exists_cutThresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exists_cutThresholds

-- The singular Lyapunov spectrum is a.e. constant (without determinants), and the Horn
-- singular-value inequality σ_k(g∘f) ≤ σ_k(g)·‖f‖.

/-- info: 'ErgodicTheory.singularValues_comp_le_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.singularValues_comp_le_opNorm

/-- info: 'ErgodicTheory.singularSpectralValue_invariant_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.singularSpectralValue_invariant_ae

/-- info: 'ErgodicTheory.ae_singularSpectralValue_eq_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_singularSpectralValue_eq_const

-- Singular cocycles: the slow-space step, and the reduction of the convergence of `V_j` to a
-- summability condition.

/-- info: 'ErgodicTheory.measurableSubspace_vSlowSingularStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSubspace_vSlowSingularStep

/-- info: 'ErgodicTheory.vSlowSingularStep_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.vSlowSingularStep_mono

/-- info: 'ErgodicTheory.tendsto_orthProjMatrix_vSlowSingularStep_of_tendsto_bandProjector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_orthProjMatrix_vSlowSingularStep_of_tendsto_bandProjector

-- Singular cocycles: per-index singular exponents and inverse-free band-projector convergence.

/-- info: 'ErgodicTheory.exists_tendsto_logSingularTermE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exists_tendsto_logSingularTermE

/-- info: 'ErgodicTheory.ae_tendsto_bandProjector_of_exponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ae_tendsto_bandProjector_of_exponents

/-- info: 'ErgodicTheory.ae_tendsto_orthProjMatrix_vSlowSingularStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ae_tendsto_orthProjMatrix_vSlowSingularStep

/-- info: 'ErgodicTheory.lambdaBarE_le_of_limit_slow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.lambdaBarE_le_of_limit_slow

/-- info: 'ErgodicTheory.oseledets_filtration_singular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.oseledets_filtration_singular

/-- info: 'ErgodicTheory.oseledets_filtration_halfProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.oseledets_filtration_halfProjection

-- Algebraic forward filtration: the lambdaBar sublevel as a submodule, antitone + equivariant
-- (floored growth + the det-free HasFiniteTopGrowth finiteness hypothesis).

/-- info: 'ErgodicTheory.lambdaBarSublevel_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lambdaBarSublevel_antitone

/-- info: 'ErgodicTheory.lambdaBarSublevel_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lambdaBarSublevel_equivariant

-- Measurability of a subspace family whose projector is a pointwise limit of measurable ones.

/-- info: 'ErgodicTheory.measurableSubspace_of_tendsto_orthProjMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSubspace_of_tendsto_orthProjMatrix

-- The a.e.-measurable forward Lyapunov projector of the singular MET, from the measurable graph
-- via universal measurability of analytic sets (Lusin/Choquet).

-- Every analytic set in a standard Borel space is universally measurable (NullMeasurableSet for
-- every s-finite measure), via Choquet capacitability.

/-- info: 'MeasureTheory.AnalyticSet.nullMeasurableSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MeasureTheory.AnalyticSet.nullMeasurableSet

-- Margulis–Ruelle inequality h(T) ≤ ∑ λᵢ⁺ for a C¹ map of Euclidean space and an ergodic measure
-- with compact support, together with the counting steps.

/-- info: 'ErgodicTheory.margulisRuelle_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.margulisRuelle_sharp

/-- info: 'ErgodicTheory.margulisRuelle_of_ae_eq_derivativeCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.margulisRuelle_of_ae_eq_derivativeCocycle

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_le_transitionCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_le_transitionCount

/-- info: 'ErgodicTheory.ksEntropy_le_of_gridPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ksEntropy_le_of_gridPartition

/-- info: 'ErgodicTheory.transitionCount_gridPartition_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.transitionCount_gridPartition_le

-- Mañé's Lemma 12.5: the covering number bounded by the Haar volume of the closed thickening on
-- Euclidean space.

/-- info: 'ErgodicTheory.coveringNumber_le_addHaar_div_of_addHaar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coveringNumber_le_addHaar_div_of_addHaar_le

-- The one-step covering count of a linear image of a ball, by the positive-part singular-value
-- product.

/-- info: 'ErgodicTheory.coveringCount_image_ball_le_volProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coveringCount_image_ball_le_volProd

-- The orbit growth rate (1/n) log ∏ max(1, σᵢ) → ∑ λᵢ⁺, a.e.

/-- info: 'ErgodicTheory.tendsto_log_matVolProd_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_log_matVolProd_cocycle

-- MET extensions.

/-- info: 'ErgodicTheory.topExponent_constantCocycle_eq_log_spectralRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.topExponent_constantCocycle_eq_log_spectralRadius

/-- info: 'ErgodicTheory.doublingMap_sumPosExp_eq_log_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.doublingMap_sumPosExp_eq_log_two

/-- info: 'ErgodicTheory.doublingMap_ksEntropyPartition_le_sumPosExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.doublingMap_ksEntropyPartition_le_sumPosExp

/-- info: 'ErgodicTheory.CatMapToral.ergodic_catTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.CatMapToral.ergodic_catTorus

/-- info: 'ErgodicTheory.CatMapToral.measurePreserving_catTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.CatMapToral.measurePreserving_catTorus

/-- info: 'ErgodicTheory.CatMapToral.orbit_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.CatMapToral.orbit_infinite

/-- info: 'ErgodicTheory.CatMapToral.catTorus_constCocycle_topExponent_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.CatMapToral.catTorus_constCocycle_topExponent_pos

/-- info: 'ErgodicTheory.CatMapToral.derivativeCocycle_catLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.CatMapToral.derivativeCocycle_catLift

/--
info: 'ErgodicTheory.CatMapToral.catLift_derivativeCocycle_topExponent_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErgodicTheory.CatMapToral.catLift_derivativeCocycle_topExponent_pos

/-- info: 'ErgodicTheory.CatMapToral.ergodic_catTorusEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.CatMapToral.ergodic_catTorusEquiv

/--
info: 'ErgodicTheory.CatMapToral.catTorus_oseledets_splitting_angle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErgodicTheory.CatMapToral.catTorus_oseledets_splitting_angle

/--
info: 'ErgodicTheory.CatMapToral.catTorus_restricted_strict_filtration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErgodicTheory.CatMapToral.catTorus_restricted_strict_filtration

/--
info: 'ErgodicTheory.CatMapToral.catTorus_ksEntropyPartition_le_logLambda' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErgodicTheory.CatMapToral.catTorus_ksEntropyPartition_le_logLambda

/-- info: 'ErgodicTheory.suspension_perExponent_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspension_perExponent_scaling

/-- info: 'ErgodicTheory.suspension_gammaK_flow_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspension_gammaK_flow_scaling

/-- info: 'ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_extGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_extGen

/-- info: 'ErgodicTheory.measurable_extGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_extGen

/-- info: 'ErgodicTheory.Examples.Rokhlin.rokhlin_equality_doublingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Examples.Rokhlin.rokhlin_equality_doublingMap

/--
info: 'ErgodicTheory.Examples.Rokhlin.ksEntropyPartition_doublingMap_eq_log_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErgodicTheory.Examples.Rokhlin.ksEntropyPartition_doublingMap_eq_log_two

/-- info: 'ErgodicTheory.Examples.Rokhlin.volume_binJoinCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Examples.Rokhlin.volume_binJoinCell

-- Conditional / relative entropy + Abramov–Rokhlin.

/-- info: 'ErgodicTheory.Entropy.condEntropy_join_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.condEntropy_join_eq

/-- info: 'ErgodicTheory.Entropy.condEntropy_comap_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.condEntropy_comap_pullback

/-- info: 'ErgodicTheory.Entropy.condEntropy_mono_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.condEntropy_mono_of_le

/-- info: 'ErgodicTheory.Entropy.condKsEntropy_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.condKsEntropy_bot

/-- info: 'ErgodicTheory.Entropy.factor_relative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.factor_relative_eq

/-- info: 'ErgodicTheory.Entropy.abramov_rokhlin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.abramov_rokhlin

-- The partition-level Abramov–Rokhlin identity, reduced to the Cesàro limit identity.

/-- info: 'ErgodicTheory.Entropy.entropy_joinCells_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_joinCells_of_refines

/-- info: 'ErgodicTheory.Entropy.abramovRokhlin_partition_of_tendsto_condCellSeq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.abramovRokhlin_partition_of_tendsto_condCellSeq

/-- info: 'ErgodicTheory.Entropy.condEntropy_tendsto_iSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.condEntropy_tendsto_iSup

/-- info: 'ErgodicTheory.Entropy.factor_iSup_comap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.factor_iSup_comap_eq

/--
info: 'ErgodicTheory.Entropy.condEntropyGivenPartition_eq_condEntropy_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.condEntropyGivenPartition_eq_condEntropy_generated

-- The Cesàro/martingale limit with moving index (blocking and the Lévy theorem for a fixed
-- partition) and the Abramov–Rokhlin addition formula under a base generator.

/-- info: 'ErgodicTheory.Entropy.tendsto_condEntropy_genJoin_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.tendsto_condEntropy_genJoin_div

/-- info: 'ErgodicTheory.Entropy.tendsto_condCellSeq_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.tendsto_condCellSeq_div

/-- info: 'ErgodicTheory.Entropy.abramovRokhlin_partition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.abramovRokhlin_partition

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_joinPartition_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_joinPartition_eq

/-- info: 'ErgodicTheory.Entropy.ksEntropy_le_of_isFactorMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.ksEntropy_le_of_isFactorMap

-- Krieger's finite generator theorem, its coding step and stage lemma, and the supporting
-- results: Rokhlin towers, pointwise Shannon–McMillan–Breiman, name count.

/-- info: 'ErgodicTheory.Krieger.krieger_finite_generator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.krieger_finite_generator

/-- info: 'ErgodicTheory.Krieger.krieger_finite_generator_entropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.krieger_finite_generator_entropy

/-- info: 'ErgodicTheory.Entropy.ksEntropy_eq_ksEntropyPartition_of_isGeneratingTwoSidedMod0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.ksEntropy_eq_ksEntropyPartition_of_isGeneratingTwoSidedMod0

/-- info: 'ErgodicTheory.Entropy.ksEntropy_eq_ksEntropyPartition_of_generatingMod0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.ksEntropy_eq_ksEntropyPartition_of_generatingMod0

/-- info: 'ErgodicTheory.Krieger.krieger_finite_generator_of_nullSingleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.krieger_finite_generator_of_nullSingleton

/-- info: 'ErgodicTheory.Krieger.krieger_coding_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.krieger_coding_step

/-- info: 'ErgodicTheory.Krieger.krieger_stage_lemma' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.krieger_stage_lemma

/-- info: 'ErgodicTheory.Krieger.exists_codingSetup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.exists_codingSetup

/-- info: 'ErgodicTheory.Krieger.exists_column_of_isMarker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.exists_column_of_isMarker

/-- info: 'ErgodicTheory.Krieger.columnWord_of_agree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.columnWord_of_agree

/-- info: 'ErgodicTheory.Krieger.exists_typical_tower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.exists_typical_tower

/-- info: 'ErgodicTheory.Krieger.tendsto_measure_compl_typicalSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.tendsto_measure_compl_typicalSet

/-- info: 'ErgodicTheory.Krieger.krieger_finite_generator_of_stageLemma' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.krieger_finite_generator_of_stageLemma

/-- info: 'ErgodicTheory.Krieger.kriegerStageLemma_of_codingStep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.kriegerStageLemma_of_codingStep

/-- info: 'ErgodicTheory.Krieger.ksEntropyPartition_le_markedCode_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.ksEntropyPartition_le_markedCode_add

/-- info: 'ErgodicTheory.Krieger.condEntropyGivenPartition_codePartition_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.condEntropyGivenPartition_codePartition_le

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_le_add_condEntropy_twoSided' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_le_add_condEntropy_twoSided

/-- info: 'ErgodicTheory.Krieger.aperiodic_of_ergodic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.aperiodic_of_ergodic

/-- info: 'ErgodicTheory.Krieger.exists_measurable_limit_code' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.exists_measurable_limit_code

/-- info: 'ErgodicTheory.Krieger.measurableSet_eventuallyMeasurableSpace_of_approx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.measurableSet_eventuallyMeasurableSpace_of_approx

/-- info: 'ErgodicTheory.Krieger.isGeneratingTwoSidedMod0_of_approx' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.isGeneratingTwoSidedMod0_of_approx

/-- info: 'ErgodicTheory.Krieger.isGeneratingOneSided_le_twoSided' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.isGeneratingOneSided_le_twoSided

/-- info: 'ErgodicTheory.Krieger.rokhlin_tower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.rokhlin_tower

/-- info: 'ErgodicTheory.Krieger.rokhlin_tower_aux' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.rokhlin_tower_aux

/-- info: 'ErgodicTheory.Krieger.integral_infoFun_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.integral_infoFun_eq

/-- info: 'ErgodicTheory.Krieger.ae_forall_eventually_div_infoFun_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.ae_forall_eventually_div_infoFun_le

/-- info: 'ErgodicTheory.Krieger.comap_twoSidedSat_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.comap_twoSidedSat_le

/-- info: 'ErgodicTheory.Krieger.IsGeneratingTwoSidedMod0.of_codes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.IsGeneratingTwoSidedMod0.of_codes

/-- info: 'ErgodicTheory.Krieger.isGeneratingTwoSidedMod0_of_literal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.isGeneratingTwoSidedMod0_of_literal

/-- info: 'ErgodicTheory.Krieger.cHμ_summable_of_summable_index_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Krieger.cHμ_summable_of_summable_index_mul

/-- info: 'ErgodicTheory.Krieger.lintegral_exp_infoFun_sub_log_card_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.lintegral_exp_infoFun_sub_log_card_le_one

/-- info: 'ErgodicTheory.Krieger.ae_limsup_div_infoFun_le_log_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.ae_limsup_div_infoFun_le_log_card

/-- info: 'ErgodicTheory.Krieger.ksEntropySeq_eq_sum_condEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.ksEntropySeq_eq_sum_condEntropy

/-- info: 'ErgodicTheory.Krieger.ksEntropyPartition_eq_condEntropy_iSup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.ksEntropyPartition_eq_condEntropy_iSup

/-- info: 'ErgodicTheory.Krieger.measurable_itin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.measurable_itin

/-- info: 'ErgodicTheory.Krieger.card_goodNames_le_exp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.card_goodNames_le_exp

/-- info: 'ErgodicTheory.Krieger.measure_iUnion_goodNames_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.measure_iUnion_goodNames_ge

/-- info: 'ErgodicTheory.Krieger.exists_cover_names_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.exists_cover_names_card_le

/-- info: 'ErgodicTheory.Krieger.integral_condInfoFun_eq_condEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.integral_condInfoFun_eq_condEntropy

/-- info: 'ErgodicTheory.Krieger.ae_tendsto_birkhoffAverage_condInfoFun_futureSigma' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.ae_tendsto_birkhoffAverage_condInfoFun_futureSigma

/-- info: 'ErgodicTheory.Krieger.lintegral_condInfoMaxFun_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.lintegral_condInfoMaxFun_le

/-- info: 'ErgodicTheory.Krieger.ae_tendsto_div_infoFun_of_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.ae_tendsto_div_infoFun_of_tail

/-- info: 'ErgodicTheory.Krieger.chungTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.chungTail

/-- info: 'ErgodicTheory.Krieger.lintegral_condInfoMaxFun_lt_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.lintegral_condInfoMaxFun_lt_top

/-- info: 'ErgodicTheory.Krieger.makerTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.makerTail

/-- info: 'ErgodicTheory.Krieger.ae_tendsto_div_of_breiman_telescoping' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.ae_tendsto_div_of_breiman_telescoping

/-- info: 'ErgodicTheory.Krieger.tendsto_measure_div_gt_of_breiman_telescoping' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.tendsto_measure_div_gt_of_breiman_telescoping

/-- info: 'ErgodicTheory.Krieger.ae_tendsto_div_infoFun' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.ae_tendsto_div_infoFun

/-- info: 'ErgodicTheory.Krieger.tendsto_integral_abs_div_infoFun_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.tendsto_integral_abs_div_infoFun_sub

/-- info: 'ErgodicTheory.Krieger.upperSMBInMeasure_of_ergodic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.upperSMBInMeasure_of_ergodic

-- coarse-grained multifractal analysis. The finite-resolution core (generalized
-- partition function `Z_q`, Rényi dimensions `D_q`, the singularity spectrum `f(α)`) and its
-- measure / flow layer, depending only on the standard axioms.

/-- info: 'ErgodicTheory.Multifractal.logPartitionFunction_convexOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.logPartitionFunction_convexOn

/-- info: 'ErgodicTheory.Multifractal.massExponent_concaveOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.massExponent_concaveOn

/-- info: 'ErgodicTheory.Multifractal.renyiDim_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiDim_antitone

/-- info: 'ErgodicTheory.Multifractal.partitionFunction_equalMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.partitionFunction_equalMeasure

/-- info: 'ErgodicTheory.Multifractal.renyiDimMeasure_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiDimMeasure_antitone

/-- info: 'ErgodicTheory.Multifractal.renyiDimMeasure_one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiDimMeasure_one_eq

/-- info: 'ErgodicTheory.Multifractal.renyiDimFlow_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiDimFlow_antitone

/-- info: 'ErgodicTheory.Multifractal.renyiDim_uniform_eq_dim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiDim_uniform_eq_dim

/-- info: 'ErgodicTheory.Multifractal.renyiDim_uniform_seq_tendsto_dim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiDim_uniform_seq_tendsto_dim

/-- info: 'ErgodicTheory.Multifractal.ae_tendsto_localDimension_of_absolutelyContinuous' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ae_tendsto_localDimension_of_absolutelyContinuous

/-- info: 'ErgodicTheory.Multifractal.ae_localDimension_eq_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ae_localDimension_eq_finrank

/-- info: 'ErgodicTheory.Multifractal.dimH_eq_finrank_of_ae_full_of_absolutelyContinuous' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.dimH_eq_finrank_of_ae_full_of_absolutelyContinuous

/-- info: 'ErgodicTheory.sumPosExp_eq_integral_log_abs_det_of_expanding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sumPosExp_eq_integral_log_abs_det_of_expanding

/-- info: 'ErgodicTheory.Entropy.ksEntropy_eq_ksEntropyPartition_of_generating' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.ksEntropy_eq_ksEntropyPartition_of_generating

/-- info: 'ErgodicTheory.Multifractal.dimH_le_of_fine_cover_mass_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.dimH_le_of_fine_cover_mass_lower

/-- info: 'ErgodicTheory.Multifractal.dimH_eq_of_localDimension_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.dimH_eq_of_localDimension_eq

/-- info: 'ErgodicTheory.Multifractal.dimH_eq_finrank_carrier_of_absolutelyContinuous' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.dimH_eq_finrank_carrier_of_absolutelyContinuous

/-- info: 'ErgodicTheory.condEntropy_comap_eq_integral_log_abs_det' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.condEntropy_comap_eq_integral_log_abs_det

/-- info: 'ErgodicTheory.ksEntropyPartition_eq_integral_log_abs_det' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropyPartition_eq_integral_log_abs_det

/-- info: 'ErgodicTheory.pesin_formula_expanding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_formula_expanding

/-- info: 'ErgodicTheory.condEntropy_comap_eq_integral_log_abs_det_of_piecewise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.condEntropy_comap_eq_integral_log_abs_det_of_piecewise

/-- info: 'ErgodicTheory.condEntropy_eq_of_le_of_le_eventuallyMeasurableSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.condEntropy_eq_of_le_of_le_eventuallyMeasurableSpace

/-- info: 'ErgodicTheory.condEntropy_strictFuture_eq_comap_of_generatingMod0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.condEntropy_strictFuture_eq_comap_of_generatingMod0

/-- info: 'ErgodicTheory.ksEntropy_eq_integral_log_abs_det' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_eq_integral_log_abs_det

/-- info: 'ErgodicTheory.log_le_exponents_of_expanding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.log_le_exponents_of_expanding

/-- info: 'ErgodicTheory.Examples.Rokhlin.isGeneratingMod0_of_semiconj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.isGeneratingMod0_of_semiconj

/-- info: 'ErgodicTheory.Examples.Rokhlin.ergodic_doublingInterval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.ergodic_doublingInterval

/-- info: 'ErgodicTheory.Examples.Rokhlin.isPiecewiseDiffPartition_doublingInterval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.isPiecewiseDiffPartition_doublingInterval

/-- info: 'ErgodicTheory.Examples.Rokhlin.isGeneratingMod0_doublingInterval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.isGeneratingMod0_doublingInterval

/-- info: 'ErgodicTheory.Examples.Rokhlin.pesin_formula_doublingInterval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.pesin_formula_doublingInterval

/-- info: 'ErgodicTheory.Examples.Rokhlin.ksEntropy_doublingInterval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.ksEntropy_doublingInterval

/-- info: 'ErgodicTheory.sumPosExp_eq_sumAllExp_of_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sumPosExp_eq_sumAllExp_of_nonneg

/-- info: 'ErgodicTheory.strictFuture_le_comap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.strictFuture_le_comap

/-- info: 'ErgodicTheory.integral_log_abs_det_le_ksEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.integral_log_abs_det_le_ksEntropy

/-- info: 'ErgodicTheory.sumPosExp_le_ksEntropy_of_SRB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sumPosExp_le_ksEntropy_of_SRB

/-- info: 'ErgodicTheory.pesin_entropy_formula_spectral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula_spectral

/-- info: 'ErgodicTheory.pesin_entropy_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula

/-- info: 'ErgodicTheory.sumPosExp_eq_sum_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sumPosExp_eq_sum_max

/-- info: 'ErgodicTheory.ae_tendsto_sum_posLog_singularValues' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ae_tendsto_sum_posLog_singularValues

/-- info: 'ErgodicTheory.ae_unstableJacobianGrowthRate_eq_sumPosExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ae_unstableJacobianGrowthRate_eq_sumPosExp

/-- info: 'ErgodicTheory.integral_unstableJacobianGrowthRate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.integral_unstableJacobianGrowthRate

/-- info: 'ErgodicTheory.unstableJacobianRate_unstableJacobianGrowthRate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.unstableJacobianRate_unstableJacobianGrowthRate

/-- info: 'ErgodicTheory.pesin_entropy_formula_unstableJacobianGrowthRate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula_unstableJacobianGrowthRate

/-- info: 'ErgodicTheory.pesin_entropy_formula_unstableJacobianGrowthRate_of_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula_unstableJacobianGrowthRate_of_ae_eq

/-- info: 'ErgodicTheory.pesin_entropy_formula_of_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula_of_ae_eq

/-- info: 'ErgodicTheory.sumPosExp_le_ksEntropy_of_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sumPosExp_le_ksEntropy_of_ae_eq

/-- info: 'ErgodicTheory.Examples.Rokhlin.pesin_identity_doublingMap_perPartition' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.pesin_identity_doublingMap_perPartition

/-- info: 'ErgodicTheory.Examples.Rokhlin.borel_le_generateFrom_dyadicArcs' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.borel_le_generateFrom_dyadicArcs

/-- info: 'ErgodicTheory.Examples.Rokhlin.binPartition_isGenerating' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.binPartition_isGenerating

/-- info: 'ErgodicTheory.Examples.Rokhlin.ksEntropy_doublingMap_eq_log_two' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.ksEntropy_doublingMap_eq_log_two

/-- info: 'ErgodicTheory.Examples.Rokhlin.pesin_formula_doublingMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.pesin_formula_doublingMap

-- The Chebyshev map with the arcsine law: an instance of the abstract Pesin formula.

/-- info: 'ErgodicTheory.Examples.Chebyshev.map_cos_volume' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.map_cos_volume

/-- info: 'ErgodicTheory.Examples.Chebyshev.ergodic_cheb' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.ergodic_cheb

/-- info: 'ErgodicTheory.Examples.Chebyshev.sumPosExp_cheb' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.sumPosExp_cheb

/-- info: 'ErgodicTheory.Examples.Chebyshev.pesin_formula_cheb' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.pesin_formula_cheb

/-- info: 'ErgodicTheory.Examples.Chebyshev.ksEntropy_cheb' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.ksEntropy_cheb

-- Pesin's formula: the two-sided bound `∑ λᵢ ≤ h ≤ ∑ λᵢ⁺`, conditions for a nonnegative
-- spectrum, and the one-sided density condition.

/-- info: 'ErgodicTheory.sumAllExp_eq_sumPosExp_add_sumNegExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sumAllExp_eq_sumPosExp_add_sumNegExp

/-- info: 'ErgodicTheory.tendsto_log_norm_inv_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.tendsto_log_norm_inv_cocycle

/-- info: 'ErgodicTheory.exponents_bot_eq_neg_iInf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exponents_bot_eq_neg_iInf

/-- info: 'ErgodicTheory.exponents_nonneg_iff_iInf_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exponents_nonneg_iff_iInf_nonpos

/-- info: 'ErgodicTheory.exponents_nonneg_of_integral_logNorm_inv_cocycle_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exponents_nonneg_of_integral_logNorm_inv_cocycle_nonpos

/-- info: 'ErgodicTheory.exponents_nonneg_of_integral_logNorm_inv_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exponents_nonneg_of_integral_logNorm_inv_nonpos

/-- info: 'ErgodicTheory.exponents_nonneg_of_ae_norm_inv_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exponents_nonneg_of_ae_norm_inv_le_one

/-- info: 'ErgodicTheory.exponents_nonneg_iff_of_dim_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exponents_nonneg_iff_of_dim_one

/-- info: 'ErgodicTheory.integrable_log_rnDeriv_of_integrable_posLog' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.integrable_log_rnDeriv_of_integrable_posLog

/-- info: 'ErgodicTheory.integral_log_abs_det_le_ksEntropy_of_posLog' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.integral_log_abs_det_le_ksEntropy_of_posLog

/-- info: 'ErgodicTheory.sumAllExp_le_ksEntropy_of_ae_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sumAllExp_le_ksEntropy_of_ae_eq

/-- info: 'ErgodicTheory.sumAllExp_le_ksEntropy_le_sumPosExp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sumAllExp_le_ksEntropy_le_sumPosExp

/-- info: 'ErgodicTheory.pesin_entropy_formula_of_exponents_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula_of_exponents_nonpos

/-- info: 'ErgodicTheory.pesin_entropy_formula_of_sign' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula_of_sign

/-- info: 'ErgodicTheory.pesin_entropy_formula_of_iInf_logNorm_inv_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula_of_iInf_logNorm_inv_nonpos

/-- info: 'ErgodicTheory.pesin_entropy_formula_of_integral_logNorm_inv_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula_of_integral_logNorm_inv_nonpos

/-- info: 'ErgodicTheory.pesin_entropy_formula_of_noncontracting' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula_of_noncontracting

/-- info: 'ErgodicTheory.pesin_entropy_formula_one_dim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.pesin_entropy_formula_one_dim

-- The Chebyshev maps of every degree `n ≥ 2`: instances of the abstract Pesin formula.

/-- info: 'ErgodicTheory.Examples.Chebyshev.ergodic_chebN' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.ergodic_chebN

/-- info: 'ErgodicTheory.Examples.Chebyshev.integral_log_abs_chebPolyDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.integral_log_abs_chebPolyDeriv

/-- info: 'ErgodicTheory.Examples.Chebyshev.sumPosExp_chebN' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.sumPosExp_chebN

/-- info: 'ErgodicTheory.Examples.Chebyshev.pesin_formula_chebN' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.pesin_formula_chebN

/-- info: 'ErgodicTheory.Examples.Chebyshev.ksEntropy_chebN' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.ksEntropy_chebN

-- The product Chebyshev map `(x, y) ↦ (Tₘ(x), Tₙ(y))` on `ℝ²`: a two-dimensional instance.

/-- info: 'ErgodicTheory.Examples.Chebyshev.ergodic_torusMul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.ergodic_torusMul

/-- info: 'ErgodicTheory.Examples.Chebyshev.arcsineMeasure2_eq_withDensity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.arcsineMeasure2_eq_withDensity

/-- info: 'ErgodicTheory.Examples.Chebyshev.ergodic_chebProd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.ergodic_chebProd

/-- info: 'ErgodicTheory.Examples.Chebyshev.exponents_chebProd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.exponents_chebProd

/-- info: 'ErgodicTheory.Examples.Chebyshev.sumPosExp_chebProd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.sumPosExp_chebProd

/-- info: 'ErgodicTheory.Examples.Chebyshev.pesin_formula_chebProd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.pesin_formula_chebProd

/-- info: 'ErgodicTheory.Examples.Chebyshev.ksEntropy_chebProd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.ksEntropy_chebProd

/-- info: 'ErgodicTheory.Multifractal.dimH_eq_ksEntropyPartition_div_log_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.dimH_eq_ksEntropyPartition_div_log_two

/-- info: 'ErgodicTheory.Multifractal.dimH_eq_ksEntropy_div_log_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.dimH_eq_ksEntropy_div_log_two

/-- info: 'ErgodicTheory.Multifractal.integral_empiricalCellMass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.integral_empiricalCellMass_eq

/-- info: 'ErgodicTheory.Multifractal.tendsto_empiricalCellMass_ae' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.tendsto_empiricalCellMass_ae

/-- info: 'ErgodicTheory.Multifractal.tendsto_empiricalCellMass_ae_of_measurable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.tendsto_empiricalCellMass_ae_of_measurable

/-- info: 'ErgodicTheory.Multifractal.cellMassFamily_sum_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.cellMassFamily_sum_eq_one

/-- info: 'ErgodicTheory.Multifractal.not_isHeterogeneous_iff_equalMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.not_isHeterogeneous_iff_equalMeasure

/-- info: 'ErgodicTheory.Multifractal.refiningLimitConvergesSeqProp_of_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.refiningLimitConvergesSeqProp_of_uniform

/-! ### A Bernoulli suspension flow with positive entropy
(positive metric entropy and a non-uniform ergodic invariant measure for which `D_q` varies
with `q`) -/

/-- info: 'ErgodicTheory.Multifractal.suspensionFlow_bernZ_ksEntropy_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.suspensionFlow_bernZ_ksEntropy_pos

/-- info: 'ErgodicTheory.Multifractal.renyiDimFlow_bernSuspension_q_dependent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiDimFlow_bernSuspension_q_dependent

/-- info: 'ErgodicTheory.Multifractal.renyiDimMeasure_zero_ne_one_bern' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiDimMeasure_zero_ne_one_bern

/-- info: 'ErgodicTheory.Multifractal.renyiDimFlow_bernSuspension_zero_ne_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiDimFlow_bernSuspension_zero_ne_one

/-- info: 'ErgodicTheory.Multifractal.dimH_bern_eq_Hnu_div_log_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.dimH_bern_eq_Hnu_div_log_two

/-- info: 'ErgodicTheory.Multifractal.hasFlowExponent_of_tendsto_finiteTimeFlowExponent' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.hasFlowExponent_of_tendsto_finiteTimeFlowExponent

/-- info: 'ErgodicTheory.Multifractal.isHeterogeneous_bernSuspensionCoordPartition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.isHeterogeneous_bernSuspensionCoordPartition

/-- info: 'ErgodicTheory.Multifractal.measurePreserving_suspensionBaseProj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.measurePreserving_suspensionBaseProj

/-- info: 'ErgodicTheory.Multifractal.ergodic_shiftMap_bern' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ergodic_shiftMap_bern

/-- info: 'ErgodicTheory.Multifractal.ksEntropy_bern_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ksEntropy_bern_eq

/-! ### ergodicity of the constant-roof Bernoulli suspension flow
(the full `ℝ`-flow is ergodic iff the base shift is; its time-`1` map is NOT ergodic) -/

/-- info: 'ErgodicTheory.Multifractal.ergodic_bernSuspensionFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ergodic_bernSuspensionFlow

/-- info: 'ErgodicTheory.Multifractal.not_ergodic_bernSuspensionFlow_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.not_ergodic_bernSuspensionFlow_one

/-- info: 'ErgodicTheory.Multifractal.suspensionMeasure_eq_bernZ_base_of_flowInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.suspensionMeasure_eq_bernZ_base_of_flowInvariant

/-- info: 'ErgodicTheory.Multifractal.suspensionMeasure_sectionHalf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.suspensionMeasure_sectionHalf

/-! ### Ergodicity of the two-sided Bernoulli shift and of the suspension flow -/

/-- info: 'ErgodicTheory.Multifractal.ergodic_biShiftEquiv_bernZ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ergodic_biShiftEquiv_bernZ

/-- info: 'ErgodicTheory.Multifractal.isErgodic_bernSuspensionFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.isErgodic_bernSuspensionFlow

/-! ### Kolmogorov–Sinai generator theorem for invertible maps
The two-sided generating Bernoulli partition, the system entropy `ksEntropy(bernZ) = Hnu`, and
`StandardBorelSpace` for the constant-roof suspension. -/

/-- info: 'ErgodicTheory.Entropy.ksEntropy_eq_ksEntropyPartition_of_isGeneratingTwoSided' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.ksEntropy_eq_ksEntropyPartition_of_isGeneratingTwoSided

/-- info: 'ErgodicTheory.Multifractal.coordPartitionZFin_isGeneratingTwoSided' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.coordPartitionZFin_isGeneratingTwoSided

/-- info: 'ErgodicTheory.Multifractal.ksEntropy_biShiftEquiv_bernZ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ksEntropy_biShiftEquiv_bernZ_eq

/-- info: 'ErgodicTheory.standardBorelSpace_suspensionSpace_const_roof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.standardBorelSpace_suspensionSpace_const_roof

/-- info: 'ErgodicTheory.Multifractal.instStandardBorelSpace_suspensionSpace_bern' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.instStandardBorelSpace_suspensionSpace_bern

/-! ### Product entropy `h(T×id)=h(T)` (Walters Thm 4.23); the time-`1` map of the constant-roof
Bernoulli suspension has metric entropy `Hnu`. -/

/-- info: 'ErgodicTheory.Entropy.ksEntropy_prod_id_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.ksEntropy_prod_id_eq

/-- info: 'ErgodicTheory.Multifractal.ksEntropy_bernSuspensionFlow_one_eq_Hnu' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ksEntropy_bernSuspensionFlow_one_eq_Hnu

/-- info: 'ErgodicTheory.Multifractal.bernSuspensionFlow_ksEntropy_eq_Hnu' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.bernSuspensionFlow_ksEntropy_eq_Hnu

/-! ### The conditional fibre entropy of the constant-roof Bernoulli suspension vanishes
(`condKsEntropy(time-1 | base factor) = 0`): the conditional chain rule, the conditional vanishing
`h(T×id | fst) = 0`, and conjugacy invariance of the conditional KS entropy. -/

/-- info: 'ErgodicTheory.Multifractal.condKsEntropy_bernSuspensionFlow_one_baseProj_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.condKsEntropy_bernSuspensionFlow_one_baseProj_eq_zero

/-- info: 'ErgodicTheory.Entropy.condKsEntropy_prod_id_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.condKsEntropy_prod_id_eq_zero

/-- info: 'ErgodicTheory.Entropy.condEntropyGivenPartitionCond_eq_condEntropy_sup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.condEntropyGivenPartitionCond_eq_condEntropy_sup

/-- info: 'ErgodicTheory.Entropy.condKsEntropy_congr_of_conjugacy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.condKsEntropy_congr_of_conjugacy

/-! ### finite-dimensional operator entropy (foundations)
`DensityMatrix` / `vonNeumannEntropy`, the partial trace as a positive trace-preserving map,
the Kronecker spectrum, and the scalar Klein inequality. -/

/-- info: 'OperatorEntropy.vonNeumannEntropy_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_nonneg

/-- info: 'OperatorEntropy.trace_partialTraceRight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.trace_partialTraceRight

/-- info: 'OperatorEntropy.PosSemidef.partialTraceRight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.PosSemidef.partialTraceRight

/-- info: 'OperatorEntropy.eigenvalues_kronecker_multiset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.eigenvalues_kronecker_multiset

/-- info: 'OperatorEntropy.klein_scalar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.klein_scalar

/-! Additivity and subadditivity of the von Neumann entropy, and the Kronecker product and
partial traces of density matrices. -/

/-- info: 'OperatorEntropy.DensityMatrix.kron' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.DensityMatrix.kron

/-- info: 'OperatorEntropy.DensityMatrix.partialTraceRight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.DensityMatrix.partialTraceRight

/-- info: 'OperatorEntropy.vonNeumannEntropy_additive_kronecker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_additive_kronecker

/-- info: 'OperatorEntropy.vonNeumannEntropy_subadditive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_subadditive

/-! Partial traces over the left factor (counterparts of the right-hand versions). -/

/-- info: 'OperatorEntropy.trace_partialTraceLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.trace_partialTraceLeft

/-- info: 'OperatorEntropy.PosSemidef.partialTraceLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.PosSemidef.partialTraceLeft

/-- info: 'OperatorEntropy.DensityMatrix.partialTraceLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.DensityMatrix.partialTraceLeft

/-! ### ALF quantum dynamical entropy (construction)
Diagonal von Neumann entropy bridge, the partition-of-unity telescoping, the correlation
density matrix, and the `alfDynamicalEntropy` itself. -/

/-- info: 'OperatorEntropy.vonNeumannEntropy_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_diagonal

/-- info: 'OperatorEntropy.AlickiFannes.sum_refine_conjTranspose_mul_refine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.sum_refine_conjTranspose_mul_refine

/-- info: 'OperatorEntropy.AlickiFannes.corrMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.corrMatrix

/-- info: 'OperatorEntropy.AlickiFannes.alfDynamicalEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.alfDynamicalEntropy

/-! ### ALF entropy over projection partitions of a permutation system
The quantum dynamical entropy over projection partitions of the diagonal subalgebra equals the
Kolmogorov–Sinai entropy of the corresponding measure-preserving permutation. -/

/-- info: 'ErgodicTheory.Quantum.alfEntropyPartition_eq_ksEntropyPartition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.alfEntropyPartition_eq_ksEntropyPartition

/-- info: 'ErgodicTheory.Quantum.alfDynamicalEntropyAbelian_eq_ksEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.alfDynamicalEntropyAbelian_eq_ksEntropy

/-- info: 'ErgodicTheory.Quantum.ksEntropy_perm_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ksEntropy_perm_eq_zero

/-- info: 'ErgodicTheory.Quantum.ksEntropy_le_alfDynamicalEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ksEntropy_le_alfDynamicalEntropy

-- The identity at fixed resolution behind it (positive for finite `n`, whereas the rate
-- equality is `0 = 0` for a permutation of a finite set).
/-- info: 'ErgodicTheory.Quantum.vonNeumannEntropy_corrMatrix_eq_ksEntropySeq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.vonNeumannEntropy_corrMatrix_eq_ksEntropySeq

/-! ### Umegaki relative entropy
Klein's inequality (nonnegativity), vanishing on the diagonal, unitary invariance, and the
no-section corollary for relative-entropy monotone maps. -/

/-- info: 'OperatorEntropy.relEntropy_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_nonneg

/-- info: 'OperatorEntropy.relEntropy_self_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_self_eq_zero

/-- info: 'OperatorEntropy.relEntropy_conj_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_conj_invariant

/-- info: 'OperatorEntropy.relEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy

/-- info: 'OperatorEntropy.relEntropyReal_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropyReal_nonneg

/-- info: 'OperatorEntropy.relEntropy_eq_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_eq_top_iff

/-- info: 'OperatorEntropy.relEntropy_eq_traceLog' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_eq_traceLog

/-- info: 'OperatorEntropy.DensityMatrix.SupportLE.kraus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.DensityMatrix.SupportLE.kraus

/-- info: 'OperatorEntropy.no_monotone_section_of_strict_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_monotone_section_of_strict_drop

/-- info: 'OperatorEntropy.petz_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_recovery

/-- info: 'OperatorEntropy.petz_recovery_of_posDef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_recovery_of_posDef

/-- info: 'OperatorEntropy.petz_recovery_iff_supportLE_and_relEntropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_recovery_iff_supportLE_and_relEntropy_eq

/-- info: 'OperatorEntropy.DensityMatrix.supportLE_of_petz_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.DensityMatrix.supportLE_of_petz_eq

/-- info: 'OperatorEntropy.Lieb.operatorConvexOn_neg_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.operatorConvexOn_neg_log

/-- info: 'OperatorEntropy.relEntropy_additive_kronecker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_additive_kronecker

/-- info: 'OperatorEntropy.relEntropy_ancilla_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_ancilla_invariant

/-- info: 'OperatorEntropy.relEntropy_embed_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_embed_invariant

/-- info: 'OperatorEntropy.stinespring_relEntropy_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.stinespring_relEntropy_monotone

/-- info: 'OperatorEntropy.relEntropy_eq_traceLog' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_eq_traceLog

/-- info: 'OperatorEntropy.KrausChannel.adj_hsAdjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.KrausChannel.adj_hsAdjoint

/-- info: 'OperatorEntropy.Lieb.exists_unitary_firstBlockCol' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.exists_unitary_firstBlockCol

/-- info: 'OperatorEntropy.Lieb.hpj_affine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.hpj_affine

/-- info: 'OperatorEntropy.Lieb.hpj_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.hpj_isometry

/-- info: 'OperatorEntropy.Lieb.operatorPerspective_jointly_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.operatorPerspective_jointly_convex

/-- info: 'OperatorEntropy.Lieb.relEntropyMat_jointly_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.relEntropyMat_jointly_convex

/-- info: 'OperatorEntropy.relEntropy_mix_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_mix_le

/-- info: 'OperatorEntropy.relEntropyReal_mix_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropyReal_mix_le

/-- info: 'OperatorEntropy.relEntropyMat_mix_le_of_posDef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropyMat_mix_le_of_posDef

/-- info: 'OperatorEntropy.Lieb.relEntropyMonotone_partialTrace_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.relEntropyMonotone_partialTrace_faithful

/-- info: 'OperatorEntropy.Lieb.twirl_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.twirl_sum

/-- info: 'OperatorEntropy.Lieb.relEntropyMonotone_partialTrace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.relEntropyMonotone_partialTrace

/-- info: 'OperatorEntropy.cfc_isometry_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.cfc_isometry_conj

/-- info: 'OperatorEntropy.relEntropy_isometryConj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_isometryConj

/-- info: 'OperatorEntropy.tendsto_trace_mul_cfc_log_regularize' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.tendsto_trace_mul_cfc_log_regularize

/-- info: 'OperatorEntropy.relEntropy_partialTraceRight_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_partialTraceRight_le

/-- info: 'OperatorEntropy.KrausChannel.relEntropy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.KrausChannel.relEntropy_le

/-- info: 'OperatorEntropy.KrausChannel.isRelEntropyMonotone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.KrausChannel.isRelEntropyMonotone

/-- info: 'OperatorEntropy.relEntropy_kron_ancilla' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_kron_ancilla

/-- info: 'OperatorEntropy.relEntropy_stinespring_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_stinespring_le

/-- info: 'OperatorEntropy.KrausChannel.no_recovery_of_strict_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.KrausChannel.no_recovery_of_strict_drop

/-- info: 'OperatorEntropy.KrausChannel.relEntropy_eq_of_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.KrausChannel.relEntropy_eq_of_recovery

/-- info: 'OperatorEntropy.petzChannel_toMat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petzChannel_toMat

/-- info: 'OperatorEntropy.petz_recovery_imp_relEntropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_recovery_imp_relEntropy_eq

/-- info: 'OperatorEntropy.monotonicity_relEntropy_under_stinespring' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.monotonicity_relEntropy_under_stinespring

/-- info: 'OperatorEntropy.no_section_of_strict_relEntropy_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_section_of_strict_relEntropy_drop

/-- info: 'OperatorEntropy.no_stinespring_section_of_strict_relEntropy_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_stinespring_section_of_strict_relEntropy_drop

/-- info: 'OperatorEntropy.no_stinespring_section_of_relEntropy_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_stinespring_section_of_relEntropy_lt

/-- info: 'OperatorEntropy.relEntropyReal_eq_of_monotone_section' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropyReal_eq_of_monotone_section

/-- info: 'OperatorEntropy.Lieb.petz_equality_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.petz_equality_recovery

/-- info: 'OperatorEntropy.Lieb.petz_equality_recovery_general' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.petz_equality_recovery_general

/-- info: 'OperatorEntropy.petz_recovery_iff_of_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_recovery_iff_of_faithful

/-- info: 'OperatorEntropy.relEntropyReal_mix_eq_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropyReal_mix_eq_of_eq

/-- info: 'OperatorEntropy.petz_equality_recovery_of_faithful_ref' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_equality_recovery_of_faithful_ref

/-- info: 'OperatorEntropy.petz_recovery_iff_of_faithful_ref' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_recovery_iff_of_faithful_ref

/-- info: 'OperatorEntropy.petz_equality_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_equality_recovery

/-- info: 'OperatorEntropy.relEntropy_eq_of_petz_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_eq_of_petz_recovery

/-- info: 'OperatorEntropy.petz_recovery_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_recovery_iff

/-- info: 'OperatorEntropy.KrausChannel.petz_compress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.KrausChannel.petz_compress

/-- info: 'OperatorEntropy.KrausChannel.suppProj_mul_K_suppIso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.KrausChannel.suppProj_mul_K_suppIso

/-- info: 'OperatorEntropy.KrausChannel.compress_toDM_posDef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.KrausChannel.compress_toDM_posDef

/-- info: 'OperatorEntropy.DensityMatrix.eq_compress_of_ker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.DensityMatrix.eq_compress_of_ker

/-- info: 'OperatorEntropy.cfc_blk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.cfc_blk

/-- info: 'OperatorEntropy.relEntropyMat_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropyMat_smul

/-- info: 'OperatorEntropy.petz_eq_conjSqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_eq_conjSqrt

/-- info: 'OperatorEntropy.Lieb.intertwinesIt_imp_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.intertwinesIt_imp_recovery

/-- info: 'OperatorEntropy.Lieb.partialTrace_equality_imp_intertwinesIt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.Lieb.partialTrace_equality_imp_intertwinesIt

/-! ### Kraus form of the partial traces; vanishing of the ALF entropy in finite dimension
The block-inclusion Kraus form of the partial traces; the bound `S ≤ log rank` and strict
positivity for non-idempotent states; the rank bound for the ALF correlation matrix via its Gram
factorisation; the vanishing of the ALF entropy rate in finite dimension and its consequences for
permutation systems; convergence of the rate for projection partitions; and the counterexample to
subadditivity of the ALF entropy sequence. -/

/-- info: 'OperatorEntropy.partialTraceRight_eq_kraus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.partialTraceRight_eq_kraus

/-- info: 'OperatorEntropy.partialTraceLeft_eq_kraus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.partialTraceLeft_eq_kraus

/-- info: 'OperatorEntropy.sum_conjTranspose_mul_krausInclusionRight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.sum_conjTranspose_mul_krausInclusionRight

/-- info: 'OperatorEntropy.krausInclusionRight_mul_conjTranspose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.krausInclusionRight_mul_conjTranspose

/-- info: 'OperatorEntropy.krausInclusionLeft_mul_conjTranspose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.krausInclusionLeft_mul_conjTranspose

/-- info: 'OperatorEntropy.sum_conjTranspose_mul_krausInclusionLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.sum_conjTranspose_mul_krausInclusionLeft

/-- info: 'OperatorEntropy.vonNeumannEntropy_le_log_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_le_log_rank

/-- info: 'OperatorEntropy.vonNeumannEntropy_le_log_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_le_log_card

/-- info: 'OperatorEntropy.vonNeumannEntropy_pos_of_sq_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_pos_of_sq_ne

/-- info: 'OperatorEntropy.AlickiFannes.corrVal_eq_conjTranspose_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.corrVal_eq_conjTranspose_mul_self

/-- info: 'OperatorEntropy.AlickiFannes.rank_corrVal_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.rank_corrVal_le

/-- info: 'OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_le_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_le_log

/-- info: 'OperatorEntropy.AlickiFannes.alfEntropyPartition_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.alfEntropyPartition_eq_zero

/-- info: 'OperatorEntropy.AlickiFannes.isBoundedUnder_alfEntropySeq_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.isBoundedUnder_alfEntropySeq_div

/-- info: 'OperatorEntropy.AlickiFannes.alfEntropyRateInf_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.alfEntropyRateInf_eq_zero

/-- info: 'OperatorEntropy.AlickiFannes.alfEntropyPartition_eq_rateInf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.alfEntropyPartition_eq_rateInf

/-- info: 'OperatorEntropy.AlickiFannes.alfEntropyRateInf_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.alfEntropyRateInf_nonneg

/-- info: 'OperatorEntropy.AlickiFannes.tendsto_alfEntropySeq_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.tendsto_alfEntropySeq_div

/-- info: 'OperatorEntropy.AlickiFannes.alfDynamicalEntropy_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.alfDynamicalEntropy_eq_zero

/-- info: 'ErgodicTheory.Quantum.alfDynamicalEntropyAbelianFull_eq_ksEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.alfDynamicalEntropyAbelianFull_eq_ksEntropy

/-- info: 'ErgodicTheory.Quantum.alfDynamicalEntropyAbelian_le_full' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.alfDynamicalEntropyAbelian_le_full

/-- info: 'ErgodicTheory.Quantum.ksEntropy_eq_alfDynamicalEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ksEntropy_eq_alfDynamicalEntropy

/-- info: 'ErgodicTheory.Quantum.ksEntropy_eq_alfDynamicalEntropySimple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ksEntropy_eq_alfDynamicalEntropySimple

/-- info: 'ErgodicTheory.Quantum.alfDynamicalEntropyClassical_le_ksEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.alfDynamicalEntropyClassical_le_ksEntropy

/-- info: 'ErgodicTheory.Quantum.ksEntropy_eq_alfDynamicalEntropyClassical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ksEntropy_eq_alfDynamicalEntropyClassical

/-- info: 'ErgodicTheory.Examples.Rokhlin.alfDynamicalEntropyClassical_doublingInterval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Rokhlin.alfDynamicalEntropyClassical_doublingInterval

/-- info: 'ErgodicTheory.Quantum.alfDynamicalEntropySimple_eq_alfDynamicalEntropyClassical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.alfDynamicalEntropySimple_eq_alfDynamicalEntropyClassical

/-- info: 'ErgodicTheory.Quantum.ClassicalOperationalPartition.alfEntropyRate_coe_le_ksEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ClassicalOperationalPartition.alfEntropyRate_coe_le_ksEntropy

/-- info: 'ErgodicTheory.Quantum.ClassicalOperationalPartition.vonNeumannEntropy_corrMatrix_orbit_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ClassicalOperationalPartition.vonNeumannEntropy_corrMatrix_orbit_le

/-- info: 'ErgodicTheory.Quantum.ClassicalOperationalPartition.vonNeumannEntropy_corrMatrix_orbit_le_ksEntropySeq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ClassicalOperationalPartition.vonNeumannEntropy_corrMatrix_orbit_le_ksEntropySeq

/-- info: 'OperatorEntropy.vonNeumannEntropy_le_mixture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_le_mixture

/-- info: 'OperatorEntropy.vonNeumannEntropy_le_mixture_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_le_mixture_of_le

/-- info: 'OperatorEntropy.vonNeumannEntropy_le_of_re_quadForm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_le_of_re_quadForm

/-- info: 'OperatorEntropy.vonNeumannEntropy_le_sum_negMulLog_diag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_le_sum_negMulLog_diag

/-- info: 'OperatorEntropy.vonNeumannEntropy_eq_of_gram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_eq_of_gram

/-- info: 'ErgodicTheory.Quantum.ClassicalOperationalPartition.corrMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ClassicalOperationalPartition.corrMatrix

/-- info: 'ErgodicTheory.Quantum.ClassicalOperationalPartition.vonNeumannEntropy_corrMatrix_refine_ofMeasurePartition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ClassicalOperationalPartition.vonNeumannEntropy_corrMatrix_refine_ofMeasurePartition

/-- info: 'ErgodicTheory.Quantum.ClassicalOperationalPartition.alfEntropyRate_ofMeasurePartition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ClassicalOperationalPartition.alfEntropyRate_ofMeasurePartition

/-- info: 'ErgodicTheory.Quantum.ClassicalOperationalPartition.vonNeumannEntropy_corrMatrix_le_entropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ClassicalOperationalPartition.vonNeumannEntropy_corrMatrix_le_entropy

/-- info: 'ErgodicTheory.Quantum.ClassicalOperationalPartition.alfEntropyRate_le_ksEntropyPartition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ClassicalOperationalPartition.alfEntropyRate_le_ksEntropyPartition

/-- info: 'ErgodicTheory.Quantum.ClassicalOperationalPartition.alfEntropyRate_le_ksEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ClassicalOperationalPartition.alfEntropyRate_le_ksEntropy

/-- info: 'ErgodicTheory.Quantum.ksEntropy_le_alfDynamicalEntropyClassical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ksEntropy_le_alfDynamicalEntropyClassical

/-- info: 'ErgodicTheory.Quantum.ksEntropy_le_alfDynamicalEntropySimple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ksEntropy_le_alfDynamicalEntropySimple

/-- info: 'ErgodicTheory.Quantum.ksEntropy_perm_eq_alfDynamicalEntropy_adPerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.ksEntropy_perm_eq_alfDynamicalEntropy_adPerm

/-- info: 'ErgodicTheory.Quantum.tendsto_alfEntropyPartition_abelian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.tendsto_alfEntropyPartition_abelian

/-- info: 'ErgodicTheory.Quantum.subadditive_vonNeumannEntropy_corrMatrix_abelian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Quantum.subadditive_vonNeumannEntropy_corrMatrix_abelian

/-- info: 'OperatorEntropy.AlickiFannes.not_subadditive_alf_entropySeq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.not_subadditive_alf_entropySeq

-- The cat-map suspension flow carries the derivative cocycle of the base: the four main results
-- of `ErgodicTheory.Examples.CatMap.Suspension.Flow`.

/-- info: 'ErgodicTheory.CatMapToral.catSuspension_ae_hasFlowExponent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catSuspension_ae_hasFlowExponent

/-- info: 'ErgodicTheory.CatMapToral.catSuspension_ae_hasFlowExponent_flowOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catSuspension_ae_hasFlowExponent_flowOrbit

/-- info: 'ErgodicTheory.CatMapToral.catSuspensionFlow_ownExponent_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catSuspensionFlow_ownExponent_pos

/-- info: 'ErgodicTheory.CatMapToral.catSuspension_flowExponent_eq_base_div_roof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catSuspension_flowExponent_eq_base_div_roof

-- Livšic cohomological rigidity: the abstract equivalence and its supporting steps.

/-- info: 'ErgodicTheory.isHolderCoboundary_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isHolderCoboundary_iff

/-- info: 'ErgodicTheory.exists_holderCoboundary_of_denseOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exists_holderCoboundary_of_denseOrbit

/-- info: 'ErgodicTheory.exists_holderWith_extension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exists_holderWith_extension

/-- info: 'ErgodicTheory.IsCoboundary.hasVanishingPeriodicSums' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.IsCoboundary.hasVanishingPeriodicSums

/-- info: 'ErgodicTheory.not_isCoboundary_of_periodicSum_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.not_isCoboundary_of_periodicSum_ne_zero

-- Full-shift instance: the closing property, the dense orbit, and the rigidity statements.

/-- info: 'ErgodicTheory.Livsic.expClosing_shiftMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.expClosing_shiftMap

/-- info: 'ErgodicTheory.Livsic.exists_denseRange_shiftMap_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.exists_denseRange_shiftMap_orbit

/-- info: 'ErgodicTheory.Livsic.hasVanishingPeriodicSums_of_continuous_coboundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.hasVanishingPeriodicSums_of_continuous_coboundary

/-- info: 'ErgodicTheory.Livsic.hasVanishingPeriodicSums_of_bounded_aeCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.hasVanishingPeriodicSums_of_bounded_aeCoboundary

-- The Livšic equivalence for the full shift, its `Fin m` form, and corollaries.

/-- info: 'ErgodicTheory.Livsic.livsic_fullShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.livsic_fullShift

/-- info: 'ErgodicTheory.Livsic.livsic_fullShift_fin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.livsic_fullShift_fin

/-- info: 'ErgodicTheory.Livsic.phi_not_isCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.phi_not_isCoboundary

/-- info: 'ErgodicTheory.Livsic.phi_not_isHolderCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.phi_not_isHolderCoboundary

/-- info: 'ErgodicTheory.Livsic.psi_isHolderCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.psi_isHolderCoboundary

/-- info: 'ErgodicTheory.Livsic.psi_hasVanishingPeriodicSums' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.psi_hasVanishingPeriodicSums

/-- info: 'ErgodicTheory.Livsic.psi_isHolderCoboundary_via_livsic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.psi_isHolderCoboundary_via_livsic

/-- info: 'ErgodicTheory.Livsic.isOpenPosMeasure_bern' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.isOpenPosMeasure_bern

/-- info: 'ErgodicTheory.Livsic.isHolderCoboundary_of_continuous_aeCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.isHolderCoboundary_of_continuous_aeCoboundary

/-- info: 'ErgodicTheory.Livsic.isHolderCoboundary_of_bounded_aeCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.isHolderCoboundary_of_bounded_aeCoboundary

/-! ### The flow exponent as a function `SuspensionSpace → ℝ` -/

-- Signed-step closure + `Quotient.lift` descent of the special-flow exponent: the
-- cover-cocycle positivity, signed-step uniqueness, the descended `flowExponentAt`, its readoff and
-- a.e. identification, and the three cat-suspension instantiations.

/-- info: 'ErgodicTheory.coverCocycle_norm_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.coverCocycle_norm_pos

/-- info: 'ErgodicTheory.tendsto_exponent_iff_of_orbitRel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.tendsto_exponent_iff_of_orbitRel

/-- info: 'ErgodicTheory.flowExponentAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.flowExponentAt

/-- info: 'ErgodicTheory.flowExponentAt_eq_of_hasFlowExponent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.flowExponentAt_eq_of_hasFlowExponent

/-- info: 'ErgodicTheory.ae_flowExponentAt_eq_base_div_roof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ae_flowExponentAt_eq_base_div_roof

/-- info: 'ErgodicTheory.CatMapToral.catSuspension_flowExponentAt_eq_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catSuspension_flowExponentAt_eq_log

/-- info: 'ErgodicTheory.CatMapToral.catSuspension_flowExponentAt_eq_base_div_roof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catSuspension_flowExponentAt_eq_base_div_roof

/-- info: 'ErgodicTheory.CatMapToral.catSuspension_flowExponentAt_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catSuspension_flowExponentAt_pos

/-! ### Livšic theorem for the two-sided shift, SFTs and the cat map; the doubling map -/

-- The smooth expanding doubling map: a generic ergodic dense orbit, the closing property by
-- rounding, the equivalence, and examples for the obstruction and its positive part.

/-- info: 'ErgodicTheory.ergodic_exists_denseRange_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ergodic_exists_denseRange_iterate

/-- info: 'ErgodicTheory.expClosing_doublingMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.expClosing_doublingMap

/-- info: 'ErgodicTheory.livsic_doublingMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_doublingMap

/-- info: 'ErgodicTheory.doublingMap_periodic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.doublingMap_periodic_iff

/-- info: 'ErgodicTheory.const_one_not_isCoboundary_doublingMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.const_one_not_isCoboundary_doublingMap

/-- info: 'ErgodicTheory.norm_coboundary_isHolderCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.norm_coboundary_isHolderCoboundary

-- One-sided subshifts of finite type: the closing property with `δ = 1/2`, the conditional
-- equivalence, the dense orbit through a safe symbol, and the golden-mean instance.

/-- info: 'ErgodicTheory.expClosing_sftShiftMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.expClosing_sftShiftMap

/-- info: 'ErgodicTheory.livsic_sft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_sft

/-- info: 'ErgodicTheory.exists_denseRange_sftShiftMap_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exists_denseRange_sftShiftMap_orbit

/-- info: 'ErgodicTheory.livsic_goldenMean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_goldenMean

-- `goldenMean_proper` is a decidable non-membership fact, so it needs only `[propext]` (a strict
-- subset of the standard axioms).
/-- info: 'ErgodicTheory.goldenMean_proper' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.goldenMean_proper

-- Two-sided full shift: the closing property in the min regime, the bilateral dense orbit,
-- the equivalence, and the rigidity corollaries for fully supported measures.

/-- info: 'ErgodicTheory.expClosing_biShiftMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.expClosing_biShiftMap

/-- info: 'ErgodicTheory.exists_denseRange_biShiftMap_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exists_denseRange_biShiftMap_orbit

/-- info: 'ErgodicTheory.livsic_biShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_biShift

/-- info: 'ErgodicTheory.livsic_biShift_fin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_biShift_fin

/-- info: 'ErgodicTheory.isOpenPosMeasure_bernZ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isOpenPosMeasure_bernZ

/-- info: 'ErgodicTheory.isHolderCoboundary_of_continuous_aeCoboundary_biShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isHolderCoboundary_of_continuous_aeCoboundary_biShift

/-- info: 'ErgodicTheory.isHolderCoboundary_of_bounded_aeCoboundary_biShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isHolderCoboundary_of_bounded_aeCoboundary_biShift

-- Cat-map instance: the summed exponential closing property, the Livšic equivalence, and the
-- obstruction for a constant observable, for Arnold's cat map on `T²`.

/-- info: 'ErgodicTheory.CatMapToral.expClosing_catTorus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.expClosing_catTorus

/-- info: 'ErgodicTheory.CatMapToral.livsic_catTorus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.livsic_catTorus

/-- info: 'ErgodicTheory.CatMapToral.const_one_not_isCoboundary_catTorus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.const_one_not_isCoboundary_catTorus

/-! ### Livšic theory for flows: periodic-orbit obstruction for suspension flows -/

-- The regularity-free flow coboundary and its generic periodic-orbit obstruction.

/-- info: 'ErgodicTheory.not_isFlowCoboundary_of_periodicOrbitIntegral_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.not_isFlowCoboundary_of_periodicOrbitIntegral_ne_zero

-- Suspension flows: the return to the cross-section, the induced base coboundary, and both
-- obstructions (induced periodic sums and closed-orbit integrals), with the identity relating them.

/-- info: 'ErgodicTheory.suspensionFlowMap_roof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.suspensionFlowMap_roof

/-- info: 'ErgodicTheory.inducedBaseCocycle_isCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.inducedBaseCocycle_isCoboundary

/-- info: 'ErgodicTheory.not_isFlowCoboundary_of_inducedPeriodicSum_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.not_isFlowCoboundary_of_inducedPeriodicSum_ne_zero

/-- info: 'ErgodicTheory.suspensionFlow_orbit_periodic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.suspensionFlow_orbit_periodic

/-- info: 'ErgodicTheory.not_isFlowCoboundary_suspensionFlowMap_of_periodicOrbitIntegral_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.not_isFlowCoboundary_suspensionFlowMap_of_periodicOrbitIntegral_ne_zero

/-- info: 'ErgodicTheory.suspension_periodicOrbitIntegral_eq_birkhoffSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.suspension_periodicOrbitIntegral_eq_birkhoffSum

/-- info: 'ErgodicTheory.not_isFlowCoboundary_suspensionFlow_of_inducedPeriodicSum_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.not_isFlowCoboundary_suspensionFlow_of_inducedPeriodicSum_ne_zero

/-- info: 'ErgodicTheory.not_isFlowCoboundary_suspensionFlow_of_periodicOrbitIntegral_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.not_isFlowCoboundary_suspensionFlow_of_periodicOrbitIntegral_ne_zero

-- The identity for one lap, used for the relation between the two obstructions.

/-- info: 'ErgodicTheory.suspensionCoboundary_lap_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.suspensionCoboundary_lap_integral

-- The zero observable is a flow coboundary, and the constant `1` is not a flow coboundary of the
-- cat-map suspension flow.

/-- info: 'ErgodicTheory.isFlowCoboundary_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isFlowCoboundary_zero

/-- info: 'ErgodicTheory.CatMapToral.const_one_not_isFlowCoboundary_catSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.const_one_not_isFlowCoboundary_catSuspension
/-! ### time-1 ergodicity (irrational constant roof) + suspension entropy descent -/

-- Ergodicity of the time-1 map: strong mixing of the two-sided Bernoulli shift and the vanishing
-- criterion for eigenfunctions used in the Fourier/Parseval argument on fibres, the twisted
-- eigenfunction relations, Parseval on each fibre and the resulting dichotomy, ergodicity of the
-- time-1 map for a constant roof, and the Bernoulli instance with the example `r := √2`.

/-- info: 'ErgodicTheory.Multifractal.tendsto_measureReal_inter_preimage_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.tendsto_measureReal_inter_preimage_iterate

/-- info: 'ErgodicTheory.eigenfunction_ae_zero_of_mixing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.eigenfunction_ae_zero_of_mixing

/-- info: 'ErgodicTheory.coeffFn_twist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.coeffFn_twist

/-- info: 'ErgodicTheory.coeffFn_liftedIndicator_twist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.coeffFn_liftedIndicator_twist

/-- info: 'ErgodicTheory.parseval_bridge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.parseval_bridge

/-- info: 'ErgodicTheory.fibre_indicator_dichotomy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.fibre_indicator_dichotomy

/-- info: 'ErgodicTheory.ergodic_suspensionFlowMap_one_const_roof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ergodic_suspensionFlowMap_one_const_roof

/-- info: 'ErgodicTheory.Multifractal.ergodic_suspensionFlow_timeOne_const_irrational' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ergodic_suspensionFlow_timeOne_const_irrational

/-- info: 'ErgodicTheory.Multifractal.ergodic_suspensionFlow_packaged_timeOne_const_irrational' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ergodic_suspensionFlow_packaged_timeOne_const_irrational

/-- info: 'ErgodicTheory.Multifractal.ergodic_suspensionFlow_timeOne_sqrtTwo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ergodic_suspensionFlow_timeOne_sqrtTwo

-- Cat-map spectral rigidity: a measurable eigenfunction of the Arnold cat map with a
-- unimodular eigenvalue `≠ 1` vanishes a.e., and the time-`1` map of the cat-map suspension flow
-- with a constant irrational roof is ergodic (with the example `r = √2`).

/-- info: 'ErgodicTheory.CatMapToral.catTorus_eigenfunction_ae_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catTorus_eigenfunction_ae_zero

/-- info: 'ErgodicTheory.CatMapToral.ergodic_catSuspension_timeOne_const_irrational' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.ergodic_catSuspension_timeOne_const_irrational

/-- info: 'ErgodicTheory.CatMapToral.ergodic_catSuspension_timeOne_sqrtTwo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.ergodic_catSuspension_timeOne_sqrtTwo

-- Entropy of the suspension: the power rule `h(Tⁿ) = n·h(T)`, the time-`r` rescaling conjugacy
-- of the constant-roof suspension (measurable equivalence, transport of the invariant measure,
-- and `h(ζ^{(r)}_r) = Hnu`), and homogeneity of the flow entropy, giving the time-1 entropy
-- `h(ζ^{(r)}_1) = Hnu / r` for rational `r`.

/-- info: 'ErgodicTheory.Entropy.ksEntropy_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.ksEntropy_iterate

/-- info: 'ErgodicTheory.suspensionRescale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.suspensionRescale

/-- info: 'ErgodicTheory.map_suspensionRescale_suspensionMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.map_suspensionRescale_suspensionMeasure

/-- info: 'ErgodicTheory.ksEntropy_suspensionFlowMap_const_eq_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_suspensionFlowMap_const_eq_unit

/-- info: 'ErgodicTheory.ksEntropy_bernConstSuspension_time_r' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_bernConstSuspension_time_r

/-- info: 'ErgodicTheory.flow_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.flow_iterate

/-- info: 'ErgodicTheory.nsmul_ksEntropy_flow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.nsmul_ksEntropy_flow

/-- info: 'ErgodicTheory.nsmul_ksEntropy_bernSuspensionFlow_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.nsmul_ksEntropy_bernSuspensionFlow_inv

/-- info: 'ErgodicTheory.ksEntropy_bernSuspensionFlow_frac' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_bernSuspensionFlow_frac

/-- info: 'ErgodicTheory.ksEntropy_bernConstSuspension_time_one_of_eq_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_bernConstSuspension_time_one_of_eq_div

/-- info: 'ErgodicTheory.ksEntropy_bernConstSuspension_time_one_mul_of_eq_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_bernConstSuspension_time_one_mul_of_eq_div

/-! ### Measurable Livšic rigidity (unbounded solutions) via the two-sided extension -/

-- The Lusin theorem (continuous-on-a-compact form), used for measurable solutions.

/-- info: 'ErgodicTheory.lusin_continuousOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.lusin_continuousOn

-- One-sided measurable solutions: uniqueness modulo constants and conditional regularity.

/-- info: 'ErgodicTheory.Livsic.aeCoboundary_unique_mod_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.aeCoboundary_unique_mod_const

/-- info: 'ErgodicTheory.Livsic.measurable_solution_ae_eq_holder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.measurable_solution_ae_eq_holder

-- The two-sided natural extension as a factor map and its transport properties.

/-- info: 'ErgodicTheory.toShift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.toShift

/-- info: 'ErgodicTheory.toShift_comp_biShiftMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.toShift_comp_biShiftMap

/-- info: 'ErgodicTheory.map_toShift_bernZ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.map_toShift_bernZ

/-- info: 'ErgodicTheory.measurePreserving_toShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.measurePreserving_toShift

/-- info: 'ErgodicTheory.holderWith_comp_toShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.holderWith_comp_toShift

/-- info: 'ErgodicTheory.isAeCoboundaryOf_comp_toShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isAeCoboundaryOf_comp_toShift

-- The past ⊗ future product structure of the two-sided Bernoulli measure.

/-- info: 'ErgodicTheory.map_joinPF_bernZ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.map_joinPF_bernZ

-- The essential-oscillation bounds (stable and unstable): Lusin and reverse Fatou.

/-- info: 'ErgodicTheory.stable_pair_osc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.stable_pair_osc

/-- info: 'ErgodicTheory.unstable_pair_osc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.unstable_pair_osc

-- The Fubini step and the two-sided result: essential boundedness and clamping.

/-- info: 'ErgodicTheory.essBounded_of_measurable_aeCoboundary_biShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.essBounded_of_measurable_aeCoboundary_biShift

/-- info: 'ErgodicTheory.hasVanishingPeriodicSums_of_measurable_aeCoboundary_biShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.hasVanishingPeriodicSums_of_measurable_aeCoboundary_biShift

-- The one-sided descent and the Katok–Hasselblatt 19.2.4 equivalence.

/-- info: 'ErgodicTheory.Livsic.hasVanishingPeriodicSums_of_measurable_aeCoboundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.hasVanishingPeriodicSums_of_measurable_aeCoboundary

/-- info: 'ErgodicTheory.Livsic.livsic_measurable_rigidity_biShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.livsic_measurable_rigidity_biShift

/-- info: 'ErgodicTheory.Livsic.measurable_aeCoboundary_ae_eq_holder_biShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.measurable_aeCoboundary_ae_eq_holder_biShift

/-- info: 'ErgodicTheory.isMeasurableFlowCoboundary_iff_constRoof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isMeasurableFlowCoboundary_iff_constRoof

/-- info: 'ErgodicTheory.isContinuousFlowCoboundary_iff_constRoof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isContinuousFlowCoboundary_iff_constRoof

/-- info: 'ErgodicTheory.livsic_suspensionFlow_constRoof_measurable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_suspensionFlow_constRoof_measurable

/-- info: 'ErgodicTheory.Livsic.livsic_measurable_rigidity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.livsic_measurable_rigidity

/-- info: 'ErgodicTheory.Livsic.measurable_aeCoboundary_ae_eq_holder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.measurable_aeCoboundary_ae_eq_holder

/-! ### Arsenin–Kunugui: compact-section projection + everywhere-Borel singular filtration -/

-- Descriptive set theory: closure properties of analytic sets (finite intersections, unions,
-- products), the generalized first separation theorem (Srivastava 4.6.1), and the coanalytic
-- weak-reduction theorem.

/-- info: 'MeasureTheory.AnalyticSet.inter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.AnalyticSet.inter

/-- info: 'MeasureTheory.AnalyticSet.union' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.AnalyticSet.union

/-- info: 'MeasureTheory.AnalyticSet.prod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.AnalyticSet.prod

/-- info: 'ErgodicTheory.sepFam_ranges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sepFam_ranges

/-- info: 'ErgodicTheory.generalized_first_separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.generalized_first_separation

/-- info: 'ErgodicTheory.weak_reduction_coanalytic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.weak_reduction_coanalytic

-- The Saint Raymond disjoint-closed-sections and Kunugui–Novikov open-sections theorems
-- (Srivastava 4.7.1, 4.7.2).

/-- info: 'ErgodicTheory.saintRaymond_closedSections' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.saintRaymond_closedSections

/-- info: 'ErgodicTheory.kunuguiNovikov_openSections' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.kunuguiNovikov_openSections

-- The finer-Polish-topology reduction (Srivastava 4.7.4) and the compact-section projection
-- theorem (Novikov, Srivastava 4.7.11): the image of a Borel set with compact sections is Borel.

/-- info: 'ErgodicTheory.exists_finer_polish_isClosed_of_closedSections' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exists_finer_polish_isClosed_of_closedSections

/-- info: 'ErgodicTheory.measurableSet_image_fst_of_isCompact_sections_of_compactSpace' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.measurableSet_image_fst_of_isCompact_sections_of_compactSpace

/-- info: 'ErgodicTheory.measurableSet_image_fst_of_isCompact_sections' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.measurableSet_image_fst_of_isCompact_sections

-- Applications: a measurable graph gives a measurable distance-to-fibre map, the conversion from
-- measurable graphs to measurable orthogonal projections, and its specialization to the singular
-- λ̄-sublevel filtration (the everywhere-Borel singular filtration).

/-- info: 'ErgodicTheory.measurable_infDist_of_measurableGraph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.measurable_infDist_of_measurableGraph

/-- info: 'ErgodicTheory.measurable_orthProjMatrix_of_measurableGraph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.measurable_orthProjMatrix_of_measurableGraph

/-- info: 'ErgodicTheory.tendsto_forwardSingularExponent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.tendsto_forwardSingularExponent

/-- info: 'ErgodicTheory.tendsto_log_abs_det_cocycle_ereal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.tendsto_log_abs_det_cocycle_ereal

/-- info: 'ErgodicTheory.forwardSingularExponent_const_half' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.forwardSingularExponent_const_half

/-- info: 'ErgodicTheory.isUltrametricGrowth_lambdaBarE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isUltrametricGrowth_lambdaBarE

/-- info: 'ErgodicTheory.measurable_orthProjMatrix_lambdaSublevel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.measurable_orthProjMatrix_lambdaSublevel

-- Ito's elementary proof of homogeneity of the Abramov flow entropy, the join comparison for
-- finite families (Ito's lemma), the measure-continuity of the suspension flow, the per-partition
-- least-upper-bound proposition, and the time-1 entropy of the Bernoulli suspension (irrational
-- roofs allowed).

/-- info: 'ErgodicTheory.Entropy.entropy_finJoin_le_add_sum_condEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.entropy_finJoin_le_add_sum_condEntropy

/-- info: 'ErgodicTheory.tendsto_measureReal_symmDiff_suspensionFlowMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.tendsto_measureReal_symmDiff_suspensionFlowMap

/-- info: 'ErgodicTheory.exists_isLUB_ksEntropyPartition_flow_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exists_isLUB_ksEntropyPartition_flow_ratio

/-- info: 'ErgodicTheory.ksEntropy_flow_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_flow_eq_mul

/-- info: 'ErgodicTheory.ksEntropy_bernSuspensionFlow_time_s_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_bernSuspensionFlow_time_s_eq

/-- info: 'ErgodicTheory.ksEntropy_bernConstSuspension_time_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_bernConstSuspension_time_one

/-- info: 'ErgodicTheory.ksEntropy_bernConstSuspension_time_one_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_bernConstSuspension_time_one_mul

/-! ### constant-roof suspension Livšic + cat-map toral mixing / rigidity -/

-- The general constant-roof suspension-flow Livšic equivalence (a flow observable is a coboundary
-- iff every periodic Birkhoff sum of its induced base observable vanishes) and its
-- closed-orbit-integral form.

/-- info: 'ErgodicTheory.livsic_suspensionFlow_constRoof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_suspensionFlow_constRoof

/-- info: 'ErgodicTheory.livsic_suspensionFlow_constRoof_orbitIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_suspensionFlow_constRoof_orbitIntegral

-- The Livšic theorem for the constant-roof cat-map suspension flow (the equivalence and its
-- orbit-integral form) and an example of a coboundary with `sin` fibres.

/-- info: 'ErgodicTheory.CatMapToral.livsic_catSuspensionFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.livsic_catSuspensionFlow

/-- info: 'ErgodicTheory.CatMapToral.livsic_catSuspensionFlow_orbitIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.livsic_catSuspensionFlow_orbitIntegral

/-- info: 'ErgodicTheory.CatMapToral.isContinuousFlowCoboundary_sinFibreObservable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.isContinuousFlowCoboundary_sinFibreObservable

-- Strong mixing of the cat map on the torus and the rigidity of eigenfunctions (a measurable
-- eigenfunction of the cat map with a unimodular eigenvalue `≠ 1` vanishes almost everywhere).

-- The `L²` correlation decay underlying strong mixing.
/-- info: 'ErgodicTheory.CatMapToral.tendsto_catCorr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.tendsto_catCorr

/-- info: 'ErgodicTheory.CatMapToral.catTorus_mixing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catTorus_mixing

/-- info: 'ErgodicTheory.CatMapToral.catTorus_eigenfunction_ae_zero_of_mixing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catTorus_eigenfunction_ae_zero_of_mixing

/-! ### cat-map entropy (Adler–Weiss) + quotient-level suspension FlowCocycle -/

-- the sharp Kolmogorov–Sinai entropy of the Arnold cat map,
-- `h(catTorus) = log((3 + √5)/2) = log λ₊`, together with its strict positivity, the sharp
-- lower bound, the Adler–Weiss generator upper bound, the two-sided generating property of the
-- golden Markov partition, and the transfer-matrix admissible-path count.

/-- info: 'ErgodicTheory.CatMapToral.catTorus_ksEntropy_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catTorus_ksEntropy_pos

/-- info: 'ErgodicTheory.CatMapToral.catTorus_ksEntropy_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catTorus_ksEntropy_ge

/-- info: 'ErgodicTheory.CatMapToral.catTorus_ksEntropy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catTorus_ksEntropy_le

/-- info: 'ErgodicTheory.CatMapToral.catTorus_ksEntropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catTorus_ksEntropy_eq

/-- info: 'ErgodicTheory.Entropy.isFactorMap_fst' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.isFactorMap_fst

/-- info: 'ErgodicTheory.Examples.Chebyshev.integrable_posLog_rnDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Examples.Chebyshev.integrable_posLog_rnDeriv

/-- info: 'ErgodicTheory.CatMapToral.catTorus_ksEntropy_lt_log_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catTorus_ksEntropy_lt_log_three

/-- info: 'ErgodicTheory.CatMapToral.exists_isGeneratingTwoSidedMod0_fin_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.exists_isGeneratingTwoSidedMod0_fin_three

/-- info: 'ErgodicTheory.Entropy.IsFactorMap.measurePreserving' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Entropy.IsFactorMap.measurePreserving

/-- info: 'ErgodicTheory.derivativeCocycle_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.derivativeCocycle_id

/-- info: 'ErgodicTheory.IsInjectivityPartition.meas' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.IsInjectivityPartition.meas

/-- info: 'ErgodicTheory.CatMapToral.catAW_ksEntropyPartition_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catAW_ksEntropyPartition_le

/-- info: 'ErgodicTheory.CatMapToral.isGeneratingTwoSided_catAWPartition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.isGeneratingTwoSided_catAWPartition

-- The abstract separating ⇒ two-sided-generating bridge used to prove the partition generates.
/-- info: 'ErgodicTheory.Krieger.isGeneratingTwoSided_of_separating' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.isGeneratingTwoSided_of_separating

-- the quotient-level suspension `FlowCocycle`: a measurable frame cocycle on the base cover is
-- cohomologous to the pulled-back cover cocycle, and the resulting a.e. identity for Lyapunov
-- exponents along quotient orbits.

/-- info: 'ErgodicTheory.exists_flowCocycle_cohomologous_to_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.exists_flowCocycle_cohomologous_to_cover

/-- info: 'ErgodicTheory.CatMapToral.catQuotientFlowCocycle_exponent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catQuotientFlowCocycle_exponent

/-- info: 'ErgodicTheory.CatMapToral.ergodic_catSuspension_unitRoof_time' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.ergodic_catSuspension_unitRoof_time

/-- info: 'ErgodicTheory.CatMapToral.catQuotientFlowCocycle_oseledets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catQuotientFlowCocycle_oseledets

/-- info: 'ErgodicTheory.CatMapToral.catRoofFlowCocycle_oseledets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catRoofFlowCocycle_oseledets

/-! ### statistical laws for the cat map (correlation decay + limit theorems) -/

-- Exponential correlation decay for the class of observables with Fourier decay, and the
-- Diophantine growth bound (`lemma_beta`) used for the escape estimate of frequency orbits.

/-- info: 'ErgodicTheory.CatMapToral.catCorr_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catCorr_decay

/-- info: 'ErgodicTheory.CatMapToral.lemma_beta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.lemma_beta

-- Statistical limit laws: the Green–Kubo variance rate, Chebyshev concentration for finite
-- samples, and the transfer of correlation decay to the suspension flow.

/-- info: 'ErgodicTheory.CatMapToral.catGreenKubo_fourierDecay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catGreenKubo_fourierDecay

/-- info: 'ErgodicTheory.CatMapToral.catConcentration_fourierDecay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catConcentration_fourierDecay

/-- info: 'ErgodicTheory.CatMapToral.catSuspensionDecay_fourierDecay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catSuspensionDecay_fourierDecay

/-- info: 'ErgodicTheory.CatMapToral.catExponent_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catExponent_rate

/-! ### Hölder Livšic for suspension flows (regularity) -/

-- The metric on the suspension space: a `MetricSpace` structure inducing the quotient topology,
-- the resulting Polish-space fact, and the `5`-Lipschitz bound in time for the flow.

/-- info: 'ErgodicTheory.suspensionMetricSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.suspensionMetricSpace

/-- info: 'ErgodicTheory.suspensionPolish' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.suspensionPolish

/-- info: 'ErgodicTheory.embDist_flow_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.embDist_flow_le

-- Variable roof: `embDistVar` is a metric (triangle inequality and separation).

/-- info: 'ErgodicTheory.embDistVar_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.embDistVar_triangle

/-- info: 'ErgodicTheory.embDistVar_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.embDistVar_eq_zero

-- The Hölder Livšic equivalence for constant-roof suspension flows (a Hölder flow observable is
-- a Hölder flow coboundary iff every periodic Birkhoff sum of its induced base observable
-- vanishes), its closed-orbit-integral form, and the Hölder gluing across the roof.

/-- info: 'ErgodicTheory.livsic_holderFlow_constRoof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_holderFlow_constRoof

/-- info: 'ErgodicTheory.livsic_holderFlow_constRoof_orbitIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_holderFlow_constRoof_orbitIntegral

/-- info: 'ErgodicTheory.holderWith_suspTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.holderWith_suspTransfer

-- The variable-roof Hölder suspension-flow Livšic equivalence and its closed-orbit-integral form.

/-- info: 'ErgodicTheory.livsic_holderFlow_varRoof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_holderFlow_varRoof

/-- info: 'ErgodicTheory.livsic_holderFlow_varRoof_orbitIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.livsic_holderFlow_varRoof_orbitIntegral

-- The Hölder Livšic theorem for the cat-map suspension flow (the equivalence and its
-- orbit-integral form), with two examples: a Hölder coboundary with `sin` fibres and the
-- obstruction for the constant `1`.

/-- info: 'ErgodicTheory.CatMapToral.livsic_catSuspensionHolderFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.livsic_catSuspensionHolderFlow

/-- info: 'ErgodicTheory.CatMapToral.livsic_catSuspensionHolderFlow_orbitIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.livsic_catSuspensionHolderFlow_orbitIntegral

/-- info: 'ErgodicTheory.CatMapToral.isHolderFlowCoboundary_sinFibreObservable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.isHolderFlowCoboundary_sinFibreObservable

/-- info: 'ErgodicTheory.CatMapToral.const_one_not_isHolderFlowCoboundary_catSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.const_one_not_isHolderFlowCoboundary_catSuspension

-- The Hölder Livšic theorem for cat-map suspension flows with variable roof (the equivalence),
-- and the zero observable as an example showing that its hypotheses are satisfiable.

/-- info: 'ErgodicTheory.CatMapToral.livsic_catVarRoofHolderFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.livsic_catVarRoofHolderFlow

/-- info: 'ErgodicTheory.CatMapToral.isHolderFlowCoboundaryVar_zero_catVarRoof' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.isHolderFlowCoboundaryVar_zero_catVarRoof

/-! ### the depth-two symbolic tower on the Arnold cat lineage -/

-- Stage 1 (the Adler–Weiss coding): an exact, injective, measurable-embedding factor map onto
-- the golden SFT₅ carrier.

/-- info: 'ErgodicTheory.CatMapToral.isFactorMap_awSymbFull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.isFactorMap_awSymbFull

/-- info: 'ErgodicTheory.CatMapToral.injective_awSymbFull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.injective_awSymbFull

/-- info: 'ErgodicTheory.CatMapToral.measurableEmbedding_awSymbFull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.measurableEmbedding_awSymbFull

/-- info: 'ErgodicTheory.CatMapToral.map_awSymbFull_biSFTCarrier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.map_awSymbFull_biSFTCarrier

-- The coarse two-cell partition: the `log 2` ceiling and the transported positivity.

/-- info: 'ErgodicTheory.CatMapToral.coarseAWPartition_ksEntropy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.coarseAWPartition_ksEntropy_le

/-- info: 'ErgodicTheory.CatMapToral.coarseAWPartition_ksEntropyPartition_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.coarseAWPartition_ksEntropyPartition_pos

-- The base symbolic entropies (conjugacy stage preserves; lumping stage drops).

/-- info: 'ErgodicTheory.CatMapToral.ksEntropy_mapAwSymbFull_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.ksEntropy_mapAwSymbFull_eq

/-- info: 'ErgodicTheory.CatMapToral.ksEntropy_mapCoarseSymb_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.ksEntropy_mapCoarseSymb_eq

-- The suspension-flow tower: the factor tower and the strict and positive flow-entropy values.

/-- info: 'ErgodicTheory.CatMapToral.catSymbolicFlowTower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catSymbolicFlowTower

/-- info: 'ErgodicTheory.CatMapToral.ksEntropy_twoSymbolSuspFlow_lt_catSuspFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.ksEntropy_twoSymbolSuspFlow_lt_catSuspFlow

/-- info: 'ErgodicTheory.CatMapToral.ksEntropy_twoSymbolSuspFlow_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.ksEntropy_twoSymbolSuspFlow_pos

/-! ### No recovery from dephasing; von Neumann and relative entropy; non-commutativity -/

-- Pure-state and maximally-mixed entropy identities and unitary invariance.

/-- info: 'OperatorEntropy.vonNeumannEntropy_eq_zero_of_sq_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_eq_zero_of_sq_eq

/-- info: 'OperatorEntropy.vonNeumannEntropy_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_conj

/-- info: 'OperatorEntropy.relEntropy_maximallyMixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_maximallyMixed

/-- info: 'OperatorEntropy.relEntropy_diagState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_diagState

-- No recovery from dephasing (pure and faithful inputs).

/-- info: 'OperatorEntropy.no_dilation_recovers_dephase_plusState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_dilation_recovers_dephase_plusState

/-- info: 'OperatorEntropy.no_dilation_recovers_dephase_rhoR' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_dilation_recovers_dephase_rhoR

-- Correlation entropy vanishes for diagonal partitions and is positive for a non-commuting
-- partition; the dynamics and the dephasing have no common invariant MASA among two candidates.

/-- info: 'OperatorEntropy.AlickiFannes.cex_abelian_restriction_entropy_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.cex_abelian_restriction_entropy_zero

/-- info: 'OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_cex_isDiag_eq_zero_and_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_cex_isDiag_eq_zero_and_pos

/-- info: 'OperatorEntropy.AlickiFannes.qDynamics_no_common_canonical_masa' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.qDynamics_no_common_canonical_masa

/-- info: 'OperatorEntropy.AlickiFannes.not_preservesDiag_qDynamics' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.not_preservesDiag_qDynamics

/-! ### Vanishing of the ALF entropy rate, the bound `log(d²)` attained at `d = 2`, the qubit
tower, and no recovery from partial dephasing -/

/-- info: 'OperatorEntropy.tendsto_div_natCast_atTop_zero_of_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.tendsto_div_natCast_atTop_zero_of_bounded

/-- info: 'OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_le_two_mul_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_le_two_mul_log

/-- info: 'OperatorEntropy.AlickiFannes.alfEntropySeq_bddAbove' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.alfEntropySeq_bddAbove

/-- info: 'OperatorEntropy.AlickiFannes.corrMatrix_pauliPartition_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.corrMatrix_pauliPartition_one

/-- info: 'OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_pauliPartition_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_pauliPartition_eq

/-- info: 'OperatorEntropy.AlickiFannes.MatStarEndo.trace_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.MatStarEndo.trace_map

/-- info: 'OperatorEntropy.AlickiFannes.MatStarEndo.surjective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.MatStarEndo.surjective

/-- info: 'OperatorEntropy.AlickiFannes.pauli_refine_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.pauli_refine_frame

/-- info: 'OperatorEntropy.AlickiFannes.corrMatrix_pauliPartition_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.corrMatrix_pauliPartition_mul_self

/-- info: 'OperatorEntropy.AlickiFannes.vonNeumannEntropy_of_mul_self_eq_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.AlickiFannes.vonNeumannEntropy_of_mul_self_eq_smul

/-- info: 'OperatorEntropy.blockEntropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.blockEntropy_eq

/-- info: 'OperatorEntropy.card_Qbits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.card_Qbits

/-- info: 'OperatorEntropy.rhoPow_partialTraceLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.rhoPow_partialTraceLeft

/-- info: 'OperatorEntropy.blockEntropy_maximallyMixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.blockEntropy_maximallyMixed

/-- info: 'OperatorEntropy.tendsto_blockEntropy_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.tendsto_blockEntropy_div

/-- info: 'OperatorEntropy.blockEntropy_rhoR_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.blockEntropy_rhoR_pos

/-- info: 'OperatorEntropy.blockEntropy_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.blockEntropy_pos

/-- info: 'OperatorEntropy.blockEntropy_rate_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.blockEntropy_rate_pos

/-- info: 'OperatorEntropy.dephaseKronId_toDM_kron' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.dephaseKronId_toDM_kron

/-- info: 'OperatorEntropy.relEntropy_strict_drop_dephasing_kron' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.relEntropy_strict_drop_dephasing_kron

/-- info: 'OperatorEntropy.no_dilation_recovers_dephaseKronId_rhoR' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_dilation_recovers_dephaseKronId_rhoR

/-- info: 'OperatorEntropy.no_dilation_recovers_dephaseKronId_plusState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_dilation_recovers_dephaseKronId_plusState

/-- info: 'OperatorEntropy.rhoPow_posDef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.rhoPow_posDef



/-! ### quantum Bernoulli shift and the finite modular clock -/

/-- info: 'OperatorEntropy.appendQubit_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.appendQubit_injective

/-- info: 'OperatorEntropy.shiftAdjoinQubit_appendQubit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.shiftAdjoinQubit_appendQubit

/-- info: 'OperatorEntropy.appendQubit_maximallyMixed_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.appendQubit_maximallyMixed_pairing

/-- info: 'OperatorEntropy.kron_maximallyMixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.kron_maximallyMixed

/-- info: 'OperatorEntropy.rhoPow_maximallyMixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.rhoPow_maximallyMixed

/-- info: 'OperatorEntropy.rhoPow_shiftAdjoinQubit_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.rhoPow_shiftAdjoinQubit_pairing

/-- info: 'OperatorEntropy.modAut_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.modAut_add

/-- info: 'OperatorEntropy.modAut_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.modAut_mul

/-- info: 'OperatorEntropy.kms_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.kms_boundary

/-- info: 'OperatorEntropy.modAut_shiftAdjoinQubit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.modAut_shiftAdjoinQubit

/-- info: 'OperatorEntropy.modAut_maximallyMixed_eq_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.modAut_maximallyMixed_eq_id

/-- info: 'OperatorEntropy.modAut_diagState_ne_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.modAut_diagState_ne_id

/-- info: 'OperatorEntropy.shiftIter_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.shiftIter_pairing





/-- info: 'OperatorEntropy.trace_windowState_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.trace_windowState_mul

/-- info: 'OperatorEntropy.windowState_rhoPow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.windowState_rhoPow

/-- info: 'OperatorEntropy.windowEntropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.windowEntropy_eq

/-- info: 'OperatorEntropy.tendsto_windowEntropy_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.tendsto_windowEntropy_div

/-- info: 'OperatorEntropy.ShiftInvariantChainState.subadditive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.ShiftInvariantChainState.subadditive

/-- info: 'OperatorEntropy.ShiftInvariantChainState.tendsto_meanEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.ShiftInvariantChainState.tendsto_meanEntropy

/-- info: 'OperatorEntropy.meanEntropy_quantumBernoulliShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.meanEntropy_quantumBernoulliShift

/-- info: 'OperatorEntropy.no_channel_recovers_dephaseKronId_rhoPow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_channel_recovers_dephaseKronId_rhoPow

/-- info: 'OperatorEntropy.no_channel_recovers_dephaseKronId_rhoR' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_channel_recovers_dephaseKronId_rhoR

/-- info: 'OperatorEntropy.no_channel_recovers_dephase_rhoR' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_channel_recovers_dephase_rhoR

/-- info: 'OperatorEntropy.no_channel_recovers_dephase_plusState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_channel_recovers_dephase_plusState

/-- info: 'OperatorEntropy.no_channel_recovers_dephaseKronId_plusState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.no_channel_recovers_dephaseKronId_plusState

/-- info: 'OperatorEntropy.petz_dephase_rhoR_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.petz_dephase_rhoR_ne

/-- info: 'OperatorEntropy.vonNeumannEntropy_reindex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.vonNeumannEntropy_reindex

/-- info: 'OperatorEntropy.FaithfulMixedQubit.meanEntropy_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.FaithfulMixedQubit.meanEntropy_pos

/-- info: 'OperatorEntropy.FaithfulMixedQubit.no_channel_recovers_dephaseKronId' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.FaithfulMixedQubit.no_channel_recovers_dephaseKronId

/-- info: 'OperatorEntropy.noCommonCanonicalMasa' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.noCommonCanonicalMasa

/-- info: 'OperatorEntropy.shiftIter_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.shiftIter_injective

/-- info: 'OperatorEntropy.modAut_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.modAut_zero

/-- info: 'OperatorEntropy.modAut_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.modAut_one

/-- info: 'OperatorEntropy.modAut_star' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.modAut_star

/-- info: 'OperatorEntropy.maximallyMixed_shiftAdjoinQubit_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.maximallyMixed_shiftAdjoinQubit_pairing

/-- info: 'OperatorEntropy.modAut_rhoPow_diagState_ne_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OperatorEntropy.modAut_rhoPow_diagState_ne_id

/-! ### coarse-grained Rényi entropy: block-coding rate drop on Bernoulli measures -/

/-- info: 'ErgodicTheory.Multifractal.renyiEntropy_merge_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiEntropy_merge_le

/-- info: 'ErgodicTheory.Multifractal.renyiEntropy_merge_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiEntropy_merge_lt

/-- info: 'ErgodicTheory.Multifractal.cylinderMass_map_blockCode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.cylinderMass_map_blockCode

/-- info: 'ErgodicTheory.Multifractal.renyiRateSup_map_blockCode_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiRateSup_map_blockCode_le

/-- info: 'ErgodicTheory.Multifractal.renyiRateInf_map_blockCode_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiRateInf_map_blockCode_le

/-- info: 'ErgodicTheory.Multifractal.renyiRateSup_bern' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiRateSup_bern

/-- info: 'ErgodicTheory.Multifractal.map_blockCode_bern' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.map_blockCode_bern

/-- info: 'ErgodicTheory.Multifractal.renyiRateSup_map_blockCode_bern_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiRateSup_map_blockCode_bern_lt

/-- info: 'ErgodicTheory.Multifractal.renyiRate_strict_drop_uniformFin3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiRate_strict_drop_uniformFin3

/-- info: 'ErgodicTheory.Multifractal.renyiRateSup_bern_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiRateSup_bern_one

/-- info: 'ErgodicTheory.Multifractal.continuousAt_renyiEntropy_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.continuousAt_renyiEntropy_one

/-- info: 'ErgodicTheory.Multifractal.renyiRateSup_mergeFin3_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.renyiRateSup_mergeFin3_two

/-- info: 'ErgodicTheory.Multifractal.measureDimH_eq_ksEntropy_div_log_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.measureDimH_eq_ksEntropy_div_log_two

/-- info: 'ErgodicTheory.Multifractal.measureDimH_bern_eq_Hnu_div_log_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.measureDimH_bern_eq_Hnu_div_log_two

/-- info: 'ErgodicTheory.Multifractal.measureDimH_bern_eq_Hnu_div_log_two_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.measureDimH_bern_eq_Hnu_div_log_two_of_ne

/-! ### Existence of analytic sections: the Polish space `P(X)`, continuity of the pushforward,
the Jankov–von Neumann theorem, and coanalyticity of `NoContinuousSection` -/

/-- info: 'ErgodicTheory.isCompletelyMetrizableSpace_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isCompletelyMetrizableSpace_of_compactSpace

/-- info: 'ErgodicTheory.polishSpace_probabilityMeasure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.polishSpace_probabilityMeasure

/-- info: 'ErgodicTheory.continuous_probabilityMeasure_map_compact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.continuous_probabilityMeasure_map_compact

/-- info: 'ErgodicTheory.tendsto_probabilityMeasure_map_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.tendsto_probabilityMeasure_map_of_tendsto

/-- info: 'ErgodicTheory.sectionExists_analyticSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sectionExists_analyticSet

/-- info: 'ErgodicTheory.coanalyticSet_noContinuousSection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.coanalyticSet_noContinuousSection

/-- info: 'ErgodicTheory.sectionExists_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.sectionExists_nonempty

-- The limits in Kingman's and Furstenberg–Kesten's theorems, identified.

/-- info: 'ErgodicTheory.tendsto_kingman_ergodic_iInf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.tendsto_kingman_ergodic_iInf

/-- info: 'ErgodicTheory.tendsto_kingman_ergodic_ereal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.tendsto_kingman_ergodic_ereal

/-- info: 'ErgodicTheory.ae_tendsto_ereal_of_truncations' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ae_tendsto_ereal_of_truncations

/-- info: 'ErgodicTheory.furstenbergKesten_norm_eq_iInf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.furstenbergKesten_norm_eq_iInf

/-- info: 'ErgodicTheory.furstenbergKesten_norm_inv_eq_iInf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.furstenbergKesten_norm_inv_eq_iInf

/-- info: 'ErgodicTheory.furstenbergKesten_top_ereal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.furstenbergKesten_top_ereal
