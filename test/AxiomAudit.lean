/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.MultiplicativeErgodic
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
import ErgodicTheory.Examples.SingularDiagonal
import ErgodicTheory.Lyapunov.Extensions.SingularLambdaBarFiltration
import ErgodicTheory.Lyapunov.Extensions.ConstantCocycle
import ErgodicTheory.TwoSided.Invertible
import ErgodicTheory.TwoSided.SpectralRank
import ErgodicTheory.TwoSided.MeasurableInf
import ErgodicTheory.TwoSided.StrongExport
import ErgodicTheory.Ergodic.Kingman.Limit
import ErgodicTheory.Cocycle.FurstenbergKestenLimit
import ErgodicTheory.TwoSided.Reflection
import ErgodicTheory.TwoSided.RestrictedCocycle
import ErgodicTheory.TwoSided.RestrictedExponent
import ErgodicTheory.TwoSided.Transversality
import ErgodicTheory.TwoSided.SplittingAssembly
import ErgodicTheory.TwoSided.SplittingAngle
import ErgodicTheory.Continuous.Flow
import ErgodicTheory.Continuous.Reduction
import ErgodicTheory.Continuous.BetweenTimes
import ErgodicTheory.Continuous.Equivariance
import ErgodicTheory.Continuous.MultiplicativeErgodicFlow
import ErgodicTheory.Continuous.Suspension
import ErgodicTheory.Continuous.SuspensionMeasure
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
import ErgodicTheory.Smooth.DerivativeCocycle
import ErgodicTheory.Smooth.Expanding
import ErgodicTheory.Smooth.RokhlinExpanding
import ErgodicTheory.Smooth.Pesin.SRBData
import ErgodicTheory.Smooth.Pesin.ManeLowerBound
import ErgodicTheory.Smooth.Pesin.PesinFormula
import ErgodicTheory.Examples.Elementary
import ErgodicTheory.Entropy.Partition
import ErgodicTheory.Entropy.Join
import ErgodicTheory.Entropy.PreimageInvariance
import ErgodicTheory.Entropy.JoinSubadditive
import ErgodicTheory.Entropy.PullbackPartition
import ErgodicTheory.Entropy.KSEntropy
import ErgodicTheory.Entropy.KSEntropyBounds
import ErgodicTheory.Entropy.KSEntropySystem
import ErgodicTheory.Entropy.KSEntropyProps
import ErgodicTheory.Entropy.KSEntropyJoin
import ErgodicTheory.Entropy.KSEntropyMono
import ErgodicTheory.Entropy.MargulisRuelleSharpened
import ErgodicTheory.MeasureTheory.CoveringFromVolume
import ErgodicTheory.MeasureTheory.AnalyticUniversallyMeasurable
import ErgodicTheory.Entropy.Ruelle.TransitionCount
import ErgodicTheory.Entropy.Ruelle.GridPartition
import ErgodicTheory.Entropy.Ruelle.LocalCount
import ErgodicTheory.Entropy.Ruelle.SharpCovering
import ErgodicTheory.Entropy.Ruelle.MargulisRuelleSharp
import ErgodicTheory.Singular.SingularFiltrationMeasurable
import ErgodicTheory.Lyapunov.Extensions.ConstantCocycleSpectralRadius
import ErgodicTheory.Continuous.SuspensionPartialSumExponent
import ErgodicTheory.Examples.RuelleDoubling
import ErgodicTheory.Examples.CatMapOrbit
import ErgodicTheory.Examples.CatMapToral
import ErgodicTheory.Examples.CatMapDerivativeCocycle
import ErgodicTheory.Examples.CatMapPerPartition
import ErgodicTheory.Examples.Rokhlin.AbstractEqui
import ErgodicTheory.Examples.Rokhlin.DoublingCrux
import ErgodicTheory.Examples.Rokhlin.DoublingEquality
import ErgodicTheory.Examples.Rokhlin.DoublingPesin
import ErgodicTheory.Examples.ChebyshevPesin
import ErgodicTheory.Entropy.CondChainRule
import ErgodicTheory.Entropy.CondPullback
import ErgodicTheory.Entropy.CondJointPullback
import ErgodicTheory.Entropy.CondMono
import ErgodicTheory.Entropy.CondEntropyContinuous
import ErgodicTheory.Entropy.CondKSEntropySystem
import ErgodicTheory.Entropy.FactorEntropy
import ErgodicTheory.Entropy.FactorGeneratorSaturate
import ErgodicTheory.Entropy.CondGivenPartitionBridge
import ErgodicTheory.Entropy.AbramovRokhlin
import ErgodicTheory.Entropy.AbramovRokhlinPartition
import ErgodicTheory.Entropy.CondKSMovingLimit
import ErgodicTheory.Entropy.GeneratorTheorem
import ErgodicTheory.Krieger.ZIterate
import ErgodicTheory.Krieger.InfoFunction
import ErgodicTheory.Krieger.NameCount
import ErgodicTheory.Krieger.RokhlinTower
import ErgodicTheory.Krieger.Coding
import ErgodicTheory.Krieger.Krieger
import ErgodicTheory.Krieger.CodingStep
import ErgodicTheory.Krieger.CodingStepProof
import ErgodicTheory.Krieger.CountableEntropy
import ErgodicTheory.Krieger.SMB
import ErgodicTheory.Krieger.SMBSharp
import ErgodicTheory.Krieger.CodeMap
import ErgodicTheory.Krieger.NameCountSharp
import ErgodicTheory.Krieger.SMBPointwise
import ErgodicTheory.Krieger.SMBLeaves
import ErgodicTheory.Krieger.UpperSMB
import ErgodicTheory.Multifractal
-- Direct imports of the `Multifractal` guarded modules (the `ErgodicTheory.Multifractal` umbrella
-- above still re-exports them; these keep each guarded declaration's defining module imported
-- directly, so the axiom guards below cannot silently narrow if the umbrella is ever pruned).
import ErgodicTheory.Multifractal.BernoulliDimension
import ErgodicTheory.Multifractal.BernoulliEntropy
import ErgodicTheory.Multifractal.BernoulliErgodic
import ErgodicTheory.Multifractal.BernoulliHeterogeneous
import ErgodicTheory.Multifractal.BernoulliSuspensionFlow
import ErgodicTheory.Multifractal.BernoulliSuspensionFlowErgodic
import ErgodicTheory.Multifractal.BernoulliSuspensionWitness
import ErgodicTheory.Multifractal.BernoulliTwoSidedErgodic
import ErgodicTheory.Multifractal.BernoulliTwoSidedGenerating
import ErgodicTheory.Multifractal.BernoulliTwoSidedSystemEntropy
import ErgodicTheory.Multifractal.Degeneracy
import ErgodicTheory.Multifractal.HausdorffDimension
import ErgodicTheory.Multifractal.LocalDimension
import ErgodicTheory.Multifractal.LogConvex
import ErgodicTheory.Multifractal.Measure
import ErgodicTheory.Multifractal.Monotone
import ErgodicTheory.Multifractal.RefiningLimit
import ErgodicTheory.Multifractal.Source.FlowEmpirical
import ErgodicTheory.Multifractal.Source.FlowPartition
import ErgodicTheory.Multifractal.SymbolicDimension
import ErgodicTheory.Entropy.GeneratorTheoremTwoSided
import ErgodicTheory.Continuous.SuspensionStandardBorel
import ErgodicTheory.Entropy.ProductIdEntropy
import ErgodicTheory.Multifractal.BernoulliSuspensionEntropy
import ErgodicTheory.Multifractal.BernoulliSuspensionCondEntropy
import ErgodicTheory.Entropy.CondProductIdEntropy
import ErgodicTheory.Entropy.CondChainRuleSup
import ErgodicTheory.Entropy.CondKSEntropyConjugacy
import ErgodicTheory.OperatorEntropy
-- Direct imports of the `OperatorEntropy` guarded corner modules (the `ErgodicTheory.OperatorEntropy`
-- umbrella above still re-exports them; these keep each guarded declaration's defining module
-- imported directly, so the axiom guards below cannot silently narrow if the umbrella is pruned).
import ErgodicTheory.OperatorEntropy.Basic
import ErgodicTheory.OperatorEntropy.PartialTrace
import ErgodicTheory.OperatorEntropy.KroneckerSpectrum
import ErgodicTheory.OperatorEntropy.Klein
import ErgodicTheory.OperatorEntropy.Additivity
import ErgodicTheory.OperatorEntropy.Subadditivity
import ErgodicTheory.OperatorEntropy.DiagonalSpectrum
import ErgodicTheory.OperatorEntropy.EntropyRank
import ErgodicTheory.OperatorEntropy.EntropyStrictPos
import ErgodicTheory.OperatorEntropy.PartialTraceKraus
import ErgodicTheory.OperatorEntropy.AlickiFannes.Refinement
import ErgodicTheory.OperatorEntropy.AlickiFannes.Construction
import ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianCorner
import ErgodicTheory.OperatorEntropy.AlickiFannes.GramFactorization
import ErgodicTheory.Entropy.RateEngine
import ErgodicTheory.OperatorEntropy.AlickiFannes.FiniteDimZero
import ErgodicTheory.OperatorEntropy.AlickiFannes.ReservoirSaturation
import ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianCornerFull
import ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianFekete
import ErgodicTheory.OperatorEntropy.AlickiFannes.SubadditivityCounterexample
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
import ErgodicTheory.OperatorEntropy.Lieb.DataProcessingKraus
import ErgodicTheory.OperatorEntropy.Lieb.DataProcessingCPTP
import ErgodicTheory.OperatorEntropy.Lieb.PetzEqualityMixedAncilla
import ErgodicTheory.OperatorEntropy.Lieb.PetzEqualitySufficiency
import ErgodicTheory.OperatorEntropy.Lieb.PetzEqualityGeneral
import ErgodicTheory.OperatorEntropy.Lieb.PetzTheorem
import ErgodicTheory.OperatorEntropy.Lieb.PetzSupport
import ErgodicTheory.OperatorEntropy.Lieb.PetzCompression
-- Direct imports of the issue #30 cat-map suspension-flow witness and the issue #29 Livšic modules
-- whose declarations are guarded below (keeping each guarded declaration's defining module imported
-- directly, so the axiom guards cannot silently narrow if an umbrella is ever pruned).
import ErgodicTheory.Examples.CatMapSuspensionFlow
import ErgodicTheory.Livsic.Defs
import ErgodicTheory.Livsic.HolderExtend
import ErgodicTheory.Livsic.Abstract
import ErgodicTheory.Livsic.FullShiftClosing
import ErgodicTheory.Livsic.DenseOrbit
import ErgodicTheory.Livsic.ContinuousRigidity
import ErgodicTheory.Livsic.BoundedRigidity
import ErgodicTheory.Livsic.FullShift
-- Direct imports of the issue #32 (two-sided shift, SFTs, cat map) + issue #33 (doubling map)
-- Livšic-II modules whose declarations are guarded below.
import ErgodicTheory.Livsic.ErgodicDenseOrbit
import ErgodicTheory.Livsic.DoublingClosing
import ErgodicTheory.Livsic.Doubling
import ErgodicTheory.Livsic.SubshiftFiniteType
import ErgodicTheory.Livsic.SubshiftDenseOrbit
import ErgodicTheory.Livsic.BiShiftMetric
import ErgodicTheory.Livsic.BiShiftClosing
import ErgodicTheory.Livsic.BiShiftDenseOrbit
import ErgodicTheory.Livsic.BiShiftFull
import ErgodicTheory.Examples.CatMapCover
import ErgodicTheory.Examples.CatMapEigenShadow
import ErgodicTheory.Examples.CatMapClosing
-- Direct imports of the issue #37 representative-free flow-exponent modules whose declarations are
-- guarded below (the descended `flowExponentAt` quotient and its cat-suspension instantiation).
import ErgodicTheory.Continuous.SuspensionFlowExponentQuotient
import ErgodicTheory.Examples.CatMapSuspensionFlowQuotient
-- Direct imports of the issue #36 Livšic flow tier: the regularity-free flow coboundary and its
-- periodic-orbit obstruction, and the suspension-flow landing whose declarations are guarded below.
import ErgodicTheory.Livsic.FlowCoboundary
import ErgodicTheory.Continuous.SuspensionCoboundary
import ErgodicTheory.Examples.CatMapFlowCoboundary
import ErgodicTheory.Multifractal.BernoulliTwoSidedMixing
import ErgodicTheory.Ergodic.EigenvalueMixing
import ErgodicTheory.Continuous.SuspensionTimeOneCoeff
import ErgodicTheory.Continuous.SuspensionTimeOneParseval
import ErgodicTheory.Continuous.SuspensionTimeOneErgodic
import ErgodicTheory.Multifractal.BernoulliSuspensionTimeOneErgodic
-- Direct imports of the issue #47 cat-map spectral-rigidity modules whose declarations are guarded
-- below (the eigenfunction-vanishing headline and the constant-irrational-roof time-`1` ergodicity).
import ErgodicTheory.Examples.CatMapEigenfunction
import ErgodicTheory.Examples.CatMapSuspensionTimeOneErgodic
import ErgodicTheory.Entropy.KSEntropyPow
import ErgodicTheory.Continuous.SuspensionRescale
import ErgodicTheory.Continuous.SuspensionEntropyDescent
-- Direct imports of the issue #34 unbounded measurable Livšic rigidity tier (Katok–Hasselblatt
-- 19.2.4): the classical Lusin theorem, the two-sided natural-extension factor + past ⊗ future
-- product structure, the stable/unstable essential-oscillation bounds, the Fubini glue, and the full
-- measurable-rigidity equivalence — all guarded below.
import ErgodicTheory.MeasureTheory.LusinContinuousOn
import ErgodicTheory.Livsic.MeasurableRigidity
import ErgodicTheory.Livsic.BiShiftFactor
import ErgodicTheory.Livsic.BiShiftProductStructure
import ErgodicTheory.Livsic.BiShiftStableOscillation
import ErgodicTheory.Livsic.BiShiftUnstableOscillation
import ErgodicTheory.Livsic.BiShiftMeasurableRigidity
import ErgodicTheory.Livsic.MeasurableRigidityFull

-- Direct imports of the issue #11 Arsenin–Kunugui tier: the analytic-set closure lemmas, the
-- generalized first separation and coanalytic weak-reduction theorems, the Saint Raymond /
-- Kunugui–Novikov section theorems, the compact-section projection (Novikov, Srivastava 4.7.11),
-- and the everywhere-Borel singular filtration converter — all guarded below.
import ErgodicTheory.MeasureTheory.AnalyticSetLemmas
import ErgodicTheory.MeasureTheory.NovikovSeparation
import ErgodicTheory.MeasureTheory.CoanalyticReduction
import ErgodicTheory.MeasureTheory.KunuguiNovikov
import ErgodicTheory.MeasureTheory.CompactSectionProjection
import ErgodicTheory.Singular.SingularFiltrationBorel
import ErgodicTheory.Entropy.FinJoin
import ErgodicTheory.Entropy.JoinEntropyCompare
import ErgodicTheory.Continuous.FlowCondEntropyShift
import ErgodicTheory.Continuous.FlowEntropyContinuity
import ErgodicTheory.Continuous.SuspensionMeasureContinuity
import ErgodicTheory.Continuous.FlowAbramov
-- Direct imports of the issue #54/#55 constant-roof suspension-flow Livšic tier and the cat-map
-- toral-mixing / eigenfunction-rigidity modules whose declarations are guarded below.
import ErgodicTheory.Continuous.SuspensionLivsic
import ErgodicTheory.Examples.CatMapSuspensionLivsic
import ErgodicTheory.Examples.CatMapMixing
-- Direct imports of the issue #52/#53 cat-map entropy (Adler–Weiss) and quotient-level
-- suspension FlowCocycle modules whose declarations are guarded below.
import ErgodicTheory.Examples.CatMapEntropy
import ErgodicTheory.Examples.CatMapEntropyLower
import ErgodicTheory.Examples.CatMapAdlerWeissGenerator
import ErgodicTheory.Examples.CatMapAdlerWeissCount
import ErgodicTheory.Examples.CatMapQuotientFlowCocycle
import ErgodicTheory.Examples.CatMapSuspensionOseledets
import ErgodicTheory.Examples.CatMapDecay
import ErgodicTheory.Examples.CatMapNormForm
import ErgodicTheory.Examples.CatMapExponentRate
import ErgodicTheory.Examples.CatMapStatistics
import ErgodicTheory.Continuous.QuotientFlowCocycle
import ErgodicTheory.Krieger.GeneratingOfSeparating
import ErgodicTheory.Krieger.GeneratorEntropy
-- Direct imports of the issue #63 Hölder suspension-flow Livšic tier (metric substrate, the
-- constant- and variable-roof equivalences, and the cat-map landing) whose declarations are
-- guarded below.
import ErgodicTheory.Continuous.SuspensionMetric
import ErgodicTheory.Continuous.SuspensionMetricVar
import ErgodicTheory.Livsic.HolderFlowCoboundary
import ErgodicTheory.Livsic.HolderFlowCoboundaryVar
import ErgodicTheory.Examples.CatMapSuspensionHolderLivsic
import ErgodicTheory.Examples.CatMapVarRoofHolderLivsic
import ErgodicTheory.Examples.CatMapAdlerWeissFactor
import ErgodicTheory.Examples.CatMapCoarsePartition
import ErgodicTheory.Examples.CatMapSymbolicTower
import ErgodicTheory.Examples.CatMapTowerPositivity
import ErgodicTheory.OperatorEntropy.EntropyPure
import ErgodicTheory.OperatorEntropy.QuantumSeal
import ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianRestriction
import ErgodicTheory.OperatorEntropy.AlickiFannes.NonCommutativeCertificate
import ErgodicTheory.OperatorEntropy.GrowingTower.Tower
import ErgodicTheory.OperatorEntropy.GrowingTower.SealLift
import ErgodicTheory.OperatorEntropy.GrowingTower.World
import ErgodicTheory.OperatorEntropy.GrowingTower.ChainAlgebra
import ErgodicTheory.OperatorEntropy.GrowingTower.ChainState
import ErgodicTheory.OperatorEntropy.GrowingTower.ModularClock
import ErgodicTheory.OperatorEntropy.GrowingTower.QuantumBernoulli
import ErgodicTheory.Multifractal.RenyiEntropy
import ErgodicTheory.Multifractal.RenyiRate
import ErgodicTheory.Multifractal.RenyiBernoulli
import ErgodicTheory.MeasureTheory.ProbabilityMeasurePolish
import ErgodicTheory.MeasureTheory.PushforwardContinuous
import ErgodicTheory.MeasureTheory.SectionExistenceAnalytic

/-!
# Axiom audit

A guarded audit that the target theorem `ErgodicTheory.oseledets_filtration` and every other
headline of the formalization depend only on Lean/Mathlib's standard axioms — in particular on
no `sorryAx` and no extra axioms. The audited declarations now span the whole development: the
Oseledets filtration and its companion corollaries, the additive/exterior/inverse/singular
Lyapunov extensions, the two-sided splitting and continuous-flow MET, and the entropy,
Krieger-generator, multifractal and finite-dimensional quantum operator-entropy layers (von
Neumann/Umegaki relative entropy, Klein/Lieb joint convexity, the CPTP data-processing
inequality, ALF dynamical entropy, and both directions of Petz's equality theorem).

Each `#guard_msgs in #print axioms` block below pins a declaration's axiom set and **fails the
build if it ever differs**. Almost every block expects `[propext, Classical.choice, Quot.sound]`;
a few (e.g. `ErgodicTheory.goldenMean_proper`, a decidable non-membership fact, needing only
`[propext]`) honestly expect a smaller set. This
`AxiomAudit` library is a `defaultTargets` entry (see `lakefile.toml`), so the check runs on every
`lake build` as a continuously-enforced regression test rather than an informational dump (it
produces no output on success).

Scope caveat: `#print axioms` certifies axiom cleanliness only. It does **not** certify that a
guarded declaration states what its name suggests, nor that its hypotheses are satisfiable — a
number of audited headlines are honestly hypothesis-carrying (documented at their definition
sites).
-/

/-- info: 'ErgodicTheory.oseledets_filtration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_filtration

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

/-- info: 'ErgodicTheory.exp_exponents_eq_eigenvalues₀_oseledetsLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exp_exponents_eq_eigenvalues₀_oseledetsLimit

-- Exponent sums, sign/vanishing, and the top-k telescoping (items 1, 3).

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

-- Exterior/wedge growth (item 2) and the trace/determinant identity (item 7).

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

-- Inverse / time reversal (item 8).

/-- info: 'ErgodicTheory.singularValues_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.singularValues_inv

/-- info: 'ErgodicTheory.tendsto_log_singularValue_inv_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_log_singularValue_inv_cocycle

/-- info: 'ErgodicTheory.topExponent_inv_eq_neg_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.topExponent_inv_eq_neg_bot

-- Restriction to an invariant subbundle (item 5).

/-- info: 'ErgodicTheory.restrictedSpectrum_subset_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restrictedSpectrum_subset_ae

/-- info: 'ErgodicTheory.restricted_multiplicity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_multiplicity_le

/-- info: 'ErgodicTheory.restricted_finrank_invariant_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_finrank_invariant_ae

-- Restriction Stage (ii): the full restricted (strict) Oseledets filtration (item 5, deferred part).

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

-- Non-ergodic version (item 9A).

/-- info: 'ErgodicTheory.tendsto_gammaK_nonergodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_gammaK_nonergodic

/-- info: 'ErgodicTheory.exists_exponents_nonergodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exists_exponents_nonergodic

/-- info: 'ErgodicTheory.exists_sumPosExp_nonergodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exists_sumPosExp_nonergodic

-- Regularity in the generator: Fekete inf + USC/LSC (item 4).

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

-- Regularity regime 2: a.e.-convergence + uniform integrability (Vitali) continuity (item 4, deferred part).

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

-- Singular / one-sided upper bounds without invertibility (item 9B).

/-- info: 'ErgodicTheory.limsup_logNorm_le_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.limsup_logNorm_le_top

/-- info: 'ErgodicTheory.limsup_logSprod_le_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.limsup_logSprod_le_top

-- Singular / one-sided: EReal lift of the log⁺ limits + the limsup = exponent sharpening (item 9B).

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

-- Singular: the EReal-valued forward singular exponent γ_k (item 9B, invertibility-free).

/-- info: 'ErgodicTheory.measurable_forwardSingularExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_forwardSingularExponent

/-- info: 'ErgodicTheory.forwardSingularExponent_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.forwardSingularExponent_zero

-- Issue #6 (EReal exponent tie-in): the cumulative exponent γ_k is bounded by k · γ_1.

/-- info: 'ErgodicTheory.forwardSingularExponent_le_natCast_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.forwardSingularExponent_le_natCast_mul

-- Issue #6 (EReal exponent tie-in): top singular value = L2 opNorm, hence γ_1 = top exponent.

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

-- Issue #6 (top cumulative exponent): the full singular product is |det|, hence γ_d via log⁺|det|.

/-- info: 'ErgodicTheory.forwardSingularExponent_full_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.forwardSingularExponent_full_eq

-- Issue #6 (γ_d det-growth tie): a.e. γ_d = ↑Γ_d⁺, and the genuine log⁺|det| growth when positive.

-- Issue #6 (genuine-log EReal exponent): the kernel/volume-collapse −∞ stratum hook (Quas/Raghunathan).

-- Issue #6 (kernel stratum): the measurable −∞ volume-collapse set {x | γ_d^log = ⊥}.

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

-- Issue #6 (rank filtration data): the cocycle rank and its non-increasing rank-drop.

/-- info: 'ErgodicTheory.cocycleRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleRank

/-- info: 'ErgodicTheory.cocycleRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleRank_le

/-- info: 'ErgodicTheory.cocycleRank_add_le_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleRank_add_le_min

-- Issue #6 (filtration flag): the cocycle kernel submodule grows monotonically along the orbit.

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

-- Issue #6 (filtration flag bottom): the eventual (stabilized) cocycle kernel.

/-- info: 'ErgodicTheory.cocycleKer_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycleKer_mono

/-- info: 'ErgodicTheory.eventualKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.eventualKer

/-- info: 'ErgodicTheory.finrank_eventualKer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.finrank_eventualKer_le

-- Issue #6 (filtration flag equivariance): A_x maps the eventual kernel forward along T.

/-- info: 'ErgodicTheory.mapsTo_cocycleKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.mapsTo_cocycleKer

/-- info: 'ErgodicTheory.eventualKer_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.eventualKer_equivariant

-- Issue #6 (measurable flag): determinantal rank measurability — the full-rank stratum.

/-- info: 'Matrix.rank_eq_card_iff_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Matrix.rank_eq_card_iff_det_ne_zero

/-- info: 'ErgodicTheory.measurable_minor_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_minor_det

/-- info: 'ErgodicTheory.measurableSet_cocycleRank_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_cocycleRank_eq_full

-- Issue #6 (rank measurability): minor-nonsingular ⟹ rank ≥ r (easy direction).

/-- info: 'Matrix.le_rank_of_submatrix_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Matrix.le_rank_of_submatrix_det_ne_zero

-- Issue #6 (measurable flag CLOSURE): rank = max nonsingular minor ⟹ the rank function is measurable.

/-- info: 'Matrix.le_rank_iff_exists_submatrix_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Matrix.le_rank_iff_exists_submatrix_det_ne_zero

/-- info: 'ErgodicTheory.measurableSet_le_cocycleRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSet_le_cocycleRank

/-- info: 'ErgodicTheory.measurable_cocycleRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_cocycleRank

-- Issue #6 (measurable dimension data — CLOSED): eventual rank + eventual-kernel dimension measurable.

/-- info: 'ErgodicTheory.measurable_eventualRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_eventualRank

/-- info: 'ErgodicTheory.eventualKerDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.eventualKerDim

/-- info: 'ErgodicTheory.measurable_eventualKerDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_eventualKerDim

-- Issue #6 (singular kernel graph): measurable graph of the eventual-kernel subspace family.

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

-- Issue #6 (singular kernel projector): Euclidean Gram spectral projector onto the cocycle kernel.

/-- info: 'ErgodicTheory.orthProjMatrix_cocycleKerEuclid_eq_spectralProjector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.orthProjMatrix_cocycleKerEuclid_eq_spectralProjector

/-- info: 'ErgodicTheory.measurable_orthProjMatrix_cocycleKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_orthProjMatrix_cocycleKer

-- Issue #6 (singular eventual-kernel projector): limit projector onto the eventual kernel.

/-- info: 'ErgodicTheory.measurable_orthProjMatrix_eventualKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_orthProjMatrix_eventualKer

/-- info: 'ErgodicTheory.measurableSubspace_eventualKer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSubspace_eventualKer

-- Issue #6 (sublevel slow-space stratum): the per-step, per-threshold Gram sublevel spectral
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

-- Two-sided splitting, Phase 0 (backward generator / cocycle infrastructure).

/-- info: 'ErgodicTheory.cocycle_backwardGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cocycle_backwardGen

-- Two-sided splitting, P1 (forward dimension formula) and P7 (intersection measurability).

/-- info: 'ErgodicTheory.ae_finrank_vslow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_finrank_vslow

/-- info: 'ErgodicTheory.MeasurableSubspace.inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.MeasurableSubspace.inf

/-- info: 'ErgodicTheory.tendsto_pow_orthProj_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_pow_orthProj_inf

-- Two-sided splitting, P2 (strong one-sided export with the dimension formula).

/-- info: 'ErgodicTheory.oseledets_filtration_dims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_filtration_dims

-- Two-sided splitting, P3 (Kingman means identification — load-bearing new analytic lemma).

/-- info: 'ErgodicTheory.tendsto_kingman_ergodic_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_kingman_ergodic_means

-- Two-sided splitting, P6 (exponent reflection: backward spectrum = -forward reversed).

/-- info: 'ErgodicTheory.sum_mu0_eq_neg_sum_lam0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.sum_mu0_eq_neg_sum_lam0

/-- info: 'ErgodicTheory.reflect_of_counting_and_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.reflect_of_counting_and_sum

/-- info: 'ErgodicTheory.expEnum_eq_neg_rev_of_counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.expEnum_eq_neg_rev_of_counting

-- Two-sided splitting, P4a (backward-orbit restricted envelope; analytic heart).

/-- info: 'ErgodicTheory.isSubadditiveCocycle_restLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.isSubadditiveCocycle_restLog

/-- info: 'ErgodicTheory.restLog_eq_on_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restLog_eq_on_good

/-- info: 'ErgodicTheory.restLog_backward_kingman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restLog_backward_kingman

-- Two-sided splitting, P4b (restricted Kingman constant = λᵢ; backward envelope).

/-- info: 'ErgodicTheory.restricted_const_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.restricted_const_eq

-- Two-sided splitting, P5 (transversality crux + counting bound).

/-- info: 'ErgodicTheory.ae_crux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_crux

/-- info: 'ErgodicTheory.ae_counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_counting

/-- info: 'ErgodicTheory.inf_eq_bot_of_neg_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.inf_eq_bot_of_neg_sum

-- Two-sided splitting, P8 (the headline theorem: invariant direct-sum decomposition).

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

-- Continuous-flow MET, P0 (flow + cocycle reduction identity).

/-- info: 'ErgodicTheory.MeasurePreservingFlow.natCast_eq_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.MeasurePreservingFlow.natCast_eq_iterate

/-- info: 'ErgodicTheory.FlowCocycle.toCocycle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.FlowCocycle.toCocycle_eq

-- Continuous-flow MET, P2 (reduction to the discrete theorem at the time-1 map).

/-- info: 'ErgodicTheory.exists_isOseledetsFiltration_timeOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exists_isOseledetsFiltration_timeOne

-- Continuous-flow MET, P1 (between-times sandwich: integer-time → continuous-time growth).

/-- info: 'ErgodicTheory.ae_tendsto_flowError_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_tendsto_flowError_zero

/-- info: 'ErgodicTheory.tendsto_log_norm_atTop_of_discrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_log_norm_atTop_of_discrete

-- Continuous-flow MET, P3a (flow-equivariance machinery: fixed-time sublinearity, limsup shift).

/-- info: 'ErgodicTheory.ae_tendsto_logNorm_fixedTime_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_tendsto_logNorm_fixedTime_zero

/-- info: 'ErgodicTheory.glim_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.glim_shift

/-- info: 'ErgodicTheory.ae_flow_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_flow_equivariant

-- Continuous-flow MET, P3b (the headline theorem: flow-equivariant filtration, continuous-time growth).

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

-- Issue #1: constant-cocycle Lyapunov exponents (specialization to a constant generator `A ≡ M`).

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

/-- info: 'ErgodicTheory.exponents_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exponents_const

-- Issue #2: derivative (tangent) cocycle of a differentiable self-map.

/-- info: 'ErgodicTheory.chainRule_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.chainRule_cocycle

/--
info: 'ErgodicTheory.oseledets_filtration_derivativeCocycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErgodicTheory.oseledets_filtration_derivativeCocycle

-- Issue #3: concrete worked examples (doubling map, irrational rotation, Arnold cat-map matrix).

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

-- Issue #4 (foundation): Shannon entropy of a finite measurable partition (toward KS entropy).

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

-- Issue #5 (measure layer): the suspension invariant-measure foundation.

/-- info: 'ErgodicTheory.measurePreserving_shear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurePreserving_shear

/-- info: 'ErgodicTheory.measurePreserving_suspensionGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurePreserving_suspensionGen

/-- info: 'ErgodicTheory.measure_suspensionDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measure_suspensionDomain

-- Issue #4 (entropy layer): T-invariance of partition entropy (toward the Fekete h(α,T) limit).

/-- info: 'ErgodicTheory.Entropy.entropy_comp_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_comp_preimage

-- Issue #4 (entropy subadditivity): H(α∨β) ≤ H(α)+H(β) — the gate to the Fekete h(α,T) limit.

/-- info: 'ErgodicTheory.Entropy.MeasurePartition.measure_eq_sum_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.MeasurePartition.measure_eq_sum_inter

/-- info: 'ErgodicTheory.Entropy.sum_negMulLog_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.sum_negMulLog_le

/-- info: 'ErgodicTheory.Entropy.entropy_join_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_join_le

-- Issue #4 (pullback partition): the T⁻¹ partition and the T-invariance of its entropy.

/-- info: 'ErgodicTheory.Entropy.entropy_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_pullback

-- Issue #4 (Fekete limit): the flat Fin-indexed KS join, its subadditive entropy sequence, and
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

-- Issue #4 (KS entropy bounds): h(α,T) ≥ 0 and h(α,T) ≤ H(α).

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

-- Issue #4 (KS entropy of the system): h(T) = ⨆_α h(α,T) as an EReal supremum.

/-- info: 'ErgodicTheory.Entropy.ksEntropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropy

/-- info: 'ErgodicTheory.Entropy.le_ksEntropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.le_ksEntropy

/-- info: 'ErgodicTheory.Entropy.ksEntropy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropy_nonneg

-- Issue #4 (KS entropy property): the Fekete inf bound h(α,T) ≤ ksEntropySeq n / n.

/-- info: 'ErgodicTheory.Entropy.bddBelow_ksEntropySeq_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.bddBelow_ksEntropySeq_div

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_le_ksEntropySeq_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_le_ksEntropySeq_div

-- Issue #4 (dynamical subadditivity): h(α∨β,T) ≤ h(α,T) + h(β,T).

/-- info: 'ErgodicTheory.Entropy.joinPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.joinPartition

/-- info: 'ErgodicTheory.Entropy.ksEntropySeq_join_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropySeq_join_le

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_join_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_join_le

-- Issue #4 (entropy refinement-monotonicity): h(α,T) ≤ h(α∨β,T).

/-- info: 'ErgodicTheory.Entropy.entropy_le_entropy_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.entropy_le_entropy_join

/-- info: 'ErgodicTheory.Entropy.ksEntropyPartition_le_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.ksEntropyPartition_le_join

-- Issue #5 (quotient layer): the suspension space and its invariant probability measure.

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

-- Issue #5 (flow layer): the suspension flow ζ_t (descent of the vertical translation) on Xᵗ.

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

-- Issue #5 (flow measure-preservation): the suspension flow is a measure-preserving flow.

/-- info: 'ErgodicTheory.measurePreserving_suspensionFlowMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurePreserving_suspensionFlowMap

/-- info: 'ErgodicTheory.suspensionFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionFlow

-- Issue #5 (transfer core): the return-time exponent log‖A⁽ⁿ⁾‖ / τ⁽ⁿ⁾ → λ / ∫τ.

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

-- Issue #5 (top-exponent transfer): the MET top exponent transfers as λ_top / ∫τ.

/-- info: 'ErgodicTheory.IsOseledetsFiltration.returnTime_tendsto_topExponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.IsOseledetsFiltration.returnTime_tendsto_topExponent

-- Issue #5 (flow cocycle core): the return-indexed suspension cocycle and its multiplicativity.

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

-- Issue #5 (special-flow lap counter): return times diverge, and the first-passage lap count N(t,x).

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

-- Issue #5 (flow cocycle on the section): Ψ_t = A^(lapCount t) and the return identity.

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

-- Issue #5 (cover extension): lapCount monotone + the off-section lap-count additivity.

/-- info: 'ErgodicTheory.lapCount_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_mono

/-- info: 'ErgodicTheory.lapCount_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_unique

/-- info: 'ErgodicTheory.lapCount_returnTime_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_returnTime_add

-- Issue #5 (cover flow cocycle): the X×ℝ cover cocycle + its section return-boundary identity.

/-- info: 'ErgodicTheory.coverCocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle

/-- info: 'ErgodicTheory.coverCocycle_section_returnTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_section_returnTime

-- Issue #5 (descent): the one-lap height reduction and its operator-norm bound.

/-- info: 'ErgodicTheory.coverCocycle_one_lap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_one_lap

-- Issue #5 (flow exponent bridge): cover-cocycle norm = base norm at return times.

/-- info: 'ErgodicTheory.coverCocycle_returnTime_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_returnTime_eq

/-- info: 'ErgodicTheory.coverCocycle_returnTime_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_returnTime_opNorm_le

-- Issue #5 (HEADLINE): the special-flow Lyapunov exponent along returns = λ_base / ∫τ.

/-- info: 'ErgodicTheory.coverCocycle_returnTime_tendsto_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_returnTime_tendsto_exponent

/-- info: 'ErgodicTheory.IsOseledetsFiltration.coverCocycle_returnTime_tendsto_topExponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.IsOseledetsFiltration.coverCocycle_returnTime_tendsto_topExponent

-- Issue #5 (special-flow structure): the flow cocycle is constant = A^(n) between returns.

/-- info: 'ErgodicTheory.coverCocycle_const_between_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_const_between_returns

-- Issue #5 (full-time reduction): flow-cocycle norm = base norm at the lap count + the sandwich.

/-- info: 'ErgodicTheory.coverCocycle_norm_eq_lapCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_norm_eq_lapCount

/-- info: 'ErgodicTheory.log_coverCocycle_div_eq_lapCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.log_coverCocycle_div_eq_lapCount

-- Issue #5 (HEADLINE closure): full-time special-flow exponent = λ_base/∫τ under a bounded roof.

/-- info: 'ErgodicTheory.lapCount_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_tendsto_atTop

/-- info: 'ErgodicTheory.lapCount_returnTime_div_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.lapCount_returnTime_div_tendsto_one

/-- info: 'ErgodicTheory.coverCocycle_tendsto_exponent_of_bddRoof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_tendsto_exponent_of_bddRoof

-- Issue #5 (suspension bridge): the cross-section embedding + gluing + section-image exponent.

/-- info: 'ErgodicTheory.suspensionMk_roof_eq_section_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.suspensionMk_roof_eq_section_base

/-- info: 'ErgodicTheory.measurable_suspensionSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurable_suspensionSection

/-- info: 'ErgodicTheory.coverCocycle_tendsto_exponent_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_tendsto_exponent_section

-- Issue #5 (suspension disintegration): base-a.e. → μ̂-a.e. transfer to the suspension measure.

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

-- Issue #5 (suspension growth-rate descent): orbit re-basing + two-sided bounded op-norm discrepancy.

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

-- Issue #5 (exponent descent): orbit re-basing has bounded log-norm discrepancy ⟹ same exponent.

/-- info: 'ErgodicTheory.norm_pos_of_isUnit_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.norm_pos_of_isUnit_det

/-- info: 'ErgodicTheory.coverCocycle_suspensionAct_log_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_suspensionAct_log_discrepancy

/-- info: 'ErgodicTheory.coverCocycle_suspensionAct_tendsto_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coverCocycle_suspensionAct_tendsto_exponent

-- Issue #5 (flow exponent on the space): the well-defined suspension-space flow exponent predicate.

/-- info: 'ErgodicTheory.HasFlowExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.HasFlowExponent

/-- info: 'ErgodicTheory.tendsto_exponent_iff_of_suspensionAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_exponent_iff_of_suspensionAct

/-- info: 'ErgodicTheory.hasFlowExponent_of_suspensionAct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.hasFlowExponent_of_suspensionAct

-- Issue #5 (flow exponent value): the section flow exponent + the μ̂-a.e. flow-exponent statement.

/-- info: 'ErgodicTheory.tendsto_coverCocycle_exponent_of_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_coverCocycle_exponent_of_section

/-- info: 'ErgodicTheory.ae_suspensionMeasure_hasFlowExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_suspensionMeasure_hasFlowExponent

-- Issue #5 (quotient-image measurability): discharge the `hmeas` quotient-image hypothesis.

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

-- Issue #5 (unconditional space-level exponent): `hmeas` discharged + tied to the genuine flow.

/-- info: 'ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_unconditional

/-- info: 'ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_flowOrbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_flowOrbit

-- Issue #5 (hPmeas discharged): cover-cocycle convergence-set measurability ⇒ fully unconditional
-- space-level special-flow exponent (only `Measurable A` assumed, no convergence-set hypothesis).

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

-- Issue #6 (det-free singular infra): subspace-convergence tool + per-direction EReal exponent.

/-- info: 'ErgodicTheory.cauchySeq_of_summable_subspaceDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.cauchySeq_of_summable_subspaceDist

/-- info: 'ErgodicTheory.exists_tendsto_orthProjMatrix_of_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.exists_tendsto_orthProjMatrix_of_summable

-- Issue #4 (honest sharpening): positive-part singular-value product identity + minimal atom-count
-- restatement of the Margulis–Ruelle reduction. The geometric `hgeo`/`hcount` input stays an explicit
-- open hypothesis (smooth-ergodic-theory wall); nothing axiomatized.

/-- info: 'ErgodicTheory.Entropy.sum_posLog_singularValues_toEuclideanLin_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.Entropy.sum_posLog_singularValues_toEuclideanLin_eq

-- Issue #6 (det-free genuine singular Lyapunov spectrum): the −∞-aware per-direction exponent is
-- deterministically antitone + measurable + a.e. finite; cut-threshold ladder for the slow-space flag.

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

-- Issue #6 (genuine singular spectrum is a.e. CONSTANT, det-free) + the missing Horn singular-value
-- inequality σ_k(g∘f) ≤ σ_k(g)·‖f‖ built en route.

/-- info: 'ErgodicTheory.singularValues_comp_le_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.singularValues_comp_le_opNorm

/-- info: 'ErgodicTheory.singularSpectralValue_invariant_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.singularSpectralValue_invariant_ae

/-- info: 'ErgodicTheory.ae_singularSpectralValue_eq_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.ae_singularSpectralValue_eq_const

-- Issue #6 (singular slow-space step + structural reduction of V_j convergence to one summability input).

/-- info: 'ErgodicTheory.measurableSubspace_vSlowSingularStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.measurableSubspace_vSlowSingularStep

/-- info: 'ErgodicTheory.vSlowSingularStep_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.vSlowSingularStep_antitone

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

-- Issue #6 (algebraic forward filtration): the lambdaBar sublevel as a submodule, antitone + equivariant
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

-- Issue #6 (migrated headline): the a.e.-measurable forward Lyapunov projector of the singular
-- MET, from the measurable graph via universal measurability of analytic sets (Lusin/Choquet).

-- Issue #6 upstream candidate: every analytic set in a standard Borel space is universally
-- measurable (NullMeasurableSet for every s-finite measure), via Choquet capacitability.

/-- info: 'MeasureTheory.AnalyticSet.nullMeasurableSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MeasureTheory.AnalyticSet.nullMeasurableSet

-- Margulis–Ruelle inequality h(T) ≤ ∑ λᵢ⁺ for a C¹ map of Euclidean space and an ergodic measure
-- with compact support, together with the proved counting steps.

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

-- Issue #4 upstream candidate: Mañé's Lemma 12.5, the covering number bounded by Haar volume of
-- the closed thickening on Euclidean space.

/-- info: 'ErgodicTheory.coveringNumber_le_addHaar_div_of_addHaar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coveringNumber_le_addHaar_div_of_addHaar_le

-- Issue #4: the sharp anisotropic one-step covering count of a linear image of a ball, by the
-- positive-part singular-value product (the geometric heart of the sharp track).

/-- info: 'ErgodicTheory.coveringCount_image_ball_le_volProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.coveringCount_image_ball_le_volProd

-- The orbit growth rate (1/n) log ∏ max(1, σᵢ) → ∑ λᵢ⁺, a.e.

/-- info: 'ErgodicTheory.tendsto_log_matVolProd_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErgodicTheory.tendsto_log_matVolProd_cocycle

-- MET enhancements campaign: #1-#6 closures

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

-- Conditional / relative entropy + Abramov–Rokhlin (issue #13).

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

-- Issue #13: W3 DISCHARGED — the moving-index Cesàro/martingale limit (blocking + the fixed-partition
-- Lévy theorem) and the resulting UNCONDITIONAL Abramov–Rokhlin addition formula under a base generator.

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

-- Krieger's finite generator theorem (unconditional), its coding step and stage lemma, and the
-- supporting infrastructure: Rokhlin towers, pointwise Shannon–McMillan–Breiman, name count.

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

/-- info: 'ErgodicTheory.Krieger.lintegral_condInfoMaxFun_le_of_layer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Krieger.lintegral_condInfoMaxFun_le_of_layer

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

-- Issue #16 — coarse-grained multifractal analysis. The finite-resolution core (generalized
-- partition function `Z_q`, Rényi dimensions `D_q`, the singularity spectrum `f(α)`) and its
-- measure / flow layer, all sorry-free and depending only on the standard axioms.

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

/-! ### Issue #19 — the chaotic Bernoulli-suspension flow object
(positive metric entropy + a non-uniform ergodic invariant measure on which `D_q` is `q`-dependent) -/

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

/-- info: 'ErgodicTheory.Multifractal.isHeterogeneous_bernSuspensionWitness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.isHeterogeneous_bernSuspensionWitness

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

/-! ### Issue #19 — ergodicity of the constant-roof Bernoulli suspension flow
(the full `ℝ`-flow is ergodic iff the base shift is; its time-`1` map is honestly NOT ergodic) -/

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

/-! ### Issue #19 ext — two-sided Bernoulli ergodicity (keystone) + UNCONDITIONAL flow ergodicity -/

/-- info: 'ErgodicTheory.Multifractal.ergodic_biShiftEquiv_bernZ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ergodic_biShiftEquiv_bernZ

/-- info: 'ErgodicTheory.Multifractal.ergodic_bernSuspensionFlow_uncond' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Multifractal.ergodic_bernSuspensionFlow_uncond

/-! ### Issue #20 — two-sided / invertible Kolmogorov–Sinai generator theorem
(keystone), the two-sided-generating Bernoulli partition, the system-entropy unlock
`ksEntropy(bernZ) = Hnu`, and the constant-roof suspension `StandardBorelSpace`. -/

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

/-! ### Issue #20 fibre — product/skew entropy `h(T×id)=h(T)` (Walters Thm 4.23) and the
unconditional Category-C unlock: the constant-roof Bernoulli suspension time-`1` map has
metric entropy `Hnu`. -/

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

/-! ### Issue #21 — the literal conditional-fibre entropy of the constant-roof Bernoulli
suspension vanishes (`condKsEntropy(time-1 | base factor) = 0`), via the conditional Le Maître
chain: the A0 chain-rule keystone, the conditional frozen-product vanishing `h(T×id | fst) = 0`
(D), and conjugacy invariance of the conditional KS entropy (E2). -/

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

/-! ### Issue #23 — finite-dimensional operator entropy (foundations)
`DensityMatrix` / `vonNeumannEntropy`, the partial trace as a positive trace-preserving map,
the Kronecker spectrum, and the scalar Klein inequality. -/

/-- info: 'ErgodicTheory.OperatorEntropy.vonNeumannEntropy_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.vonNeumannEntropy_nonneg

/-- info: 'ErgodicTheory.OperatorEntropy.trace_partialTraceRight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.trace_partialTraceRight

/-- info: 'ErgodicTheory.OperatorEntropy.PosSemidef.partialTraceRight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.PosSemidef.partialTraceRight

/-- info: 'ErgodicTheory.OperatorEntropy.eigenvalues_kronecker_multiset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.eigenvalues_kronecker_multiset

/-- info: 'ErgodicTheory.OperatorEntropy.klein_scalar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.klein_scalar

/-! Issue #23 assembly — von Neumann entropy additivity & subadditivity, and the
`DensityMatrix`-level Kronecker / partial-trace maps. -/

/-- info: 'ErgodicTheory.OperatorEntropy.DensityMatrix.kron' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.DensityMatrix.kron

/-- info: 'ErgodicTheory.OperatorEntropy.DensityMatrix.partialTraceRight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.DensityMatrix.partialTraceRight

/-- info: 'ErgodicTheory.OperatorEntropy.vonNeumannEntropy_additive_kronecker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.vonNeumannEntropy_additive_kronecker

/-- info: 'ErgodicTheory.OperatorEntropy.vonNeumannEntropy_subadditive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.vonNeumannEntropy_subadditive

/-! Issue #23 — Left-handed partial-trace mirror guards (symmetry with the Right-handed ones). -/

/-- info: 'ErgodicTheory.OperatorEntropy.trace_partialTraceLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.trace_partialTraceLeft

/-- info: 'ErgodicTheory.OperatorEntropy.PosSemidef.partialTraceLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.PosSemidef.partialTraceLeft

/-- info: 'ErgodicTheory.OperatorEntropy.DensityMatrix.partialTraceLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.DensityMatrix.partialTraceLeft

/-! ### Issue #24 — ALF quantum dynamical entropy (construction)
Diagonal von Neumann entropy bridge, the partition-of-unity telescoping, the correlation
density matrix, and the `alfDynamicalEntropy` itself. -/

/-- info: 'ErgodicTheory.OperatorEntropy.vonNeumannEntropy_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.vonNeumannEntropy_diagonal

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.sum_refine_conjTranspose_mul_refine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.sum_refine_conjTranspose_mul_refine

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.corrMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.corrMatrix

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfDynamicalEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfDynamicalEntropy

/-! ### Issue #24 — ALF abelian-corner theorem (the headline)
The quantum dynamical entropy restricted to the abelian (diagonal) corner equals the classical
Kolmogorov–Sinai entropy of the induced measure-preserving permutation system. -/

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropyPartition_eq_ksEntropyPartition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropyPartition_eq_ksEntropyPartition

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfDynamicalEntropyAbelian_eq_ksEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfDynamicalEntropyAbelian_eq_ksEntropy

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.ksEntropy_le_alfDynamicalEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.ksEntropy_le_alfDynamicalEntropy

-- The substantive per-resolution identity behind the abelian-corner collapse (non-vacuous:
-- positive at finite `n`, unlike the rate equality which is `0` for a finite permutation).
/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_eq_ksEntropySeq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_eq_ksEntropySeq

/-! ### Issue #22 — Umegaki relative entropy (feasible foundations layer)
Klein-inequality nonnegativity of the relative entropy, its vanishing on the diagonal,
unitary-conjugation invariance, and the DPI/no-recovery-section corollary (whose
data-processing input is an explicit hypothesis, the Lieb-gated piece staying out). -/

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_nonneg

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_self_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_self_eq_zero

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_conj_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_conj_invariant

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropyReal_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropyReal_nonneg

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_eq_top_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_eq_top_iff

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_eq_traceLog' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_eq_traceLog

/-- info: 'ErgodicTheory.OperatorEntropy.DensityMatrix.SupportLE.kraus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.DensityMatrix.SupportLE.kraus

/-- info: 'ErgodicTheory.OperatorEntropy.no_monotone_section_of_strict_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.no_monotone_section_of_strict_drop

/-- info: 'ErgodicTheory.OperatorEntropy.petz_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petz_recovery

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.operatorConvexOn_neg_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.operatorConvexOn_neg_log

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_additive_kronecker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_additive_kronecker

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_ancilla_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_ancilla_invariant

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_embed_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_embed_invariant

/-- info: 'ErgodicTheory.OperatorEntropy.stinespring_relEntropy_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.stinespring_relEntropy_monotone

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_eq_traceLog' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_eq_traceLog

/-- info: 'ErgodicTheory.OperatorEntropy.KrausChannel.adj_hsAdjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.KrausChannel.adj_hsAdjoint

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.exists_unitary_firstBlockCol' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.exists_unitary_firstBlockCol

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.hpj_affine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.hpj_affine

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.hpj_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.hpj_isometry

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.operatorPerspective_jointly_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.operatorPerspective_jointly_convex

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.relEntropyMat_jointly_convex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.relEntropyMat_jointly_convex

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.relEntropyMonotone_partialTrace_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.relEntropyMonotone_partialTrace_faithful

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.twirl_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.twirl_sum

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.relEntropyMonotone_partialTrace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.relEntropyMonotone_partialTrace

/-- info: 'ErgodicTheory.OperatorEntropy.cfc_isometry_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.cfc_isometry_conj

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_isometryConj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_isometryConj

/-- info: 'ErgodicTheory.OperatorEntropy.tendsto_trace_mul_cfc_log_regularize' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.tendsto_trace_mul_cfc_log_regularize

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_partialTraceRight_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_partialTraceRight_le

/-- info: 'ErgodicTheory.OperatorEntropy.KrausChannel.relEntropy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.KrausChannel.relEntropy_le

/-- info: 'ErgodicTheory.OperatorEntropy.KrausChannel.isRelEntropyMonotone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.KrausChannel.isRelEntropyMonotone

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_kron_ancilla' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_kron_ancilla

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_stinespring_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_stinespring_le

/-- info: 'ErgodicTheory.OperatorEntropy.KrausChannel.no_recovery_of_strict_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.KrausChannel.no_recovery_of_strict_drop

/-- info: 'ErgodicTheory.OperatorEntropy.KrausChannel.relEntropy_eq_of_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.KrausChannel.relEntropy_eq_of_recovery

/-- info: 'ErgodicTheory.OperatorEntropy.petzChannel_toMat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petzChannel_toMat

/-- info: 'ErgodicTheory.OperatorEntropy.petz_recovery_imp_relEntropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petz_recovery_imp_relEntropy_eq

/-- info: 'ErgodicTheory.OperatorEntropy.monotonicity_relEntropy_under_stinespring' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.monotonicity_relEntropy_under_stinespring

/-- info: 'ErgodicTheory.OperatorEntropy.no_section_of_strict_relEntropy_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.no_section_of_strict_relEntropy_drop

/-- info: 'ErgodicTheory.OperatorEntropy.no_stinespring_section_of_strict_relEntropy_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.no_stinespring_section_of_strict_relEntropy_drop

/-- info: 'ErgodicTheory.OperatorEntropy.petz_recovery_implies_equality' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petz_recovery_implies_equality

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.petz_equality_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.petz_equality_recovery

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.petz_equality_recovery_general' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.petz_equality_recovery_general

/-- info: 'ErgodicTheory.OperatorEntropy.petz_recovery_iff_of_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petz_recovery_iff_of_faithful

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropyReal_mix_eq_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropyReal_mix_eq_of_eq

/-- info: 'ErgodicTheory.OperatorEntropy.petz_equality_recovery_of_faithful_ref' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petz_equality_recovery_of_faithful_ref

/-- info: 'ErgodicTheory.OperatorEntropy.petz_recovery_iff_of_faithful_ref' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petz_recovery_iff_of_faithful_ref

/-- info: 'ErgodicTheory.OperatorEntropy.petz_equality_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petz_equality_recovery

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_eq_of_petz_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_eq_of_petz_recovery

/-- info: 'ErgodicTheory.OperatorEntropy.petz_recovery_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petz_recovery_iff

/-- info: 'ErgodicTheory.OperatorEntropy.KrausChannel.petz_compress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.KrausChannel.petz_compress

/-- info: 'ErgodicTheory.OperatorEntropy.KrausChannel.suppProj_mul_K_suppIso' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.KrausChannel.suppProj_mul_K_suppIso

/-- info: 'ErgodicTheory.OperatorEntropy.KrausChannel.compress_toDM_posDef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.KrausChannel.compress_toDM_posDef

/-- info: 'ErgodicTheory.OperatorEntropy.DensityMatrix.eq_compress_of_ker' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.DensityMatrix.eq_compress_of_ker

/-- info: 'ErgodicTheory.OperatorEntropy.cfc_blk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.cfc_blk

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropyMat_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropyMat_smul

/-- info: 'ErgodicTheory.OperatorEntropy.petz_eq_conjSqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petz_eq_conjSqrt

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.intertwinesIt_imp_recovery' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.intertwinesIt_imp_recovery

/-- info: 'ErgodicTheory.OperatorEntropy.Lieb.partialTrace_equality_imp_intertwinesIt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.Lieb.partialTrace_equality_imp_intertwinesIt

/-! ### Issues #25 + #26 — literal-Kraus partial traces and the finite-dimensional ALF collapse
The explicit block-inclusion Kraus form of the partial traces (#25); the entropy-rank maximum-entropy
bound and the non-idempotent strict positivity; the Gram-factorisation rank bound of the ALF
correlation matrix; the finite-dimensional vanishing of the ALF entropy rate with its
abelian-corner / KS-entropy consequences; the abelian Fekete well-definedness; and the explicit
counterexample to subadditivity of the ALF entropy sequence (#26). -/

/-- info: 'ErgodicTheory.OperatorEntropy.partialTraceRight_eq_kraus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.partialTraceRight_eq_kraus

/-- info: 'ErgodicTheory.OperatorEntropy.partialTraceLeft_eq_kraus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.partialTraceLeft_eq_kraus

/-- info: 'ErgodicTheory.OperatorEntropy.sum_conjTranspose_mul_krausInclusionRight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.sum_conjTranspose_mul_krausInclusionRight

/-- info: 'ErgodicTheory.OperatorEntropy.krausInclusionRight_mul_conjTranspose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.krausInclusionRight_mul_conjTranspose

/-- info: 'ErgodicTheory.OperatorEntropy.krausInclusionLeft_mul_conjTranspose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.krausInclusionLeft_mul_conjTranspose

/-- info: 'ErgodicTheory.OperatorEntropy.sum_conjTranspose_mul_krausInclusionLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.sum_conjTranspose_mul_krausInclusionLeft

/-- info: 'ErgodicTheory.OperatorEntropy.vonNeumannEntropy_le_log_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.vonNeumannEntropy_le_log_rank

/-- info: 'ErgodicTheory.OperatorEntropy.vonNeumannEntropy_le_log_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.vonNeumannEntropy_le_log_card

/-- info: 'ErgodicTheory.OperatorEntropy.vonNeumannEntropy_pos_of_sq_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.vonNeumannEntropy_pos_of_sq_ne

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.corrVal_eq_conjTranspose_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.corrVal_eq_conjTranspose_mul_self

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.rank_corrVal_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.rank_corrVal_le

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_le_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_le_log

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropyPartition_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropyPartition_eq_zero

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.isBoundedUnder_alfEntropySeq_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.isBoundedUnder_alfEntropySeq_div

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropyRateInf_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropyRateInf_eq_zero

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropyPartition_eq_rateInf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropyPartition_eq_rateInf

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropyRateInf_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropyRateInf_nonneg

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.tendsto_alfEntropySeq_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.tendsto_alfEntropySeq_div

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfDynamicalEntropy_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfDynamicalEntropy_eq_zero

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfDynamicalEntropyAbelianFull_eq_ksEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfDynamicalEntropyAbelianFull_eq_ksEntropy

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfDynamicalEntropyAbelian_le_full' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfDynamicalEntropyAbelian_le_full

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.ksEntropy_eq_alfDynamicalEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.ksEntropy_eq_alfDynamicalEntropy

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.tendsto_alfEntropyPartition_abelian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.tendsto_alfEntropyPartition_abelian

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.subadditive_vonNeumannEntropy_corrMatrix_abelian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.subadditive_vonNeumannEntropy_corrMatrix_abelian

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.not_subadditive_alf_entropySeq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.not_subadditive_alf_entropySeq

-- Issue #30 (cat-map suspension flow carries the base's derivative cocycle): the four headlines of
-- `ErgodicTheory.Examples.CatMapSuspensionFlow`.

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

-- Issue #29 (Livšic cohomological rigidity): the abstract equivalence and its supporting steps.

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

-- Issue #29 (full-shift instance): the closing property, the dense orbit, and the rigidity tiers.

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

-- Issue #29 (headline full-shift Livšic equivalence, its `Fin m` form, and the corollaries).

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

/-! ### Issue #37 — representative-free flow exponent as a genuine `SuspensionSpace → ℝ` function -/

-- Issue #37 (signed-step closure + `Quotient.lift` descent of the special-flow exponent): the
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

/-! ### Issues #32 + #33 — Livšic II (two-sided shift, SFTs, cat map) + doubling instance -/

-- Issue #33 (smooth expanding doubling-map instance): the generic ergodic dense orbit, the rounding
-- closing property, the headline equivalence, and its obstruction/positive witnesses.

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

-- Issue #32 (one-sided subshift-of-finite-type tier): the unconditional `δ = 1/2` closing property,
-- the conditional equivalence, the safe-symbol dense orbit, and the golden-mean instance.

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

-- `goldenMean_proper` is a decidable non-membership fact, so it honestly needs only `[propext]`
-- (a strict subset of the standard set — no `Classical.choice`, no `Quot.sound`, no `sorryAx`).
/-- info: 'ErgodicTheory.goldenMean_proper' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.goldenMean_proper

-- Issue #32 (two-sided full-shift tier): the min-regime closing property, the bilateral dense orbit,
-- the headline equivalence, and the fully-supported-measure rigidity corollaries.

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

-- Issue #32 (cat-map instance): the summed exponential closing property, the headline Livšic
-- equivalence, and the constant-observable obstruction witness for Arnold's cat map on `T²`.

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

/-! ### Issue #36 — Livšic flow tier: periodic-orbit obstruction for suspension flows -/

-- The regularity-free flow coboundary and its generic periodic-orbit obstruction.

/-- info: 'ErgodicTheory.not_isFlowCoboundary_of_periodicOrbitIntegral_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.not_isFlowCoboundary_of_periodicOrbitIntegral_ne_zero

-- The suspension-flow landing: cross-section return, induced base coboundary, and both obstruction
-- tiers (induced periodic sum and flow-native closed-orbit integral) plus the bridge identity.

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

-- The per-lap identity feeding the bridge.

/-- info: 'ErgodicTheory.suspensionCoboundary_lap_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.suspensionCoboundary_lap_integral

-- The trivial inhabitant (zero observable is a flow coboundary) and the concrete non-vacuity
-- witness (the constant `1` is not a flow coboundary of the cat-map suspension flow).

/-- info: 'ErgodicTheory.isFlowCoboundary_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isFlowCoboundary_zero

/-- info: 'ErgodicTheory.CatMapToral.const_one_not_isFlowCoboundary_catSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.const_one_not_isFlowCoboundary_catSuspension
/-! ### Issues #35 + #38 — time-1 ergodicity (irrational constant roof) + suspension entropy descent -/

-- Issue #35 (time-1 ergodicity): strong mixing of the two-sided Bernoulli shift and the
-- eigenfunction-vanishing criterion feeding the Fourier/Parseval fibre argument, the twisted
-- eigenfunction relations, the per-fibre Parseval bridge and dichotomy, the abstract constant-roof
-- time-1 ergodicity, and its Bernoulli instantiation with the concrete `r := √2` non-vacuity witness.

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

-- Issue #47 (cat-map spectral rigidity): a measurable eigenfunction of the Arnold cat map with a
-- unimodular eigenvalue `≠ 1` vanishes a.e., and the time-`1` map of the constant-irrational-roof
-- cat-map suspension flow is ergodic (with the `r = √2` non-vacuity witness).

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

-- Issue #38 (suspension entropy descent): the entropy power rule `h(Tⁿ) = n·h(T)`, the time-`r`
-- rescaling conjugacy of the constant-roof suspension (its measurable equivalence, invariant-measure
-- transport, and the `h(ζ^{(r)}_r) = Hnu` seal), and the flow-homogeneity descent giving the
-- time-1 entropy `h(ζ^{(r)}_1) = Hnu / r` for rational `r`.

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

/-- info: 'ErgodicTheory.ksEntropy_bernConstSuspension_time_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_bernConstSuspension_time_one

/-- info: 'ErgodicTheory.ksEntropy_bernConstSuspension_time_one_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_bernConstSuspension_time_one_mul

/-! ### Issue #34 — measurable Livšic rigidity (unbounded tier) via the two-sided extension -/

-- The classical Lusin theorem (continuous-on-a-compact form), the consumer of the measurable tier.

/-- info: 'ErgodicTheory.lusin_continuousOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.lusin_continuousOn

-- The one-sided measurable-solution tier: uniqueness modulo constants and conditional regularity.

/-- info: 'ErgodicTheory.Livsic.aeCoboundary_unique_mod_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.aeCoboundary_unique_mod_const

/-- info: 'ErgodicTheory.Livsic.measurable_solution_ae_eq_holder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.Livsic.measurable_solution_ae_eq_holder

-- The two-sided natural-extension factor map and its transport properties (W1).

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

-- The past ⊗ future product structure of the two-sided Bernoulli measure (W2).

/-- info: 'ErgodicTheory.map_joinPF_bernZ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.map_joinPF_bernZ

-- The two symmetric essential-oscillation bounds (W3 stable, W4 unstable): Lusin + reverse Fatou.

/-- info: 'ErgodicTheory.stable_pair_osc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.stable_pair_osc

/-- info: 'ErgodicTheory.unstable_pair_osc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.unstable_pair_osc

-- The Fubini glue and the two-sided headline (W5): essential boundedness + clamp.

/-- info: 'ErgodicTheory.essBounded_of_measurable_aeCoboundary_biShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.essBounded_of_measurable_aeCoboundary_biShift

/-- info: 'ErgodicTheory.hasVanishingPeriodicSums_of_measurable_aeCoboundary_biShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.hasVanishingPeriodicSums_of_measurable_aeCoboundary_biShift

-- The one-sided descent and the full Katok–Hasselblatt 19.2.4 equivalence (W6).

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

/-! ### Issue #11 — Arsenin–Kunugui: compact-section projection + everywhere-Borel singular filtration -/

-- The descriptive-set-theory infrastructure: analytic-set closure lemmas (finite intersections,
-- unions, products), the generalized first separation theorem (Srivastava 4.6.1), and the
-- coanalytic weak-reduction theorem.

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

-- The issue #11 headline consumers: a measurable graph yields a measurable distance-to-fibre map,
-- the general measurable-graph → measurable-orthogonal-projection converter, and its specialization
-- to the singular λ̄-sublevel filtration (the everywhere-Borel singular filtration).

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

-- Issue #48: Ito's elementary proof of Abramov flow-entropy homogeneity, the finite-family join
-- comparison (Ito's Lemma, L2), the keystone suspension-flow measure-continuity, the per-partition
-- LUB Proposition, and the unconditional (irrational-roof allowed) Bernoulli time-1 entropy value.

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

/-- info: 'ErgodicTheory.ksEntropy_bernConstSuspension_time_one_irrational' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.ksEntropy_bernConstSuspension_time_one_irrational

/-! ### Issues #54/#55 — constant-roof suspension Livšic + cat-map toral mixing / rigidity -/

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

-- The cat-map constant-roof suspension-flow Livšic landing (both the equivalence and its
-- orbit-integral form) and the concrete `sin`-fibre coboundary witness.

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

-- The cat-map toral strong-mixing keystone and its eigenfunction-rigidity corollary (a measurable
-- eigenfunction of the cat map with a unimodular-`≠1` eigenvalue vanishes almost everywhere).

-- The `L²` correlation-decay keystone underlying the strong-mixing statement.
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

/-! ### Issues #52/#53 — cat-map entropy (Adler–Weiss) + quotient-level suspension FlowCocycle -/

-- Issue #52: the sharp Kolmogorov–Sinai entropy of the Arnold cat map,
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

-- Issue #53: the quotient-level suspension `FlowCocycle`.  The existential cohomology headline
-- (a measurable frame cocycle on the base cover is cohomologous to the pulled-back cover cocycle)
-- and the resulting a.e. quotient-orbit Lyapunov-exponent identity.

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

/-! ### Issue #62 — statistical laws for the cat map (correlation decay + limit theorems) -/

-- The tier-1 exponential correlation-decay headline for the Fourier-decay observable class, and
-- the Diophantine growth bound (`lemma_beta`) underlying the frequency-orbit escape estimate.

/-- info: 'ErgodicTheory.CatMapToral.catCorr_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.catCorr_decay

/-- info: 'ErgodicTheory.CatMapToral.lemma_beta' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.lemma_beta

-- The statistical-limit-law landings: Green–Kubo variance rate, finite-sample Chebyshev
-- concentration, and the suspension-flow correlation-decay transport.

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

/-! ### Issue #63 — Hölder Livšic for suspension flows (regularity) -/

-- The metric substrate on the suspension space: the `MetricSpace` structure whose topology is the
-- quotient topology, the resulting Polish-space fact, and the `5`-Lipschitz-in-time flow bound.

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

-- The variable-roof metric substrate: `embDistVar` is a genuine metric (triangle inequality and
-- separation).

/-- info: 'ErgodicTheory.embDistVar_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.embDistVar_triangle

/-- info: 'ErgodicTheory.embDistVar_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.embDistVar_eq_zero

-- The constant-roof Hölder suspension-flow Livšic equivalence (a Hölder flow observable is a Hölder
-- flow coboundary iff every periodic Birkhoff sum of its induced base observable vanishes), its
-- closed-orbit-integral form, and the cross-seam Hölder gluing keystone.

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

-- The cat-map suspension-flow Hölder Livšic landing (the equivalence and its orbit-integral form)
-- and the two non-vacuity witnesses: the `sin`-fibre Hölder coboundary and the constant-`1`
-- obstruction.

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

-- The variable-roof cat-map suspension-flow Hölder Livšic landing (the equivalence and its
-- zero-observable witness certifying the non-constant-roof hypothesis bundle is satisfiable).

/-- info: 'ErgodicTheory.CatMapToral.livsic_catVarRoofHolderFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.livsic_catVarRoofHolderFlow

/-- info: 'ErgodicTheory.CatMapToral.livsic_catVarRoofHolderFlow_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.CatMapToral.livsic_catVarRoofHolderFlow_witness

/-! ### Issue #58 — the depth-two symbolic tower on the Arnold cat lineage -/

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

-- The suspension-flow tower: packaged factor tower and the strict / positive flow-entropy pins.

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

/-! ### Issue #59 — the quantum seal: von Neumann / relative entropy and the non-commutative
certificate -/

-- Pure-state and maximally-mixed entropy identities and unitary invariance.

/-- info: 'ErgodicTheory.OperatorEntropy.vonNeumannEntropy_eq_zero_of_sq_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.vonNeumannEntropy_eq_zero_of_sq_eq

/-- info: 'ErgodicTheory.OperatorEntropy.vonNeumannEntropy_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.vonNeumannEntropy_conj

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_maximallyMixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_maximallyMixed

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_diagState' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_diagState

-- The dephasing quantum seal (general and faithful).

/-- info: 'ErgodicTheory.OperatorEntropy.quantum_seal_dephase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.quantum_seal_dephase

/-- info: 'ErgodicTheory.OperatorEntropy.quantum_seal_dephase_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.quantum_seal_dephase_faithful

-- The non-commutative certificate: abelian restriction is entropy-zero yet the seal sits strictly
-- above it, with no common canonical MASA / no diagonal-preserving dynamics.

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.cex_abelian_restriction_entropy_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.cex_abelian_restriction_entropy_zero

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.cex_strictly_above_abelian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.cex_strictly_above_abelian

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.qDynamics_seal_no_common_canonical_masa' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.qDynamics_seal_no_common_canonical_masa

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.not_preservesDiag_qDynamics' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.not_preservesDiag_qDynamics

/-! ### Issues #69/#70 — ALF rate engine, reservoir saturation, and the growing quantum world -/

/-- info: 'ErgodicTheory.rate_to_zero_of_cumulative_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.rate_to_zero_of_cumulative_bounded

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfCumulativeEntropy_le_reservoir' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfCumulativeEntropy_le_reservoir

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropySeq_bddAbove' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.alfEntropySeq_bddAbove

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.corrMatrix_pauliPartition_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.corrMatrix_pauliPartition_one

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_pauliPartition_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.vonNeumannEntropy_corrMatrix_pauliPartition_eq

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.MatStarEndo.trace_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.MatStarEndo.trace_map

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.MatStarEndo.surjective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.MatStarEndo.surjective

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.pauli_refine_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.pauli_refine_frame

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.corrMatrix_pauliPartition_mul_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.corrMatrix_pauliPartition_mul_self

/-- info: 'ErgodicTheory.OperatorEntropy.AlickiFannes.vonNeumannEntropy_of_mul_self_eq_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.AlickiFannes.vonNeumannEntropy_of_mul_self_eq_smul

/-- info: 'ErgodicTheory.OperatorEntropy.blockEntropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.blockEntropy_eq

/-- info: 'ErgodicTheory.OperatorEntropy.card_Qbits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.card_Qbits

/-- info: 'ErgodicTheory.OperatorEntropy.rhoPow_partialTraceLeft' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.rhoPow_partialTraceLeft

/-- info: 'ErgodicTheory.OperatorEntropy.blockEntropy_maximallyMixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.blockEntropy_maximallyMixed

/-- info: 'ErgodicTheory.OperatorEntropy.tendsto_blockEntropy_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.tendsto_blockEntropy_div

/-- info: 'ErgodicTheory.OperatorEntropy.blockEntropy_rhoR_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.blockEntropy_rhoR_pos

/-- info: 'ErgodicTheory.OperatorEntropy.blockEntropy_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.blockEntropy_pos

/-- info: 'ErgodicTheory.OperatorEntropy.blockEntropy_rate_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.blockEntropy_rate_pos

/-- info: 'ErgodicTheory.OperatorEntropy.dephaseKronId_toDM_kron' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.dephaseKronId_toDM_kron

/-- info: 'ErgodicTheory.OperatorEntropy.relEntropy_strict_drop_dephasing_kron' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.relEntropy_strict_drop_dephasing_kron

/-- info: 'ErgodicTheory.OperatorEntropy.quantum_seal_dephase_kron_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.quantum_seal_dephase_kron_faithful

/-- info: 'ErgodicTheory.OperatorEntropy.quantum_seal_dephase_kron' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.quantum_seal_dephase_kron

/-- info: 'ErgodicTheory.OperatorEntropy.rhoPow_posDef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.rhoPow_posDef



/-! ### Issue #71 — quantum Bernoulli shift and the finite modular clock -/

/-- info: 'ErgodicTheory.OperatorEntropy.appendQubit_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.appendQubit_injective

/-- info: 'ErgodicTheory.OperatorEntropy.shiftAdjoinQubit_appendQubit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.shiftAdjoinQubit_appendQubit

/-- info: 'ErgodicTheory.OperatorEntropy.appendQubit_maximallyMixed_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.appendQubit_maximallyMixed_pairing

/-- info: 'ErgodicTheory.OperatorEntropy.kron_maximallyMixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.kron_maximallyMixed

/-- info: 'ErgodicTheory.OperatorEntropy.rhoPow_maximallyMixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.rhoPow_maximallyMixed

/-- info: 'ErgodicTheory.OperatorEntropy.rhoPow_shiftAdjoinQubit_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.rhoPow_shiftAdjoinQubit_pairing

/-- info: 'ErgodicTheory.OperatorEntropy.modAut_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.modAut_add

/-- info: 'ErgodicTheory.OperatorEntropy.modAut_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.modAut_mul

/-- info: 'ErgodicTheory.OperatorEntropy.kms_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.kms_boundary

/-- info: 'ErgodicTheory.OperatorEntropy.modAut_shiftAdjoinQubit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.modAut_shiftAdjoinQubit

/-- info: 'ErgodicTheory.OperatorEntropy.modAut_maximallyMixed_eq_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.modAut_maximallyMixed_eq_id

/-- info: 'ErgodicTheory.OperatorEntropy.modAut_diagState_ne_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.modAut_diagState_ne_id

/-- info: 'ErgodicTheory.OperatorEntropy.shiftIter_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.shiftIter_pairing





/-- info: 'ErgodicTheory.OperatorEntropy.trace_windowState_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.trace_windowState_mul

/-- info: 'ErgodicTheory.OperatorEntropy.windowState_rhoPow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.windowState_rhoPow

/-- info: 'ErgodicTheory.OperatorEntropy.windowEntropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.windowEntropy_eq

/-- info: 'ErgodicTheory.OperatorEntropy.tendsto_windowEntropy_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.tendsto_windowEntropy_div

/-- info: 'ErgodicTheory.OperatorEntropy.ShiftInvariantChainState.subadditive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.ShiftInvariantChainState.subadditive

/-- info: 'ErgodicTheory.OperatorEntropy.ShiftInvariantChainState.tendsto_meanEntropy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.ShiftInvariantChainState.tendsto_meanEntropy

/-- info: 'ErgodicTheory.OperatorEntropy.meanEntropy_quantumBernoulliShift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.meanEntropy_quantumBernoulliShift

/-- info: 'ErgodicTheory.OperatorEntropy.chain_seal_dephase_channel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.chain_seal_dephase_channel

/-- info: 'ErgodicTheory.OperatorEntropy.quantum_seal_dephase_kron_channel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.quantum_seal_dephase_kron_channel

/-- info: 'ErgodicTheory.OperatorEntropy.quantum_seal_dephase_channel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.quantum_seal_dephase_channel

/-- info: 'ErgodicTheory.OperatorEntropy.petz_dephase_rhoR_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.petz_dephase_rhoR_ne

/-- info: 'ErgodicTheory.OperatorEntropy.vonNeumannEntropy_reindex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.vonNeumannEntropy_reindex

/-- info: 'ErgodicTheory.OperatorEntropy.GrowingQuantumWorld.meanEntropy_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.GrowingQuantumWorld.meanEntropy_pos

/-- info: 'ErgodicTheory.OperatorEntropy.GrowingQuantumWorld.sealed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.GrowingQuantumWorld.sealed

/-- info: 'ErgodicTheory.OperatorEntropy.baseNonCommutative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.baseNonCommutative

/-- info: 'ErgodicTheory.OperatorEntropy.shiftIter_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.shiftIter_injective

/-- info: 'ErgodicTheory.OperatorEntropy.modAut_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.modAut_zero

/-- info: 'ErgodicTheory.OperatorEntropy.modAut_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.modAut_one

/-- info: 'ErgodicTheory.OperatorEntropy.modAut_star' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.modAut_star

/-- info: 'ErgodicTheory.OperatorEntropy.maximallyMixed_shiftAdjoinQubit_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.maximallyMixed_shiftAdjoinQubit_pairing

/-- info: 'ErgodicTheory.OperatorEntropy.modAut_rhoPow_diagState_ne_id' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.OperatorEntropy.modAut_rhoPow_diagState_ne_id

/-! ### Issue #60 — coarse-grained Rényi entropy: block-coding rate drop on Bernoulli measures -/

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

/-! ### Issue #61 — analytic-section existence: Polish `P(X)`, continuous pushforward, and the
Jankov–von Neumann / coanalytic seal -/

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

/-- info: 'ErgodicTheory.isSealed_coanalyticSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErgodicTheory.isSealed_coanalyticSet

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
