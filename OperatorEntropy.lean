/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.Analysis.BoundedRate
public import OperatorEntropy.Analysis.NegMulLogBound
public import OperatorEntropy.Basic
public import OperatorEntropy.PartialTrace
public import OperatorEntropy.KroneckerSpectrum
public import OperatorEntropy.Klein
public import OperatorEntropy.Additivity
public import OperatorEntropy.Subadditivity
public import OperatorEntropy.DiagonalSpectrum
public import OperatorEntropy.EntropyRank
public import OperatorEntropy.EntropyStrictPos
public import OperatorEntropy.GramEntropy
public import OperatorEntropy.MixtureEntropy
public import OperatorEntropy.PartialTraceKraus
public import OperatorEntropy.AlickiFannes.Refinement
public import OperatorEntropy.AlickiFannes.Construction
public import OperatorEntropy.AlickiFannes.GramFactorization
public import OperatorEntropy.AlickiFannes.FiniteDimZero
public import OperatorEntropy.AlickiFannes.PauliPartition
public import OperatorEntropy.AlickiFannes.SubadditivityCounterexample
public import OperatorEntropy.AlickiFannes.AbelianRestriction
public import OperatorEntropy.AlickiFannes.NoCommonMasa
public import OperatorEntropy.EntropyPure
public import OperatorEntropy.DephasingNoRecovery
public import OperatorEntropy.RelativeEntropy
public import OperatorEntropy.RelEntropyAdditivity
public import OperatorEntropy.DataProcessing.StinespringReduction
public import OperatorEntropy.Petz.RecoveryMap
public import OperatorEntropy.Lieb.OperatorConvex
public import OperatorEntropy.Petz.StrictLog
public import OperatorEntropy.DataProcessing.MixedAncillaDilation
public import OperatorEntropy.Lieb.UnitaryCompletion
public import OperatorEntropy.Lieb.Dilation
public import OperatorEntropy.Lieb.Perspective
public import OperatorEntropy.Lieb.JointConvexity
public import OperatorEntropy.Lieb.JointConvexityStates
public import OperatorEntropy.DataProcessing.Twirl
public import OperatorEntropy.DataProcessing.GeneralInput
public import OperatorEntropy.DataProcessing.Kraus
public import OperatorEntropy.DataProcessing.Channels
public import OperatorEntropy.Lieb.ModularOperator
public import OperatorEntropy.Petz.ChoiLoewner
public import OperatorEntropy.Petz.RectOperatorJensen
public import OperatorEntropy.Petz.Vectorisation
public import OperatorEntropy.Petz.KadisonSchwarz
public import OperatorEntropy.Petz.TwistedIsometry
public import OperatorEntropy.Petz.ChannelContraction
public import OperatorEntropy.Petz.AnalyticContinuation
public import OperatorEntropy.Petz.ResolventSpan
public import OperatorEntropy.Petz.IsometryRigidity
public import OperatorEntropy.Petz.ContractionRigidity
public import OperatorEntropy.Petz.QuadraticFormKernel
public import OperatorEntropy.Petz.ModularIntertwining
public import OperatorEntropy.Petz.MixedAncillaSufficiency
public import OperatorEntropy.Petz.PartialTraceSufficiency
public import OperatorEntropy.Petz.KrausSufficiency
public import OperatorEntropy.Petz.Theorem
public import OperatorEntropy.Petz.Support
public import OperatorEntropy.Petz.Compression
public import OperatorEntropy.GrowingTower.Tower
public import OperatorEntropy.GrowingTower.PartialDephasing
public import OperatorEntropy.GrowingTower.BlockPosDef
public import OperatorEntropy.GrowingTower.ChainAlgebra
public import OperatorEntropy.GrowingTower.ChainState
public import OperatorEntropy.GrowingTower.ModularClock
public import OperatorEntropy.GrowingTower.QuantumBernoulli

/-!
# Finite-dimensional operator entropy

Quantum entropy for finite-dimensional systems, over complex matrices: density matrices and the
von Neumann entropy, the partial trace, additivity and subadditivity, the Umegaki relative entropy,
Lieb's joint convexity, the data-processing inequality for every quantum channel, Petz's theorem,
the Alicki–Fannes quantum dynamical entropy, and the quantum Bernoulli shift on the qubit chain.

## Main results

* `vonNeumannEntropy`, `vonNeumannEntropy_additive_kronecker`, `vonNeumannEntropy_subadditive` —
  `S(ρ) = ∑ negMulLog λᵢ`, `S(ρ ⊗ σ) = S(ρ) + S(σ)`, `S(ρ_AB) ≤ S(ρ_A) + S(ρ_B)` (via Klein).
* `relEntropy` — the Umegaki relative entropy, `EReal`-valued: the spectral formula
  `relEntropyReal` under the support condition `DensityMatrix.SupportLE` (`ker σ ⊆ ker ρ`), `⊤`
  otherwise.  `relEntropy_nonneg`: Klein's inequality `0 ≤ D(ρ‖σ)` for all states.
* `Lieb.relEntropyMat_jointly_convex` — Lieb's joint convexity of the relative entropy.
* `KrausChannel.relEntropy_le` — the data-processing inequality `D(Λρ‖Λσ) ≤ D(ρ‖σ)` for every
  completely positive trace-preserving map `Λ : M_n → M_m` in Kraus form and all states (Stinespring
  isometry + partial trace; `relEntropy_isometryConj`, `relEntropy_partialTraceRight_le`).
* `petz_recovery_iff` — Petz's theorem: for every channel `Λ : M_n → M_m` and states with
  `ρ.SupportLE σ`, the Petz map (with the generalised inverse square root of `Λσ`) recovers `ρ`
  iff `D(Λρ‖Λσ) = D(ρ‖σ)` (`petz_equality_recovery`, `relEntropy_eq_of_petz_recovery`); proved by
  compression to supports (`KrausChannel.compress`, `KrausChannel.petz_compress`) and a mixing
  argument (`relEntropyReal_mix_eq_of_eq`) from the case of faithful states.
* `AlickiFannes.alfEntropyPartition` / `alfDynamicalEntropy` — the Alicki–Fannes
  (operational-partition) quantum dynamical entropy, with dynamics a Mathlib `StarAlgHom`
  (`AlickiFannes.MatStarEndo`) and the Alicki–Fannes `limsup` rate; it vanishes in finite
  dimension (`alfDynamicalEntropy_eq_zero`); the bound `log(d²)` is attained at every
  resolution by the Pauli partition (`vonNeumannEntropy_corrMatrix_pauliPartition_eq`). The
  comparison with Kolmogorov–Sinai entropy is in `ErgodicTheory.Quantum` (library
  `ErgodicTheory`), since this library does not depend on the classical entropy theory.
* `vonNeumannEntropy_le_sum_negMulLog_diag`, `vonNeumannEntropy_eq_of_gram` — `S(ρ)` is at most
  the Shannon entropy of the diagonal of `ρ`, and `S(Aᴴ A) = S(A Aᴴ)`.
* `ShiftInvariantChainState.meanEntropy`, `meanEntropy_quantumBernoulliShift` — the mean entropy of
  a shift-invariant state of the qubit chain exists (Fekete) and equals `S(ρ)` for the quantum
  Bernoulli shift `ρ^{⊗ℕ}`; `trace_windowState_mul` identifies the shifted windows with the state
  composed with iterates of the shift.
* `no_channel_recovers_dephaseKronId_rhoR`, `no_channel_recovers_dephaseKronId_rhoPow` — no
  quantum channel undoes partial dephasing of a coherent state against a diagonal reference, at
  every level of the chain.
* `modAut_maximallyMixed_eq_id` / `modAut_diagState_ne_id` — the finite modular clock dichotomy.
-/
