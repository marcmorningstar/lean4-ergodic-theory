/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import OperatorEntropy.Analysis.BoundedRate
import OperatorEntropy.Analysis.NegMulLogBound
import OperatorEntropy.Basic
import OperatorEntropy.PartialTrace
import OperatorEntropy.KroneckerSpectrum
import OperatorEntropy.Klein
import OperatorEntropy.Additivity
import OperatorEntropy.Subadditivity
import OperatorEntropy.DiagonalSpectrum
import OperatorEntropy.EntropyRank
import OperatorEntropy.EntropyStrictPos
import OperatorEntropy.GramEntropy
import OperatorEntropy.MixtureEntropy
import OperatorEntropy.PartialTraceKraus
import OperatorEntropy.AlickiFannes.Refinement
import OperatorEntropy.AlickiFannes.Construction
import OperatorEntropy.AlickiFannes.GramFactorization
import OperatorEntropy.AlickiFannes.FiniteDimZero
import OperatorEntropy.AlickiFannes.PauliPartition
import OperatorEntropy.AlickiFannes.SubadditivityCounterexample
import OperatorEntropy.AlickiFannes.AbelianRestriction
import OperatorEntropy.AlickiFannes.NoCommonMasa
import OperatorEntropy.EntropyPure
import OperatorEntropy.DephasingNoRecovery
import OperatorEntropy.RelativeEntropy
import OperatorEntropy.RelEntropyAdditivity
import OperatorEntropy.DataProcessing.StinespringReduction
import OperatorEntropy.Petz.RecoveryMap
import OperatorEntropy.Lieb.OperatorConvex
import OperatorEntropy.Petz.StrictLog
import OperatorEntropy.DataProcessing.MixedAncillaDilation
import OperatorEntropy.Lieb.UnitaryCompletion
import OperatorEntropy.Lieb.Dilation
import OperatorEntropy.Lieb.Perspective
import OperatorEntropy.Lieb.JointConvexity
import OperatorEntropy.Lieb.JointConvexityStates
import OperatorEntropy.DataProcessing.Twirl
import OperatorEntropy.DataProcessing.GeneralInput
import OperatorEntropy.DataProcessing.Kraus
import OperatorEntropy.DataProcessing.Channels
import OperatorEntropy.Lieb.ModularOperator
import OperatorEntropy.Petz.ChoiLoewner
import OperatorEntropy.Petz.RectOperatorJensen
import OperatorEntropy.Petz.Vectorisation
import OperatorEntropy.Petz.KadisonSchwarz
import OperatorEntropy.Petz.TwistedIsometry
import OperatorEntropy.Petz.ChannelContraction
import OperatorEntropy.Petz.AnalyticContinuation
import OperatorEntropy.Petz.ResolventSpan
import OperatorEntropy.Petz.IsometryRigidity
import OperatorEntropy.Petz.ContractionRigidity
import OperatorEntropy.Petz.QuadraticFormKernel
import OperatorEntropy.Petz.ModularIntertwining
import OperatorEntropy.Petz.MixedAncillaSufficiency
import OperatorEntropy.Petz.PartialTraceSufficiency
import OperatorEntropy.Petz.KrausSufficiency
import OperatorEntropy.Petz.Theorem
import OperatorEntropy.Petz.Support
import OperatorEntropy.Petz.Compression
import OperatorEntropy.GrowingTower.Tower
import OperatorEntropy.GrowingTower.PartialDephasing
import OperatorEntropy.GrowingTower.BlockPosDef
import OperatorEntropy.GrowingTower.ChainAlgebra
import OperatorEntropy.GrowingTower.ChainState
import OperatorEntropy.GrowingTower.ModularClock
import OperatorEntropy.GrowingTower.QuantumBernoulli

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
