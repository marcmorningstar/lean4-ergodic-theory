/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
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
import ErgodicTheory.OperatorEntropy.AlickiFannes.FiniteDimZero
import ErgodicTheory.OperatorEntropy.AlickiFannes.ReservoirSaturation
import ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianCornerSystem
import ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianFekete
import ErgodicTheory.OperatorEntropy.AlickiFannes.SubadditivityCounterexample
import ErgodicTheory.OperatorEntropy.AlickiFannes.AbelianRestriction
import ErgodicTheory.OperatorEntropy.AlickiFannes.NonCommutativeCertificate
import ErgodicTheory.OperatorEntropy.EntropyPure
import ErgodicTheory.OperatorEntropy.DephasingNoRecovery
import ErgodicTheory.OperatorEntropy.RelativeEntropy
import ErgodicTheory.OperatorEntropy.RelEntropyAdditivity
import ErgodicTheory.OperatorEntropy.DataProcessing.StinespringReduction
import ErgodicTheory.OperatorEntropy.Petz.RecoveryMap
import ErgodicTheory.OperatorEntropy.Lieb.OperatorConvex
import ErgodicTheory.OperatorEntropy.Petz.StrictLog
import ErgodicTheory.OperatorEntropy.DataProcessing.MixedAncillaDilation
import ErgodicTheory.OperatorEntropy.Lieb.UnitaryCompletion
import ErgodicTheory.OperatorEntropy.Lieb.Dilation
import ErgodicTheory.OperatorEntropy.Lieb.Perspective
import ErgodicTheory.OperatorEntropy.Lieb.JointConvexity
import ErgodicTheory.OperatorEntropy.DataProcessing.Twirl
import ErgodicTheory.OperatorEntropy.DataProcessing.GeneralInput
import ErgodicTheory.OperatorEntropy.DataProcessing.Kraus
import ErgodicTheory.OperatorEntropy.DataProcessing.Channels
import ErgodicTheory.OperatorEntropy.Lieb.ModularOperator
import ErgodicTheory.OperatorEntropy.Petz.ChoiLoewner
import ErgodicTheory.OperatorEntropy.Petz.RectOperatorJensen
import ErgodicTheory.OperatorEntropy.Petz.Vectorisation
import ErgodicTheory.OperatorEntropy.Petz.KadisonSchwarz
import ErgodicTheory.OperatorEntropy.Petz.TwistedIsometry
import ErgodicTheory.OperatorEntropy.Petz.ChannelContraction
import ErgodicTheory.OperatorEntropy.Petz.AnalyticContinuation
import ErgodicTheory.OperatorEntropy.Petz.ResolventSpan
import ErgodicTheory.OperatorEntropy.Petz.IsometryRigidity
import ErgodicTheory.OperatorEntropy.Petz.ContractionRigidity
import ErgodicTheory.OperatorEntropy.Petz.QuadraticFormKernel
import ErgodicTheory.OperatorEntropy.Petz.ModularIntertwining
import ErgodicTheory.OperatorEntropy.Petz.MixedAncillaSufficiency
import ErgodicTheory.OperatorEntropy.Petz.PartialTraceSufficiency
import ErgodicTheory.OperatorEntropy.Petz.KrausSufficiency
import ErgodicTheory.OperatorEntropy.Petz.Theorem
import ErgodicTheory.OperatorEntropy.Petz.Support
import ErgodicTheory.OperatorEntropy.Petz.Compression
import ErgodicTheory.OperatorEntropy.GrowingTower.Tower
import ErgodicTheory.OperatorEntropy.GrowingTower.DephasingLift
import ErgodicTheory.OperatorEntropy.GrowingTower.FaithfulBlocks
import ErgodicTheory.OperatorEntropy.GrowingTower.ChainAlgebra
import ErgodicTheory.OperatorEntropy.GrowingTower.ChainState
import ErgodicTheory.OperatorEntropy.GrowingTower.ModularClock
import ErgodicTheory.OperatorEntropy.GrowingTower.QuantumBernoulli

/-!
# Finite-dimensional operator entropy

Finite-dimensional quantum-information layer over complex matrices: density matrices and the von
Neumann entropy, the partial trace, additivity and subadditivity, the Umegaki relative entropy,
Lieb's joint convexity, the data-processing inequality for every quantum channel, Petz's theorem,
the Alicki–Fannes quantum dynamical entropy, and the quantum Bernoulli shift on the qubit chain.

## Principal results

* `vonNeumannEntropy`, `vonNeumannEntropy_additive_kronecker`, `vonNeumannEntropy_subadditive` —
  `S(ρ) = ∑ negMulLog λᵢ`, `S(ρ ⊗ σ) = S(ρ) + S(σ)`, `S(ρ_AB) ≤ S(ρ_A) + S(ρ_B)` (via Klein).
* `relEntropy` — the Umegaki relative entropy, `EReal`-valued: the spectral formula
  `relEntropyReal` under the support condition `DensityMatrix.SupportLE` (`ker σ ⊆ ker ρ`), `⊤`
  otherwise.  `relEntropy_nonneg`: Klein's inequality `0 ≤ D(ρ‖σ)` for all states.
* `Lieb.relEntropyMat_jointly_convex` — Lieb's joint convexity of the relative entropy.
* `KrausChannel.relEntropy_le` — **the data-processing inequality** `D(Λρ‖Λσ) ≤ D(ρ‖σ)` for every
  completely positive trace-preserving map `Λ : M_n → M_m` in Kraus form and all states (Stinespring
  isometry + partial trace; `relEntropy_isometryConj`, `relEntropy_partialTraceRight_le`).
* `petz_recovery_iff` — **Petz's theorem**: for every channel `Λ : M_n → M_m` and states with
  `ρ.SupportLE σ`, the Petz map (with the generalised inverse square root of `Λσ`) recovers `ρ`
  iff `D(Λρ‖Λσ) = D(ρ‖σ)` (`petz_equality_recovery`, `relEntropy_eq_of_petz_recovery`); proved by
  compression to supports (`KrausChannel.compress`, `KrausChannel.petz_compress`) and a mixing
  argument (`relEntropyReal_mix_eq_of_eq`) on top of the faithful case.
* `AlickiFannes.alfEntropyPartition` / `alfDynamicalEntropy` — the Alicki–Fannes
  (operational-partition) quantum dynamical entropy, with dynamics a Mathlib `StarAlgHom`
  (`AlickiFannes.MatStarEndo`) and the Alicki–Fannes `limsup` rate; it vanishes in finite
  dimension (`alfDynamicalEntropy_eq_zero`); on the abelian corner it equals the Kolmogorov–Sinai
  entropy (`alfDynamicalEntropyAbelian_eq_ksEntropy`, per-resolution
  `vonNeumannEntropy_corrMatrix_eq_ksEntropySeq`); the reservoir cap `log(d²)` is attained at every
  resolution by the Pauli partition (`vonNeumannEntropy_corrMatrix_pauliPartition_eq`).
* `ShiftInvariantChainState.meanEntropy`, `meanEntropy_quantumBernoulliShift` — the mean entropy of
  a shift-invariant state of the qubit chain exists (Fekete) and equals `S(ρ)` for the quantum
  Bernoulli shift `ρ^{⊗ℕ}`; `trace_windowState_mul` identifies the shifted windows with the state
  composed with iterates of the shift.
* `quantum_seal_dephase_kron_channel`, `chain_seal_dephase_channel` — no quantum channel undoes
  partial dephasing of a coherent state against a diagonal reference, at every level of the chain.
* `modAut_maximallyMixed_eq_id` / `modAut_diagState_ne_id` — the finite modular clock dichotomy.
-/
