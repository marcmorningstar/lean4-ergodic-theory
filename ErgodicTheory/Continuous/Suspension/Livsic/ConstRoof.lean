/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Livsic.PeriodicObstruction
public import ErgodicTheory.Continuous.Suspension.Metric.BowenWalters
public import ErgodicTheory.Livsic.Defs
public import ErgodicTheory.Livsic.Flow.Coboundary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Livšic theory for constant-roof suspension flows

This module reduces the cohomology of the suspension (special) flow over a
measurable base automorphism `T : X ≃ᵐ X` with a constant roof `τ ≡ c` to that of its base map,
with regularity of the transfer functions on both sides. For a flow observable `F` on the suspension
space let `inducedBaseCocycle T hτ F x = ∫₀ᶜ F [x, s] ds` be its one-lap integral.

* Measurable form (`isMeasurableFlowCoboundary_iff_constRoof`): for measurable `F`, integrable
  along fibres, `F` is a flow coboundary with a measurable transfer function iff the induced base
  observable is a base coboundary with a measurable transfer function.
* Continuous form (`isContinuousFlowCoboundary_iff_constRoof`): for `F` continuous for the
  quotient topology, `F` is a flow coboundary with a continuous transfer function iff the induced
  base observable is a base coboundary with a continuous transfer function.
* Livšic theorems (`livsic_suspensionFlow_constRoof`, `..._measurable`, `..._orbitIntegral`):
  combined with a base Livšic theorem of the same regularity (vanishing periodic sums give a
  regular transfer function, e.g. the Hölder Livšic theorem for a hyperbolic base), the regular
  flow coboundaries are exactly the observables whose closed-orbit integrals vanish.

The forward directions evaluate the flow transfer function on the cross-section `x ↦ [x, 0]`. The
converses lift a base transfer function `u₀` to `uCover (x, s) = u₀ x + ∫₀ˢ F [x, σ] dσ`, descend
it through the suspension quotient (`suspTransfer`) and verify the continuous-time coboundary
equation (`suspTransfer_flow`). Crossing the fundamental-domain seam `[T x, s] = [x, s + c]` is
handled exactly by the base equation `inducedBaseCocycle F x = u₀ (T x) − u₀ x` (`uCover_gen`).
Regularity of the lift is joint measurability (`measurable_fibrePrimitive`), resp. joint
continuity, of the fibre primitive `(x, s) ↦ ∫₀ˢ F [x, σ] dσ`, which passes to the quotient.

## Main results

* `ErgodicTheory.uCover`, `ErgodicTheory.suspTransfer`, `ErgodicTheory.suspTransfer_flow`.
* `ErgodicTheory.measurable_suspTransfer`, `ErgodicTheory.continuous_suspTransfer`.
* `ErgodicTheory.isMeasurableFlowCoboundary_iff_constRoof`,
  `ErgodicTheory.isContinuousFlowCoboundary_iff_constRoof`.
* `ErgodicTheory.livsic_suspensionFlow_constRoof`,
  `ErgodicTheory.livsic_suspensionFlow_constRoof_measurable`,
  `ErgodicTheory.livsic_suspensionFlow_constRoof_orbitIntegral`.

## References

* A. N. Livšic, *Cohomology of dynamical systems*, Math. USSR-Izv. **6** (1972) 1278–1301.
* J. Laureano, A. Mendes, M. J. Ferreira, *Livschitz Theorem in Suspension Flows and Markov
  Systems*, Symmetry **12**(3):338 (2020).
* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, §19.2.
-/

@[expose] public section

open MeasureTheory Function

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ)

/-- The cover-level (fundamental-domain) transfer function candidate:
`uCover (x, s) = u₀ x + ∫₀ˢ F [x, σ] dσ`. -/
noncomputable def uCover (F : SuspensionSpace T hτ → ℝ) (u₀ : X → ℝ)
    (p : X × ℝ) : ℝ :=
  u₀ p.1 + ∫ σ in (0 : ℝ)..(p.2), F (suspensionMk T hτ (p.1, σ))

/-- Seam identity: for the constant roof `τ ≡ c`, `[T x, σ] = [x, σ + c]` in the suspension
quotient, since the generator `G (x, σ + c) = (T x, σ)` acts by the orbit relation. -/
theorem suspensionMk_T (c : ℝ) (hconst : τ = fun _ => c) (x : X) (σ : ℝ) :
    suspensionMk T hτ (T x, σ) = suspensionMk T hτ (x, σ + c) := by
  have hgen : suspensionGen T hτ (x, σ + c) = (T x, σ) := by
    rw [suspensionGen_apply, hconst]; simp
  rw [← hgen, ← suspensionAct_one T hτ (x, σ + c), suspensionMk_act' T hτ 1 (x, σ + c)]

/-- **Generator descent across one seam.** For the constant roof `τ ≡ c` and a base transfer
function `u₀` cobounding the induced base observable, the fundamental-domain candidate is
invariant under the suspension generator: `uCover (T x, s − c) = uCover (x, s)`. The base jump
`u₀ (T x) − u₀ x` supplies exactly the one-lap integral `∫₀ᶜ F [x, σ] dσ` that reconciles the
two fibre integrals. -/
theorem uCover_gen (F : SuspensionSpace T hτ → ℝ) (u₀ : X → ℝ)
    (hu₀ : ∀ x, inducedBaseCocycle T hτ F x = u₀ (T x) - u₀ x)
    (c : ℝ) (hconst : τ = fun _ => c)
    (hint : ∀ x a b,
      IntervalIntegrable (fun s => F (suspensionMk T hτ (x, s))) volume a b)
    (x : X) (s : ℝ) :
    uCover T hτ F u₀ (T x, s - c) = uCover T hτ F u₀ (x, s) := by
  simp only [uCover]
  -- rewrite the fibre integrand over the `T x` fibre into the `x` fibre
  have hInt : (∫ σ in (0 : ℝ)..(s - c), F (suspensionMk T hτ (T x, σ)))
      = ∫ σ in (c : ℝ)..s, F (suspensionMk T hτ (x, σ)) := by
    have hshift : (fun σ => F (suspensionMk T hτ (T x, σ)))
        = fun σ => F (suspensionMk T hτ (x, σ + c)) := by
      funext σ; rw [suspensionMk_T T hτ c hconst]
    rw [hshift,
      intervalIntegral.integral_comp_add_right
        (fun σ => F (suspensionMk T hτ (x, σ))) c]
    congr 1 <;> ring
  rw [hInt]
  -- base transfer identity, with `inducedBaseCocycle` unfolded and roof `= c`
  have hu : u₀ (T x) = u₀ x + ∫ σ in (0 : ℝ)..c, F (suspensionMk T hτ (x, σ)) := by
    have hcx : τ x = c := by rw [hconst]
    have hval := hu₀ x
    rw [inducedBaseCocycle, hcx] at hval
    linarith [hval]
  rw [hu]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint x 0 c) (hint x c s)
  have : (∫ σ in (0 : ℝ)..c, F (suspensionMk T hτ (x, σ)))
      + ∫ σ in (c : ℝ)..s, F (suspensionMk T hτ (x, σ))
      = ∫ σ in (0 : ℝ)..s, F (suspensionMk T hτ (x, σ)) := hadd
  linarith [this]

/-- **Full `ℤ`-invariance.** Generator-invariance `hg` upgrades to invariance under the whole
suspension `ℤ`-action `suspensionAct`, by induction on the integer exponent. -/
theorem uCover_act (F : SuspensionSpace T hτ → ℝ) (u₀ : X → ℝ)
    (hg : ∀ p, uCover T hτ F u₀ (suspensionGen T hτ p) = uCover T hτ F u₀ p)
    (n : ℤ) (q : X × ℝ) :
    uCover T hτ F u₀ (suspensionAct T hτ n q) = uCover T hτ F u₀ q := by
  have hginv : ∀ p,
      uCover T hτ F u₀ ((suspensionGen T hτ).symm p) = uCover T hτ F u₀ p := by
    intro p
    have h := hg ((suspensionGen T hτ).symm p)
    rw [MeasurableEquiv.apply_symm_apply] at h
    exact h.symm
  induction n using Int.induction_on with
  | zero => rw [suspensionAct_zero]
  | succ k ih =>
      rw [show ((k : ℤ) + 1) = 1 + (k : ℤ) from by ring, suspensionAct_add,
        suspensionAct_one, hg, ih]
  | pred k ih =>
      rw [show (-(k : ℤ) - 1) = -1 + -(k : ℤ) from by ring, suspensionAct_add,
        suspensionAct_neg_one, hginv, ih]

/-- **The descended transfer function** on the suspension quotient, obtained from the
fundamental-domain candidate by `Quotient.lift` along the (verified) `ℤ`-invariance. -/
noncomputable def suspTransfer (F : SuspensionSpace T hτ → ℝ) (u₀ : X → ℝ)
    (hg : ∀ p, uCover T hτ F u₀ (suspensionGen T hτ p) = uCover T hτ F u₀ p) :
    SuspensionSpace T hτ → ℝ :=
  letI := suspensionAddAction T hτ
  Quotient.lift (uCover T hτ F u₀) (fun p q h => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n +ᵥ q = p := h
    have hn' : suspensionAct T hτ n q = p := hn
    rw [← hn', uCover_act T hτ F u₀ hg n q])

@[simp] theorem suspTransfer_mk (F : SuspensionSpace T hτ → ℝ) (u₀ : X → ℝ)
    (hg : ∀ p, uCover T hτ F u₀ (suspensionGen T hτ p) = uCover T hτ F u₀ p)
    (p : X × ℝ) :
    suspTransfer T hτ F u₀ hg (suspensionMk T hτ p) = uCover T hτ F u₀ p := rfl

/-- **The continuous-time coboundary equation** for the descended transfer function:
`suspTransfer (ζ_t q) − suspTransfer q = ∫₀ᵗ F (ζ_r q) dr`. This exhibits `suspTransfer` as a
flow transfer function for `F`. -/
theorem suspTransfer_flow (F : SuspensionSpace T hτ → ℝ) (u₀ : X → ℝ)
    (hg : ∀ p, uCover T hτ F u₀ (suspensionGen T hτ p) = uCover T hτ F u₀ p)
    (hint : ∀ x a b,
      IntervalIntegrable (fun s => F (suspensionMk T hτ (x, s))) volume a b)
    (q : SuspensionSpace T hτ) (t : ℝ) :
    suspTransfer T hτ F u₀ hg (suspensionFlowMap T hτ t q)
      - suspTransfer T hτ F u₀ hg q
      = ∫ r in (0 : ℝ)..t, F (suspensionFlowMap T hτ r q) := by
  refine Quotient.inductionOn q (fun p => ?_)
  obtain ⟨x, s⟩ := p
  change suspTransfer T hτ F u₀ hg
        (suspensionFlowMap T hτ t (suspensionMk T hτ (x, s)))
        - suspTransfer T hτ F u₀ hg (suspensionMk T hτ (x, s))
      = ∫ r in (0 : ℝ)..t, F (suspensionFlowMap T hτ r (suspensionMk T hτ (x, s)))
  have hflow : suspensionFlowMap T hτ t (suspensionMk T hτ (x, s))
      = suspensionMk T hτ (x, s + t) := by
    rw [suspensionFlowMap_mk, suspensionTranslate_apply]
  have hrhs : (∫ r in (0 : ℝ)..t,
        F (suspensionFlowMap T hτ r (suspensionMk T hτ (x, s))))
      = ∫ r in (s : ℝ)..(s + t), F (suspensionMk T hτ (x, r)) := by
    have hfun : (fun r => F (suspensionFlowMap T hτ r (suspensionMk T hτ (x, s))))
        = fun r => F (suspensionMk T hτ (x, s + r)) := by
      funext r; rw [suspensionFlowMap_mk, suspensionTranslate_apply]
    rw [hfun,
      intervalIntegral.integral_comp_add_left
        (fun σ => F (suspensionMk T hτ (x, σ))) s]
    simp only [add_zero]
  rw [hflow, suspTransfer_mk, suspTransfer_mk, hrhs]
  dsimp only [uCover]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint x 0 s) (hint x s (s + t))
  linarith [hadd]

/-! ### Regularity of the transfer functions -/

/-- Joint measurability of a parametric integral over a measurable family of sets. -/
private theorem measurable_integral_ite {f : X × ℝ → ℝ} (hf : Measurable f)
    {S : Set ((X × ℝ) × ℝ)} (hS : MeasurableSet S) :
    Measurable fun p : X × ℝ => ∫ σ, S.indicator (fun q => f (q.1.1, q.2)) (p, σ) := by
  have hm : Measurable (S.indicator (fun q : (X × ℝ) × ℝ => f (q.1.1, q.2))) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).indicator hS
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

/-- **Joint measurability of the fibre primitive.** For a measurable `f : X × ℝ → ℝ`, the map
`(x, s) ↦ ∫₀ˢ f (x, σ) dσ` is measurable. -/
theorem measurable_fibrePrimitive {f : X × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : X × ℝ => ∫ σ in (0 : ℝ)..p.2, f (p.1, σ) := by
  set S₁ : Set ((X × ℝ) × ℝ) := {q | 0 < q.2} ∩ {q | q.2 ≤ q.1.2}
  set S₂ : Set ((X × ℝ) × ℝ) := {q | q.1.2 < q.2} ∩ {q | q.2 ≤ 0}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have heq : (fun p : X × ℝ => ∫ σ in (0 : ℝ)..p.2, f (p.1, σ))
      = fun p => (∫ σ, S₁.indicator (fun q => f (q.1.1, q.2)) (p, σ))
          - ∫ σ, S₂.indicator (fun q => f (q.1.1, q.2)) (p, σ) := by
    funext p
    rw [intervalIntegral, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    rfl
  rw [heq]
  exact (measurable_integral_ite hf hS₁).sub (measurable_integral_ite hf hS₂)

/-- The fundamental-domain transfer candidate is measurable when `F` and `u₀` are. -/
theorem measurable_uCover {F : SuspensionSpace T hτ → ℝ} (hF : Measurable F) {u₀ : X → ℝ}
    (hu₀ : Measurable u₀) : Measurable (uCover T hτ F u₀) :=
  (hu₀.comp measurable_fst).add
    (measurable_fibrePrimitive (hF.comp (measurable_suspensionMk T hτ)))

/-- The descended transfer function is measurable when `F` and `u₀` are: a function on the
suspension quotient is measurable as soon as its lift to `X × ℝ` is. -/
theorem measurable_suspTransfer {F : SuspensionSpace T hτ → ℝ} (hF : Measurable F) {u₀ : X → ℝ}
    (hu₀ : Measurable u₀)
    (hg : ∀ p, uCover T hτ F u₀ (suspensionGen T hτ p) = uCover T hτ F u₀ p) :
    Measurable (suspTransfer T hτ F u₀ hg) :=
  fun _ hs => measurable_uCover T hτ hF hu₀ hs

/-- The section `x ↦ [x, 0]` is measurable. -/
theorem measurable_suspensionSection' : Measurable (suspensionSection' T hτ) :=
  (measurable_suspensionMk T hτ).comp (measurable_id.prodMk measurable_const)

/-- **A measurable flow coboundary induces a measurable base coboundary**, with transfer function
`u ∘ suspensionSection'`. -/
theorem inducedBaseCocycle_isMeasurableCoboundary (F : SuspensionSpace T hτ → ℝ)
    (h : IsMeasurableFlowCoboundary (suspensionFlowMap T hτ) F) :
    IsMeasurableCoboundary (⇑T) (inducedBaseCocycle T hτ F) := by
  obtain ⟨u, hu, hcob⟩ := h
  obtain ⟨u', hu'⟩ := inducedBaseCocycle_isCoboundary T hτ F ⟨u, hcob⟩
  exact ⟨fun x => u (suspensionSection' T hτ x), hu.comp (measurable_suspensionSection' T hτ),
    fun x => by
      have key := hcob (suspensionSection' T hτ x) (τ x)
      rw [suspensionFlowMap_roof] at key
      have hfun : (fun s => F (suspensionFlowMap T hτ s (suspensionSection' T hτ x)))
          = fun s => F (suspensionMk T hτ (x, s)) := by
        funext s
        simp only [suspensionSection', suspensionFlowMap_mk, suspensionTranslate_apply, zero_add]
      rw [inducedBaseCocycle, key, hfun]⟩

/-- The seam-invariance of `uCover` for a constant roof, packaged for `suspTransfer`. -/
theorem uCover_gen_const (F : SuspensionSpace T hτ → ℝ) (u₀ : X → ℝ)
    (hu₀ : ∀ x, inducedBaseCocycle T hτ F x = u₀ (T x) - u₀ x)
    (c : ℝ) (hconst : τ = fun _ => c)
    (hint : ∀ x a b,
      IntervalIntegrable (fun s => F (suspensionMk T hτ (x, s))) volume a b) :
    ∀ p, uCover T hτ F u₀ (suspensionGen T hτ p) = uCover T hτ F u₀ p := by
  rintro ⟨x, s⟩
  have hcx : τ x = c := congrFun hconst x
  have hgp : suspensionGen T hτ (x, s) = (T x, s - c) := by
    rw [suspensionGen_apply, hcx]
  rw [hgp]
  exact uCover_gen T hτ F u₀ hu₀ c hconst hint x s

/-- **Measurable cohomology of a constant-roof suspension flow.** For a constant roof `τ ≡ c` and
a measurable flow observable `F` that is interval-integrable along each fibre, `F` is a flow
coboundary with a measurable transfer function iff its induced base observable
`inducedBaseCocycle F` (the one-lap integral) is a base coboundary with a measurable transfer
function. The converse lifts a measurable base transfer function `u₀` to
`[x, s] ↦ u₀ x + ∫₀ˢ F [x, σ] dσ`, which is measurable by joint measurability of the fibre
primitive. -/
theorem isMeasurableFlowCoboundary_iff_constRoof
    {F : SuspensionSpace T hτ → ℝ} (hF : Measurable F) (c : ℝ) (hconst : τ = fun _ => c)
    (hint : ∀ x a b,
      IntervalIntegrable (fun s => F (suspensionMk T hτ (x, s))) volume a b) :
    IsMeasurableFlowCoboundary (suspensionFlowMap T hτ) F ↔
      IsMeasurableCoboundary (⇑T) (inducedBaseCocycle T hτ F) := by
  refine ⟨inducedBaseCocycle_isMeasurableCoboundary T hτ F, fun ⟨u₀, hu₀m, hu₀⟩ => ?_⟩
  have hg := uCover_gen_const T hτ F u₀ hu₀ c hconst hint
  exact ⟨suspTransfer T hτ F u₀ hg, measurable_suspTransfer T hτ hF hu₀m hg,
    fun q t => suspTransfer_flow T hτ F u₀ hg hint q t⟩

/-- **Measurable Livšic theorem for constant-roof suspension flows.** If the base map satisfies
the measurable Livšic converse for the induced base observable (vanishing periodic sums give a
measurable transfer function), then a measurable, fibrewise interval-integrable flow observable `F`
is a flow coboundary with measurable transfer function iff every periodic Birkhoff sum of its
induced base observable vanishes. -/
theorem livsic_suspensionFlow_constRoof_measurable
    {F : SuspensionSpace T hτ → ℝ} (hF : Measurable F) (c : ℝ) (hconst : τ = fun _ => c)
    (hint : ∀ x a b,
      IntervalIntegrable (fun s => F (suspensionMk T hτ (x, s))) volume a b)
    (hbase : HasVanishingPeriodicSums (⇑T) (inducedBaseCocycle T hτ F) →
             IsMeasurableCoboundary (⇑T) (inducedBaseCocycle T hτ F)) :
    IsMeasurableFlowCoboundary (suspensionFlowMap T hτ) F ↔
      HasVanishingPeriodicSums (⇑T) (inducedBaseCocycle T hτ F) := by
  rw [isMeasurableFlowCoboundary_iff_constRoof T hτ hF c hconst hint]
  exact ⟨fun h => h.isCoboundary.hasVanishingPeriodicSums, hbase⟩

/-- The periodic Birkhoff sums of the induced base observable are the closed-orbit integrals of
`F` (lap decomposition). -/
theorem hasVanishingPeriodicSums_inducedBaseCocycle_iff (F : SuspensionSpace T hτ → ℝ)
    (hint : ∀ x a b,
      IntervalIntegrable (fun s => F (suspensionMk T hτ (x, s))) volume a b) :
    HasVanishingPeriodicSums (⇑T) (inducedBaseCocycle T hτ F) ↔
      ∀ (n : ℕ) (p : X), (⇑T)^[n] p = p →
        ∫ s in (0 : ℝ)..(birkhoffSum (⇑T) τ n p),
          F (suspensionFlowMap T hτ s (suspensionSection' T hτ p)) = 0 := by
  have hint' : ∀ (p : X) (a b : ℝ),
      IntervalIntegrable
        (fun s => F (suspensionFlowMap T hτ s (suspensionSection' T hτ p))) volume a b := by
    intro p a b
    have hdir : (fun s => F (suspensionFlowMap T hτ s (suspensionSection' T hτ p)))
        = fun s => F (suspensionMk T hτ (p, s)) := by
      funext s
      simp only [suspensionSection', suspensionFlowMap_mk, suspensionTranslate_apply, zero_add]
    rw [hdir]
    exact hint p a b
  constructor
  · intro hvps n p hp
    rw [suspension_periodicOrbitIntegral_eq_birkhoffSum T hτ F p n (fun k _ => hint' p _ _)]
    exact hvps n p hp
  · intro hflow n p hp
    rw [← suspension_periodicOrbitIntegral_eq_birkhoffSum T hτ F p n (fun k _ => hint' p _ _)]
    exact hflow n p hp

section Continuous

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (T : X ≃ᵐ X) {τ : X → ℝ}
  (hτ : Measurable τ)

omit [BorelSpace X] in
/-- Along each fibre a continuous flow observable is continuous in the height. -/
theorem continuous_fibre {F : SuspensionSpace T hτ → ℝ} (hF : Continuous F) (x : X) :
    Continuous fun s => F (suspensionMk T hτ (x, s)) :=
  hF.comp ((continuous_suspensionMk T hτ).comp (continuous_const.prodMk continuous_id))

omit [BorelSpace X] in
/-- A continuous flow observable is interval-integrable along every fibre. -/
theorem intervalIntegrable_fibre {F : SuspensionSpace T hτ → ℝ} (hF : Continuous F) (x : X)
    (a b : ℝ) : IntervalIntegrable (fun s => F (suspensionMk T hτ (x, s))) volume a b :=
  (continuous_fibre T hτ hF x).intervalIntegrable a b

omit [BorelSpace X] in
/-- The fundamental-domain transfer candidate is continuous when `F` and `u₀` are. -/
theorem continuous_uCover {F : SuspensionSpace T hτ → ℝ} (hF : Continuous F) {u₀ : X → ℝ}
    (hu₀ : Continuous u₀) : Continuous (uCover T hτ F u₀) := by
  have hf : Continuous fun p : X × ℝ => F (suspensionMk T hτ p) :=
    hF.comp (continuous_suspensionMk T hτ)
  refine (hu₀.comp continuous_fst).add ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : X × ℝ) (σ : ℝ) => F (suspensionMk T hτ (p.1, σ)))
    (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd

omit [BorelSpace X] in
/-- The descended transfer function is continuous (for the quotient topology) when `F` and `u₀`
are. -/
theorem continuous_suspTransfer {F : SuspensionSpace T hτ → ℝ} (hF : Continuous F) {u₀ : X → ℝ}
    (hu₀ : Continuous u₀)
    (hg : ∀ p, uCover T hτ F u₀ (suspensionGen T hτ p) = uCover T hτ F u₀ p) :
    Continuous (suspTransfer T hτ F u₀ hg) :=
  continuous_coinduced_dom.2 (continuous_uCover T hτ hF hu₀)

omit [BorelSpace X] in
/-- **A continuous flow coboundary induces a continuous base coboundary**, with transfer function
`u ∘ suspensionSection'`. -/
theorem inducedBaseCocycle_isContinuousCoboundary (F : SuspensionSpace T hτ → ℝ)
    (h : IsContinuousFlowCoboundary (suspensionFlowMap T hτ) F) :
    IsContinuousCoboundary (⇑T) (inducedBaseCocycle T hτ F) := by
  obtain ⟨u, hu, hcob⟩ := h
  refine ⟨fun x => u (suspensionSection' T hτ x),
    hu.comp ((continuous_suspensionMk T hτ).comp (continuous_id.prodMk continuous_const)),
    fun x => ?_⟩
  have key := hcob (suspensionSection' T hτ x) (τ x)
  rw [suspensionFlowMap_roof] at key
  have hfun : (fun s => F (suspensionFlowMap T hτ s (suspensionSection' T hτ x)))
      = fun s => F (suspensionMk T hτ (x, s)) := by
    funext s
    simp only [suspensionSection', suspensionFlowMap_mk, suspensionTranslate_apply, zero_add]
  rw [inducedBaseCocycle, key, hfun]

omit [BorelSpace X] in
/-- **Continuous cohomology of a constant-roof suspension flow.** For a constant roof `τ ≡ c` and a
continuous flow observable `F` on the suspension space (quotient topology), `F` is a flow
coboundary with a continuous transfer function iff its induced base observable is a base
coboundary with a continuous transfer function. -/
theorem isContinuousFlowCoboundary_iff_constRoof
    {F : SuspensionSpace T hτ → ℝ} (hF : Continuous F) (c : ℝ) (hconst : τ = fun _ => c) :
    IsContinuousFlowCoboundary (suspensionFlowMap T hτ) F ↔
      IsContinuousCoboundary (⇑T) (inducedBaseCocycle T hτ F) := by
  refine ⟨inducedBaseCocycle_isContinuousCoboundary T hτ F, fun ⟨u₀, hu₀c, hu₀⟩ => ?_⟩
  have hint := intervalIntegrable_fibre T hτ hF
  have hg := uCover_gen_const T hτ F u₀ hu₀ c hconst hint
  exact ⟨suspTransfer T hτ F u₀ hg, continuous_suspTransfer T hτ hF hu₀c hg,
    fun q t => suspTransfer_flow T hτ F u₀ hg hint q t⟩

omit [BorelSpace X] in
/-- **Livšic theorem for constant-roof suspension flows (continuous form).** If the base map
satisfies the continuous Livšic converse for the induced base observable (vanishing periodic sums
give a continuous transfer function — e.g. the Hölder Livšic theorem for a hyperbolic base), then a
continuous flow observable `F` is a flow coboundary with continuous transfer function iff every
periodic Birkhoff sum of its induced base observable vanishes. -/
theorem livsic_suspensionFlow_constRoof
    {F : SuspensionSpace T hτ → ℝ} (hF : Continuous F) (c : ℝ) (hconst : τ = fun _ => c)
    (hbase : HasVanishingPeriodicSums (⇑T) (inducedBaseCocycle T hτ F) →
             IsContinuousCoboundary (⇑T) (inducedBaseCocycle T hτ F)) :
    IsContinuousFlowCoboundary (suspensionFlowMap T hτ) F ↔
      HasVanishingPeriodicSums (⇑T) (inducedBaseCocycle T hτ F) := by
  rw [isContinuousFlowCoboundary_iff_constRoof T hτ hF c hconst]
  exact ⟨fun h => h.isCoboundary.hasVanishingPeriodicSums, hbase⟩

omit [BorelSpace X] in
/-- **Livšic theorem for constant-roof suspension flows (closed-orbit form).** Under the
hypotheses of `livsic_suspensionFlow_constRoof`, `F` is a flow coboundary with continuous transfer
function iff the integral of `F` around every closed orbit through the cross-section vanishes. -/
theorem livsic_suspensionFlow_constRoof_orbitIntegral
    {F : SuspensionSpace T hτ → ℝ} (hF : Continuous F) (c : ℝ) (hconst : τ = fun _ => c)
    (hbase : HasVanishingPeriodicSums (⇑T) (inducedBaseCocycle T hτ F) →
             IsContinuousCoboundary (⇑T) (inducedBaseCocycle T hτ F)) :
    IsContinuousFlowCoboundary (suspensionFlowMap T hτ) F ↔
      ∀ (n : ℕ) (p : X), (⇑T)^[n] p = p →
        ∫ s in (0 : ℝ)..(birkhoffSum (⇑T) τ n p),
          F (suspensionFlowMap T hτ s (suspensionSection' T hτ p)) = 0 :=
  (livsic_suspensionFlow_constRoof T hτ hF c hconst hbase).trans
    (hasVanishingPeriodicSums_inducedBaseCocycle_iff T hτ F (intervalIntegrable_fibre T hτ hF))

end Continuous

end ErgodicTheory
