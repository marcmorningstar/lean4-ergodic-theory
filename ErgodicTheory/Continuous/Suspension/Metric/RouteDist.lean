/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.StandardBorel
public import ErgodicTheory.Continuous.Suspension.Flow
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The route gauge on the constant-roof-1 suspension space

This module builds the **route gauge** modelled on the Bowen–Walters distance on the suspension
(mapping-torus) space `SuspensionSpace T hτ` of a base map `T : X ≃ᵐ X` over a metric base `X`
under the constant roof `τ ≡ 1`, together with the quotient topology of the suspension space.
The embedding metric `embDist`, compared with the route gauge by move bounds, is built in
`ErgodicTheory.Continuous.Suspension.Metric.BowenWalters`.

## The horizontal length and the route distance

Following Bowen–Walters (1972), Barreira–Radu–Wolf (Dyn. Syst. 19, 2004, §2.1) and
Ledrappier–Lima–Sarig, a *horizontal* segment joins two points `(x, t)` and `(y, t)` at a common
height `t ∈ [0, 1)`, and its length is the height-interpolated value

`hlen t x y = (1 − t) · d(x, y) + t · d(T x, T y)`

so that `hlen 0 = d(x, y)` and `hlen 1 = d(T x, T y)` — matching the seam gluing
`(x, 1) ∼ (T x, 0)`. A *vertical* segment moves along the flow at unit speed. The Bowen–Walters
distance is the infimum of the total length over all concatenations ("chains") of horizontal and
vertical segments.

Because the roof is constant `1` and `diam X ≤ 1`, that chain infimum, evaluated on the canonical
fundamental-domain representatives `(x, s), (y, u)` with `s, u ∈ [0, 1)`, is bi-Lipschitz to the
minimum of five explicit routes (this equivalence is not formalised here):

* **direct** (no seam crossed): `|s − u| + min (hlen s x y) (hlen u x y)`;
* **low** (both flow down to the floor, jump at height `0`): `s + u + d(x, y)`;
* **high** (both flow up to the seam, jump at height `1`): `(1 − s) + (1 − u) + d(T x, T y)`;
* **up-wrap** (`p` flows up through the top seam, `q` flows down to the floor):
  `(1 − s) + u + d(T x, y)`;
* **down-wrap** (mirror): `s + (1 − u) + d(x, T y)`.

The `low` and `high` routes are needed: the minimum of only the direct and two wrap routes is
not a metric (it fails the triangle inequality when `T` strongly contracts a pair,
because the cheap path climbs both fibres to the seam and traverses at cost `d(T x, T y)` without
crossing it). We take the five-route minimum as the *route distance* `routeDist`, and define
`suspensionDist` by applying `routeDist` to the canonical representatives obtained from
`ErgodicTheory.suspensionUnitFwd`.

## Main definitions

* `ErgodicTheory.hlen`, `routeDirect`, `routeLow`, `routeHigh`, `routeUp`, `routeDown`, `routeDist`:
  the height-interpolated horizontal length, the five routes and their minimum on `X × ℝ`.
* `ErgodicTheory.suspensionRep`: the canonical `[0, 1)`-representative `(X × ℝ)` of a class.
* `ErgodicTheory.suspensionDist`: the route-gauge distance on `SuspensionSpace T hτ`.

## Main results

* `suspensionDist_self`, `_comm`, `_nonneg`, `_eq_zero`, `suspensionDist_le_*`,
  `suspensionDist_lt_cases`: the route-gauge reflexivity/symmetry/nonnegativity/separation, route
  bounds and a case analysis of small distances.
* the quotient `TopologicalSpace` instance, continuity of the projection, and
  `CompactSpace (SuspensionSpace T hτ)` for a compact base.
-/

@[expose] public section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace ErgodicTheory


noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ)

/-! ### The height-interpolated horizontal length -/

/-- The **height-interpolated horizontal length** of the segment joining `(x, r)` and `(y, r)` in
the Bowen–Walters metric: `hlen r x y = (1 − r) · d(x, y) + r · d(T x, T y)`. At height `0` it is
`d(x, y)`, and at height `1` it is `d(T x, T y)`, matching the seam gluing `(x, 1) ∼ (T x, 0)`. -/
def hlen (r : ℝ) (x y : X) : ℝ := (1 - r) * dist x y + r * dist (T x) (T y)

omit [BorelSpace X] in
@[simp] theorem hlen_zero (x y : X) : hlen T 0 x y = dist x y := by simp [hlen]

omit [BorelSpace X] in
@[simp] theorem hlen_one (x y : X) : hlen T 1 x y = dist (T x) (T y) := by simp [hlen]

omit [BorelSpace X] in
/-- The horizontal length is symmetric in its two base points. -/
theorem hlen_comm (r : ℝ) (x y : X) : hlen T r x y = hlen T r y x := by
  simp only [hlen, dist_comm]

omit [BorelSpace X] in
@[simp] theorem hlen_self (r : ℝ) (x : X) : hlen T r x x = 0 := by simp [hlen]

omit [BorelSpace X] in
/-- The horizontal length is nonnegative on `[0, 1]`. -/
theorem hlen_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x y : X) : 0 ≤ hlen T r x y := by
  have h1 : 0 ≤ (1 - r) * dist x y := mul_nonneg (by linarith) dist_nonneg
  have h2 : 0 ≤ r * dist (T x) (T y) := mul_nonneg hr0 dist_nonneg
  simpa [hlen] using add_nonneg h1 h2

omit [BorelSpace X] in
/-- On `[0, 1]` the horizontal length vanishes exactly on the diagonal. -/
theorem hlen_eq_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {x y : X} (h : hlen T r x y = 0) :
    x = y := by
  have h1 : 0 ≤ (1 - r) * dist x y := mul_nonneg (by linarith) dist_nonneg
  have h2 : 0 ≤ r * dist (T x) (T y) := mul_nonneg hr0 dist_nonneg
  have hsum : (1 - r) * dist x y + r * dist (T x) (T y) = 0 := h
  have hle : (1 - r) * dist x y = 0 := by nlinarith
  have hdxy : dist x y = 0 := by
    have hrpos : 0 < 1 - r := by linarith
    have := mul_eq_zero.mp hle
    rcases this with h' | h'
    · exact absurd h' (by positivity)
    · exact h'
  exact (dist_eq_zero).mp hdxy

omit [BorelSpace X] in
/-- **Same-height triangle inequality** for the horizontal length: at a fixed height `r ∈ [0, 1]`
the map `hlen r` is a pseudometric on the base, being a nonnegative convex combination of the two
metrics `d` and `d ∘ (T × T)`. -/
theorem hlen_triangle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x y z : X) :
    hlen T r x z ≤ hlen T r x y + hlen T r y z := by
  have h1 : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  have h2 : dist (T x) (T z) ≤ dist (T x) (T y) + dist (T y) (T z) := dist_triangle _ _ _
  have hr' : (0 : ℝ) ≤ 1 - r := by linarith
  simp only [hlen]
  nlinarith [mul_le_mul_of_nonneg_left h1 hr', mul_le_mul_of_nonneg_left h2 hr0]

omit [BorelSpace X] in
/-- **Height-Lipschitz bound.** When the base has diameter `≤ 1`, varying the height changes the
horizontal length by at most the height gap: `|hlen r x y − hlen r' x y| ≤ |r − r'|`. Indeed
`hlen r x y − hlen r' x y = (r − r')·(d(T x, T y) − d(x, y))` and the second factor lies in
`[−1, 1]`. -/
theorem hlen_height_lipschitz (hdiam : ∀ a b : X, dist a b ≤ 1) (r r' : ℝ) (x y : X) :
    |hlen T r x y - hlen T r' x y| ≤ |r - r'| := by
  have hd1 : dist x y ≤ 1 := hdiam x y
  have hd2 : dist (T x) (T y) ≤ 1 := hdiam _ _
  have hn1 : (0 : ℝ) ≤ dist x y := dist_nonneg
  have hn2 : (0 : ℝ) ≤ dist (T x) (T y) := dist_nonneg
  have hkey : hlen T r x y - hlen T r' x y = (r - r') * (dist (T x) (T y) - dist x y) := by
    simp only [hlen]; ring
  rw [hkey, abs_mul]
  have hfac : |dist (T x) (T y) - dist x y| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  calc |r - r'| * |dist (T x) (T y) - dist x y| ≤ |r - r'| * 1 :=
        mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
    _ = |r - r'| := mul_one _

/-! ### The five routes and the route distance on `X × ℝ`

A finite minimum of only three routes (direct and the two seam-wraps) is not a metric: when `T`
strongly contracts a pair it violates the triangle inequality, because the cheapest path may climb
both fibres to the seam and traverse there at cost `d(T x, T y)` without crossing it (Barreira–
Radu–Wolf, Dyn. Syst. 19 (2004) §2.1, only claim a bi-Lipschitz equivalence of the finite minimum
to the chain-infimum metric). We therefore include the `low` and `high` routes below. -/

/-- The **direct route** (no seam crossed) between representatives `a = (x, s)` and `b = (y, u)`:
descend/ascend to a common height and jump horizontally, `|s − u| + min (hlen s x y) (hlen u x y)`.
-/
def routeDirect (a b : X × ℝ) : ℝ :=
  |a.2 - b.2| + min (hlen T a.2 a.1 b.1) (hlen T b.2 a.1 b.1)

/-- The **low route**: both points flow down to the floor and jump at height `0`,
`s + u + hlen 0 x y = s + u + d(x, y)`. -/
def routeLow (a b : X × ℝ) : ℝ := a.2 + b.2 + hlen T 0 a.1 b.1

/-- The **high route**: both points flow up to the seam and jump at height `1`,
`(1 − s) + (1 − u) + d(T x, T y)`. It is cheap exactly when `T` contracts the pair. -/
def routeHigh (a b : X × ℝ) : ℝ := (1 - a.2) + (1 - b.2) + dist (T a.1) (T b.1)

/-- The **up-wrap route**: `a` flows up through the top seam (arriving at base `T a.1`, height `0`),
`b` flows down to the floor, then a horizontal jump: `(1 − s) + u + d(T x, y)`. -/
def routeUp (a b : X × ℝ) : ℝ := (1 - a.2) + b.2 + dist (T a.1) b.1

/-- The **down-wrap route** (mirror of `routeUp`): `s + (1 − u) + d(x, T y)`. -/
def routeDown (a b : X × ℝ) : ℝ := a.2 + (1 - b.2) + dist a.1 (T b.1)

/-- The **route distance**: the minimum of the five routes (direct, low, high, up-wrap, down-wrap).
On canonical `[0, 1)`-representatives this is the bi-Lipschitz model of the Bowen–Walters distance.
-/
def routeDist (a b : X × ℝ) : ℝ :=
  min (routeDirect T a b)
    (min (routeLow T a b) (min (routeHigh T a b) (min (routeUp T a b) (routeDown T a b))))

omit [BorelSpace X] in
theorem routeDirect_comm (a b : X × ℝ) : routeDirect T a b = routeDirect T b a := by
  simp only [routeDirect, abs_sub_comm a.2 b.2]
  rw [hlen_comm T a.2 a.1 b.1, hlen_comm T b.2 a.1 b.1, min_comm]

omit [BorelSpace X] in
theorem routeLow_comm (a b : X × ℝ) : routeLow T a b = routeLow T b a := by
  simp only [routeLow]; rw [hlen_comm T 0 a.1 b.1]; ring

omit [BorelSpace X] in
theorem routeHigh_comm (a b : X × ℝ) : routeHigh T a b = routeHigh T b a := by
  simp only [routeHigh, dist_comm]; ring

omit [BorelSpace X] in
theorem routeUp_eq_routeDown_swap (a b : X × ℝ) : routeUp T a b = routeDown T b a := by
  simp only [routeUp, routeDown, dist_comm]; ring

omit [BorelSpace X] in
theorem routeDown_eq_routeUp_swap (a b : X × ℝ) : routeDown T a b = routeUp T b a := by
  rw [routeUp_eq_routeDown_swap]

omit [BorelSpace X] in
theorem routeDist_le_routeDirect' (a b : X × ℝ) : routeDist T a b ≤ routeDirect T a b :=
  min_le_left _ _

omit [BorelSpace X] in
theorem routeDist_le_routeLow' (a b : X × ℝ) : routeDist T a b ≤ routeLow T a b :=
  (min_le_right _ _).trans (min_le_left _ _)

omit [BorelSpace X] in
theorem routeDist_le_routeHigh' (a b : X × ℝ) : routeDist T a b ≤ routeHigh T a b :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

omit [BorelSpace X] in
theorem routeDist_le_routeUp' (a b : X × ℝ) : routeDist T a b ≤ routeUp T a b :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

omit [BorelSpace X] in
theorem routeDist_le_routeDown' (a b : X × ℝ) : routeDist T a b ≤ routeDown T a b :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

omit [BorelSpace X] in
theorem routeDist_le_swap (a b : X × ℝ) : routeDist T a b ≤ routeDist T b a := by
  refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
  · exact (routeDist_le_routeDirect' T a b).trans_eq (routeDirect_comm T a b)
  · exact (routeDist_le_routeLow' T a b).trans_eq (routeLow_comm T a b)
  · exact (routeDist_le_routeHigh' T a b).trans_eq (routeHigh_comm T a b)
  · exact (routeDist_le_routeDown' T a b).trans_eq (routeDown_eq_routeUp_swap T a b)
  · exact (routeDist_le_routeUp' T a b).trans_eq (routeUp_eq_routeDown_swap T a b)

omit [BorelSpace X] in
/-- The route distance is symmetric. -/
theorem routeDist_comm (a b : X × ℝ) : routeDist T a b = routeDist T b a :=
  le_antisymm (routeDist_le_swap T a b) (routeDist_le_swap T b a)

omit [BorelSpace X] in
/-- The direct route is nonnegative when the heights lie in `[0, 1]`. -/
theorem routeDirect_nonneg {a b : X × ℝ} (ha0 : 0 ≤ a.2) (ha1 : a.2 ≤ 1)
    (hb0 : 0 ≤ b.2) (hb1 : b.2 ≤ 1) : 0 ≤ routeDirect T a b := by
  have h1 : 0 ≤ hlen T a.2 a.1 b.1 := hlen_nonneg T ha0 ha1 _ _
  have h2 : 0 ≤ hlen T b.2 a.1 b.1 := hlen_nonneg T hb0 hb1 _ _
  have : 0 ≤ min (hlen T a.2 a.1 b.1) (hlen T b.2 a.1 b.1) := le_min h1 h2
  have habs : 0 ≤ |a.2 - b.2| := abs_nonneg _
  simpa [routeDirect] using add_nonneg habs this

omit [BorelSpace X] in
theorem routeLow_nonneg {a b : X × ℝ} (ha0 : 0 ≤ a.2) (hb0 : 0 ≤ b.2) :
    0 ≤ routeLow T a b := by
  have : 0 ≤ hlen T 0 a.1 b.1 := hlen_nonneg T le_rfl zero_le_one _ _
  simp only [routeLow]; linarith

omit [BorelSpace X] in
theorem routeHigh_nonneg {a b : X × ℝ} (ha1 : a.2 ≤ 1) (hb1 : b.2 ≤ 1) :
    0 ≤ routeHigh T a b := by
  have : 0 ≤ dist (T a.1) (T b.1) := dist_nonneg
  simp only [routeHigh]; linarith

omit [BorelSpace X] in
theorem routeHigh_pos {a b : X × ℝ} (ha1 : a.2 < 1) (hb1 : b.2 ≤ 1) : 0 < routeHigh T a b := by
  have : 0 ≤ dist (T a.1) (T b.1) := dist_nonneg
  simp only [routeHigh]; linarith

omit [BorelSpace X] in
theorem routeUp_pos {a b : X × ℝ} (ha1 : a.2 < 1) (hb0 : 0 ≤ b.2) : 0 < routeUp T a b := by
  have : 0 ≤ dist (T a.1) b.1 := dist_nonneg
  simp only [routeUp]; linarith

omit [BorelSpace X] in
theorem routeDown_pos {a b : X × ℝ} (hb1 : b.2 < 1) (ha0 : 0 ≤ a.2) : 0 < routeDown T a b := by
  have : 0 ≤ dist a.1 (T b.1) := dist_nonneg
  simp only [routeDown]; linarith

omit [BorelSpace X] in
theorem routeUp_nonneg {a b : X × ℝ} (ha1 : a.2 ≤ 1) (hb0 : 0 ≤ b.2) :
    0 ≤ routeUp T a b := by
  have : 0 ≤ dist (T a.1) b.1 := dist_nonneg
  simp only [routeUp]; linarith

omit [BorelSpace X] in
theorem routeDown_nonneg {a b : X × ℝ} (hb1 : b.2 ≤ 1) (ha0 : 0 ≤ a.2) :
    0 ≤ routeDown T a b := by
  have : 0 ≤ dist a.1 (T b.1) := dist_nonneg
  simp only [routeDown]; linarith

omit [BorelSpace X] in
/-- The route distance is nonnegative when the heights lie in `[0, 1]`. -/
theorem routeDist_nonneg {a b : X × ℝ} (ha0 : 0 ≤ a.2) (ha1 : a.2 ≤ 1)
    (hb0 : 0 ≤ b.2) (hb1 : b.2 ≤ 1) : 0 ≤ routeDist T a b :=
  le_min (routeDirect_nonneg T ha0 ha1 hb0 hb1)
    (le_min (routeLow_nonneg T ha0 hb0)
      (le_min (routeHigh_nonneg T ha1 hb1)
        (le_min (routeUp_nonneg T ha1 hb0) (routeDown_nonneg T hb1 ha0))))

/-! ### The canonical representative and the Bowen–Walters distance -/

variable (hτ1 : τ = fun _ => (1 : ℝ))

/-- The **canonical fundamental-domain representative** of a class `p`, a point `(x, s) ∈ X × ℝ`
with height `s ∈ [0, 1)`, extracted from `ErgodicTheory.suspensionUnitFwd`. -/
def suspensionRep (p : SuspensionSpace T hτ) : X × ℝ :=
  ((suspensionUnitFwd T hτ hτ1 p).1, ((suspensionUnitFwd T hτ hτ1 p).2 : ℝ))

omit [MetricSpace X] [BorelSpace X] in
/-- The height of a canonical representative lies in `[0, 1)`. -/
theorem suspensionRep_mem_Ico (p : SuspensionSpace T hτ) :
    (suspensionRep T hτ hτ1 p).2 ∈ Set.Ico (0 : ℝ) 1 :=
  (suspensionUnitFwd T hτ hτ1 p).2.2

omit [MetricSpace X] [BorelSpace X] in
theorem suspensionRep_nonneg (p : SuspensionSpace T hτ) : 0 ≤ (suspensionRep T hτ hτ1 p).2 :=
  (suspensionRep_mem_Ico T hτ hτ1 p).1

omit [MetricSpace X] [BorelSpace X] in
theorem suspensionRep_lt_one (p : SuspensionSpace T hτ) : (suspensionRep T hτ hτ1 p).2 < 1 :=
  (suspensionRep_mem_Ico T hτ hτ1 p).2

omit [MetricSpace X] [BorelSpace X] in
/-- Two classes with equal canonical representatives are equal (the representative map is
injective, being a section of the fundamental-domain bijection). -/
theorem suspensionRep_injective {p q : SuspensionSpace T hτ}
    (h : suspensionRep T hτ hτ1 p = suspensionRep T hτ hτ1 q) : p = q := by
  have hfwd : suspensionUnitFwd T hτ hτ1 p = suspensionUnitFwd T hτ hτ1 q := by
    have h' : ((suspensionUnitFwd T hτ hτ1 p).1, ((suspensionUnitFwd T hτ hτ1 p).2 : ℝ))
        = ((suspensionUnitFwd T hτ hτ1 q).1, ((suspensionUnitFwd T hτ hτ1 q).2 : ℝ)) := h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    exact Prod.ext h1 (Subtype.ext h2)
  calc p = suspensionUnitInv T hτ (suspensionUnitFwd T hτ hτ1 p) :=
          (suspensionUnitInv_fwd T hτ hτ1 p).symm
    _ = suspensionUnitInv T hτ (suspensionUnitFwd T hτ hτ1 q) := by rw [hfwd]
    _ = q := suspensionUnitInv_fwd T hτ hτ1 q

/-- The **Bowen–Walters distance** on the constant-roof suspension space: the route distance
between the canonical fundamental-domain representatives of the two classes. -/
def suspensionDist (p q : SuspensionSpace T hτ) : ℝ :=
  routeDist T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q)

omit [BorelSpace X] in
/-- The distance is nonnegative. -/
theorem suspensionDist_nonneg (p q : SuspensionSpace T hτ) : 0 ≤ suspensionDist T hτ hτ1 p q :=
  routeDist_nonneg T (suspensionRep_nonneg T hτ hτ1 p) (suspensionRep_lt_one T hτ hτ1 p).le
    (suspensionRep_nonneg T hτ hτ1 q) (suspensionRep_lt_one T hτ hτ1 q).le

omit [BorelSpace X] in
/-- The distance to self is zero. -/
theorem suspensionDist_self (p : SuspensionSpace T hτ) : suspensionDist T hτ hτ1 p p = 0 := by
  have hdir : routeDirect T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 p) = 0 := by
    simp [routeDirect]
  have hle : suspensionDist T hτ hτ1 p p ≤ 0 := by
    refine (min_le_left _ _).trans ?_
    exact hdir.le
  exact le_antisymm hle (suspensionDist_nonneg T hτ hτ1 p p)

omit [BorelSpace X] in
/-- The distance is symmetric. -/
theorem suspensionDist_comm (p q : SuspensionSpace T hτ) :
    suspensionDist T hτ hτ1 p q = suspensionDist T hτ hτ1 q p :=
  routeDist_comm T _ _

/-! ### Separation -/

omit [BorelSpace X] in
/-- **Separation.** The Bowen–Walters distance vanishes only on the diagonal: the high-, up- and
down-routes are strictly positive (heights are `< 1`), so a zero distance forces either the direct
route or the low route to zero. In the first case heights coincide and the bases agree
(`hlen_eq_zero`); in the second `s = u = 0` and `d(x, y) = 0`. Either way the representatives — and
hence the classes — coincide. -/
theorem suspensionDist_eq_zero {p q : SuspensionSpace T hτ}
    (h : suspensionDist T hτ hτ1 p q = 0) : p = q := by
  set a := suspensionRep T hτ hτ1 p with ha
  set b := suspensionRep T hτ hτ1 q with hb
  have ha0 : 0 ≤ a.2 := suspensionRep_nonneg T hτ hτ1 p
  have ha1 : a.2 < 1 := suspensionRep_lt_one T hτ hτ1 p
  have hb0 : 0 ≤ b.2 := suspensionRep_nonneg T hτ hτ1 q
  have hb1 : b.2 < 1 := suspensionRep_lt_one T hτ hτ1 q
  have hhi : 0 < routeHigh T a b := routeHigh_pos T ha1 hb1.le
  have hup : 0 < routeUp T a b := routeUp_pos T ha1 hb0
  have hdown : 0 < routeDown T a b := routeDown_pos T hb1 ha0
  have hdirnn : 0 ≤ routeDirect T a b := routeDirect_nonneg T ha0 ha1.le hb0 hb1.le
  have hlownn : 0 ≤ routeLow T a b := routeLow_nonneg T ha0 hb0
  have hzero : routeDist T a b = 0 := h
  have hR : 0 < min (routeHigh T a b) (min (routeUp T a b) (routeDown T a b)) :=
    lt_min hhi (lt_min hup hdown)
  -- the last three routes are strictly positive ⇒ direct or low route is zero
  have hcase : routeDirect T a b = 0 ∨ routeLow T a b = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hdc, hlc⟩ := hcon
    have hd' : 0 < routeDirect T a b := lt_of_le_of_ne hdirnn (Ne.symm hdc)
    have hl' : 0 < routeLow T a b := lt_of_le_of_ne hlownn (Ne.symm hlc)
    have hpos : 0 < routeDist T a b := lt_min hd' (lt_min hl' hR)
    linarith [hzero, hpos]
  have hrep : a = b := by
    rcases hcase with hdir0 | hlow0
    · have hmnn : 0 ≤ min (hlen T a.2 a.1 b.1) (hlen T b.2 a.1 b.1) :=
        le_min (hlen_nonneg T ha0 ha1.le _ _) (hlen_nonneg T hb0 hb1.le _ _)
      have habs0 : 0 ≤ |a.2 - b.2| := abs_nonneg _
      have hdirval : |a.2 - b.2| + min (hlen T a.2 a.1 b.1) (hlen T b.2 a.1 b.1) = 0 := hdir0
      have hheight : a.2 = b.2 := by
        have h1 : |a.2 - b.2| = 0 := by linarith
        have := abs_eq_zero.mp h1; linarith
      have hminz : min (hlen T a.2 a.1 b.1) (hlen T b.2 a.1 b.1) = 0 := by linarith
      have hhlen0 : hlen T a.2 a.1 b.1 = 0 := by
        rcases min_eq_iff.mp hminz with ⟨hA, _⟩ | ⟨hB, _⟩
        · exact hA
        · rw [hheight]; exact hB
      have hbase : a.1 = b.1 := hlen_eq_zero T ha0 ha1 hhlen0
      exact Prod.ext hbase hheight
    · have hdxy : 0 ≤ hlen T 0 a.1 b.1 := hlen_nonneg T le_rfl zero_le_one _ _
      have hlowval : a.2 + b.2 + hlen T 0 a.1 b.1 = 0 := hlow0
      have hs0 : a.2 = 0 := by linarith
      have hu0 : b.2 = 0 := by linarith
      have hhlen0 : hlen T 0 a.1 b.1 = 0 := by linarith
      have hbase : a.1 = b.1 := hlen_eq_zero T le_rfl zero_lt_one hhlen0
      exact Prod.ext hbase (by rw [hs0, hu0])
  exact suspensionRep_injective T hτ hτ1 hrep

/-! ### Representative values and route upper bounds -/

omit [MetricSpace X] [BorelSpace X] in
/-- The canonical representative of a class `[x, s]` with height `s ∈ [0, 1)` is `(x, s)` itself
(the fundamental domain is `X × [0, 1)` and the floor of `s` is `0`). -/
theorem suspensionRep_mk (x : X) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    suspensionRep T hτ hτ1 (suspensionMk T hτ (x, s)) = (x, s) := by
  have hy : suspensionUnitInv T hτ (x, ⟨s, hs⟩) = suspensionMk T hτ (x, s) := rfl
  have hfi := suspensionUnitFwd_inv T hτ hτ1 (x, ⟨s, hs⟩)
  rw [hy] at hfi
  unfold suspensionRep
  rw [hfi]

omit [MetricSpace X] [BorelSpace X] in
/-- A class is the projection of its own canonical representative: `[suspensionRep q] = q`. -/
theorem suspensionMk_suspensionRep (q : SuspensionSpace T hτ) :
    suspensionMk T hτ (suspensionRep T hτ hτ1 q) = q :=
  suspensionUnitInv_fwd T hτ hτ1 q

omit [BorelSpace X] in
/-- The distance is bounded by the direct route between the representatives. -/
theorem suspensionDist_le_routeDirect (p q : SuspensionSpace T hτ) :
    suspensionDist T hτ hτ1 p q
      ≤ routeDirect T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q) :=
  routeDist_le_routeDirect' T _ _

omit [BorelSpace X] in
/-- The distance is bounded by the low route between the representatives. -/
theorem suspensionDist_le_routeLow (p q : SuspensionSpace T hτ) :
    suspensionDist T hτ hτ1 p q
      ≤ routeLow T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q) :=
  routeDist_le_routeLow' T _ _

omit [BorelSpace X] in
/-- The distance is bounded by the high route between the representatives. -/
theorem suspensionDist_le_routeHigh (p q : SuspensionSpace T hτ) :
    suspensionDist T hτ hτ1 p q
      ≤ routeHigh T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q) :=
  routeDist_le_routeHigh' T _ _

omit [BorelSpace X] in
/-- The distance is bounded by the up-wrap route between the representatives. -/
theorem suspensionDist_le_routeUp (p q : SuspensionSpace T hτ) :
    suspensionDist T hτ hτ1 p q
      ≤ routeUp T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q) :=
  routeDist_le_routeUp' T _ _

omit [BorelSpace X] in
/-- The distance is bounded by the down-wrap route between the representatives. -/
theorem suspensionDist_le_routeDown (p q : SuspensionSpace T hτ) :
    suspensionDist T hτ hτ1 p q
      ≤ routeDown T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q) :=
  routeDist_le_routeDown' T _ _

omit [BorelSpace X] in
/-- **Horizontal upper bound.** Two points at a common height `s ∈ [0, 1)` are at distance at most
the interpolated horizontal length `hlen s x y`. -/
theorem suspensionDist_le_hlen (x y : X) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    suspensionDist T hτ hτ1 (suspensionMk T hτ (x, s)) (suspensionMk T hτ (y, s))
      ≤ hlen T s x y := by
  refine (suspensionDist_le_routeDirect T hτ hτ1 _ _).trans ?_
  rw [suspensionRep_mk T hτ hτ1 x hs, suspensionRep_mk T hτ hτ1 y hs]
  simp only [routeDirect]
  have : min (hlen T s x y) (hlen T s x y) = hlen T s x y := min_self _
  rw [sub_self, abs_zero, this, zero_add]

omit [BorelSpace X] in
/-- **Vertical upper bound.** Two points on a common fibre at heights `s, u ∈ [0, 1)` are at
distance at most `|s − u|` (move along the flow). -/
theorem suspensionDist_le_vertical (x : X) {s u : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    suspensionDist T hτ hτ1 (suspensionMk T hτ (x, s)) (suspensionMk T hτ (x, u))
      ≤ |s - u| := by
  refine (suspensionDist_le_routeDirect T hτ hτ1 _ _).trans (le_of_eq ?_)
  rw [suspensionRep_mk T hτ hτ1 x hs, suspensionRep_mk T hτ hτ1 x hu]
  simp only [routeDirect, hlen_self, min_self, add_zero]

omit [BorelSpace X] in
/-- **Seam upper bound.** A point `[x, s]` (height `s ∈ [0, 1)`) is within `1 − s` of the seam
image `[T x, 0]` (i.e. `[x, 1]`), via the up-wrap route. -/
theorem suspensionDist_le_seam (x : X) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    suspensionDist T hτ hτ1 (suspensionMk T hτ (x, s))
      (suspensionMk T hτ (T x, 0)) ≤ 1 - s := by
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_refl 0, one_pos⟩
  refine (suspensionDist_le_routeUp T hτ hτ1 _ _).trans (le_of_eq ?_)
  rw [suspensionRep_mk T hτ hτ1 x hs, suspensionRep_mk T hτ hτ1 (T x) h0]
  simp only [routeUp, dist_self, add_zero]

/-! ### Small distances -/

omit [BorelSpace X] in
/-- **Case lemma (lower bound).** If the Bowen–Walters distance between two classes is `< δ`, then
at least one of the five routes between the canonical representatives is `< δ`, giving a
same-strip / floor / seam / seam-up / seam-down alternative for a small distance. -/
theorem suspensionDist_lt_cases {p q : SuspensionSpace T hτ} {δ : ℝ}
    (h : suspensionDist T hτ hτ1 p q < δ) :
    routeDirect T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q) < δ ∨
      routeLow T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q) < δ ∨
      routeHigh T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q) < δ ∨
      routeUp T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q) < δ ∨
      routeDown T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q) < δ := by
  have h' : min (routeDirect T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q))
      (min (routeLow T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q))
        (min (routeHigh T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q))
          (min (routeUp T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q))
            (routeDown T (suspensionRep T hτ hτ1 p) (suspensionRep T hτ hτ1 q))))) < δ := h
  rcases min_lt_iff.mp h' with hd | h1
  · exact Or.inl hd
  rcases min_lt_iff.mp h1 with hl | h2
  · exact Or.inr (Or.inl hl)
  rcases min_lt_iff.mp h2 with hh | h3
  · exact Or.inr (Or.inr (Or.inl hh))
  rcases min_lt_iff.mp h3 with hu | hdn
  · exact Or.inr (Or.inr (Or.inr (Or.inl hu)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hdn)))

omit [BorelSpace X] in
/-- From a small direct route, the height gap is small. -/
theorem abs_height_lt_of_routeDirect_lt {a b : X × ℝ} {δ : ℝ}
    (ha0 : 0 ≤ a.2) (ha1 : a.2 ≤ 1) (hb0 : 0 ≤ b.2) (hb1 : b.2 ≤ 1)
    (h : routeDirect T a b < δ) : |a.2 - b.2| < δ := by
  have hmnn : 0 ≤ min (hlen T a.2 a.1 b.1) (hlen T b.2 a.1 b.1) :=
    le_min (hlen_nonneg T ha0 ha1 _ _) (hlen_nonneg T hb0 hb1 _ _)
  simp only [routeDirect] at h
  linarith

omit [BorelSpace X] in
/-- From a small direct route, the minimal horizontal length is small. -/
theorem min_hlen_lt_of_routeDirect_lt {a b : X × ℝ} {δ : ℝ}
    (h : routeDirect T a b < δ) :
    min (hlen T a.2 a.1 b.1) (hlen T b.2 a.1 b.1) < δ := by
  have habs : 0 ≤ |a.2 - b.2| := abs_nonneg _
  simp only [routeDirect] at h
  linarith

omit [BorelSpace X] in
/-- On the lower half of the fibre, the base distance is controlled by the horizontal length. -/
theorem dist_le_two_mul_hlen_of_height_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (x y : X) : dist x y ≤ 2 * hlen T r x y := by
  have h2 : 0 ≤ r * dist (T x) (T y) := mul_nonneg hr0 dist_nonneg
  have h1 : (1 / 2 : ℝ) * dist x y ≤ (1 - r) * dist x y :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  simp only [hlen]
  nlinarith

/-! ### The quotient topology and compactness -/

/-- The canonical **quotient topology** on the suspension space (the coinduced topology from
`X × ℝ` along the projection), mirroring the canonical `MeasurableSpace` instance. -/
instance instTopologicalSpaceSuspensionSpace :
    TopologicalSpace (SuspensionSpace T hτ) := by
  unfold SuspensionSpace
  infer_instance

omit [BorelSpace X] in
/-- The quotient projection `suspensionMk` is continuous for the quotient topology. -/
theorem continuous_suspensionMk : Continuous (suspensionMk T hτ) :=
  continuous_quotient_mk'

omit [BorelSpace X] in
include hτ1 in
/-- **Compactness.** For a compact base `X`, the constant-roof suspension space is compact: it is
the continuous image of the compact set `X × [0, 1]` under the projection `(x, t) ↦ [x, t]`, which
is surjective because every class has a representative with height in `[0, 1) ⊆ [0, 1]`. -/
theorem compactSpace_suspensionSpace [CompactSpace X] :
    CompactSpace (SuspensionSpace T hτ) := by
  have : CompactSpace ↥(Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont : Continuous (fun p : X × ↥(Set.Icc (0 : ℝ) 1) =>
      suspensionMk T hτ (p.1, (p.2 : ℝ))) :=
    (continuous_suspensionMk T hτ).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hsurj : Function.Surjective (fun p : X × ↥(Set.Icc (0 : ℝ) 1) =>
      suspensionMk T hτ (p.1, (p.2 : ℝ))) := by
    intro z
    refine Quotient.inductionOn z (fun p => ?_)
    obtain ⟨x, s⟩ := p
    refine ⟨(baseIter T hτ ⌊s⌋ x,
      ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩⟩), ?_⟩
    change suspensionMk T hτ (baseIter T hτ ⌊s⌋ x, Int.fract s) = suspensionMk T hτ (x, s)
    exact suspensionMk_unitCoord T hτ hτ1 x s
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (SuspensionSpace T hτ))
      = (fun p : X × ↥(Set.Icc (0 : ℝ) 1) => suspensionMk T hτ (p.1, (p.2 : ℝ))) '' Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ.mpr hsurj]
  rw [huniv]
  exact isCompact_univ.image hcont

end

end ErgodicTheory
