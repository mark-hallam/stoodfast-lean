/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.ODE.FirstOrderLinear

/-!
# Fields · acoustics · room acoustics

Reverberation time (Sabine, Eyring–Norris), the Schroeder frequency, the Hopkins–Stryker room
level and the mode frequencies of a rigid-walled rectangular room. The formulas are the
standard ones of statistical room acoustics (H. Kuttruff, *Room Acoustics*, chapters 3 and 5,
to check).

## Main results

No `sorry`, no new axioms.
* `sabine_decay`: if the sound energy obeys `E' = −(c A/(4V)) E`, then after the Sabine time
  `24 ln 10 · V/(c A)` it has fallen to exactly `10⁻⁶` of its starting value (60 dB). Uses the
  library's first-order linear uniqueness theorem.
* `sabine_millionfold`, `sabine_slope`: the spec's two rewritings of the Sabine time.
* `eyring_hard_walls`: with `α = 0` the Eyring–Norris time is `24 ln 10/(4 m c)`.
* `eyring_div_sabine_tendsto`: with no air absorption, Eyring time / Sabine time `→ 1` as
  `α → 0`.
* `schroeder_modal_overlap`: at the Schroeder frequency the leading-order modal density times
  the half-power bandwidth equals exactly 3.
* `hopkinsStryker_direct`, `hopkinsStryker_reverberant`: the direct-field (`R_c → ∞`) and
  reverberant-field (`r → ∞`) limits of the Hopkins–Stryker level.
* `roomMode_axial`, `roomMode_cubic`: axial modes and the cubic room.

## Assumptions

Diffuse-field energy balance for `sabine_decay` (a hypothesis); the other formulas are taken
as definitions.

## Not proved

The diffuse-field theory itself (mean free path `4V/S`), the Eyring derivation, the modal
density of a room, or that the rectangular-room modes solve the wave equation.
-/

noncomputable section

namespace Stoodfast.Fields.Acoustics.RoomAcoustics

open Real Filter Topology

/-! ## Sabine -/

/-- Sabine reverberation time `T₆₀ = 24 ln 10 · V/(c A)`. -/
def sabine (V A c : ℝ) : ℝ := 24 * log 10 * V / (c * A)

/-- **Sabine's time is the 60 dB decay time.** If the room's sound energy obeys the
diffuse-field balance `E' = −(c A/(4V)) E`, then `E (T₆₀) = E 0 · 10⁻⁶`. -/
theorem sabine_decay {V A c : ℝ} (hV : 0 < V) (hA : 0 < A) (hc : 0 < c) {E : ℝ → ℝ}
    (hE : ∀ t, HasDerivAt E (-(c * A / (4 * V)) * E t) t) :
    E (sabine V A c) = E 0 * (1 / 10) ^ 6 := by
  rw [Stoodfast.Physics.ODE.const_coeff_unique hE 0 (sabine V A c)]
  have h1 : -(c * A / (4 * V)) * (sabine V A c - 0) = -(((6 : ℕ) : ℝ) * log 10) := by
    unfold sabine
    push_cast
    field_simp
    ring
  rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_num

/-- Spec `limits[0]`: `4 ln(10⁶) V/(c A)` is the Sabine time. -/
theorem sabine_millionfold (V A c : ℝ) :
    4 * log ((10 : ℝ) ^ 6) * V / (c * A) = sabine V A c := by
  rw [Real.log_pow]
  unfold sabine
  push_cast
  ring

/-- Spec `limits[1]`: `60 · 4 V ln 10/(10 c A)` is the Sabine time. -/
theorem sabine_slope (V A c : ℝ) :
    60 * 4 * V * log 10 / (10 * c * A) = sabine V A c := by
  unfold sabine
  rcases eq_or_ne (c * A) 0 with h | h
  · rw [mul_assoc 10 c A, h]; simp
  · field_simp
    ring

/-! ## Eyring–Norris -/

/-- Eyring–Norris reverberation time with air absorption,
`T = 24 ln 10 · V/(c (−S ln(1 − α) + 4 m V))`. -/
def eyring (V S α m c : ℝ) : ℝ := 24 * log 10 * V / (c * (-S * log (1 - α) + 4 * m * V))

/-- Hard walls (`α = 0`): only the air absorbs and `T = 24 ln 10/(4 m c)`. -/
theorem eyring_hard_walls {V : ℝ} (hV : V ≠ 0) (S m c : ℝ) :
    eyring V S 0 m c = 24 * log 10 / (4 * m * c) := by
  unfold eyring
  simp only [sub_zero, log_one, mul_zero, zero_add]
  rcases eq_or_ne (m * c) 0 with h | h
  · have h' : c * (4 * m * V) = 0 := by linear_combination 4 * V * h
    have h'' : 4 * m * c = 0 := by linear_combination 4 * h
    rw [h', h'']; simp
  · have hm : m ≠ 0 := left_ne_zero_of_mul h
    have hc : c ≠ 0 := right_ne_zero_of_mul h
    field_simp

/-- `−ln(1 − α)` has derivative `1` at `α = 0`. -/
lemma hasDerivAt_neg_log_one_sub :
    HasDerivAt (fun a : ℝ => -log (1 - a)) 1 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by norm_num)).neg
  convert h using 1
  norm_num

/-- **Sabine limit** (spec `limits[0]`): without air absorption the ratio of the Eyring time to
the Sabine time `24 ln 10 · V/(c S α)` tends to `1` as `α → 0`. -/
theorem eyring_div_sabine_tendsto {V S c : ℝ} (hV : V ≠ 0) (hS : S ≠ 0) (hc : c ≠ 0) :
    Tendsto (fun α => eyring V S α 0 c / sabine V (S * α) c) (𝓝[≠] 0) (𝓝 1) := by
  have hs : Tendsto (slope (fun a : ℝ => -log (1 - a)) 0) (𝓝[≠] 0) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope.1 hasDerivAt_neg_log_one_sub
  have hinv := hs.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hs.eventually_ne one_ne_zero] with α hα hne
  have hα' : α ≠ 0 := hα
  have hl10 : log 10 ≠ 0 := by
    have : (0 : ℝ) < log 10 := Real.log_pos (by norm_num)
    exact this.ne'
  simp only [slope_def_field, sub_zero, log_one, neg_zero] at hne ⊢
  have hlog : log (1 - α) ≠ 0 := by
    intro h
    apply hne
    rw [h]
    simp
  unfold eyring sabine
  field_simp
  ring

/-! ## Schroeder frequency -/

/-- Schroeder frequency `f_s = √(c³ T₆₀/(4 ln 10 · V))`. -/
def schroeder (c T V : ℝ) : ℝ := √(c ^ 3 * T / (4 * log 10 * V))

/-- **Defining condition of the Schroeder frequency.** At `f = f_s` the leading-order modal
density `4π V f²/c³` times the half-power bandwidth `3 ln 10/(π T₆₀)` is exactly `3` (a modal
overlap of three). -/
theorem schroeder_modal_overlap {c T V : ℝ} (hc : 0 < c) (hT : 0 < T) (hV : 0 < V) :
    4 * π * V * schroeder c T V ^ 2 / c ^ 3 * (3 * log 10 / (π * T)) = 3 := by
  have hl : 0 < log 10 := Real.log_pos (by norm_num)
  unfold schroeder
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- Spec `limits[0]`: the same frequency written from the defining condition. -/
theorem schroeder_from_condition {c T V : ℝ} (hT : 0 < T) (hV : 0 < V) :
    √(3 * c ^ 3 / (4 * π * V * (3 * log 10 / (π * T)))) = schroeder c T V := by
  have hl : 0 < log 10 := Real.log_pos (by norm_num)
  unfold schroeder
  congr 1
  field_simp

/-! ## Hopkins–Stryker -/

/-- Hopkins–Stryker room level `L_p = L_w + 10 log₁₀(S₀ (Q/(4π r²) + 4/R_c))`. -/
def hopkinsStryker (Lw S0 Q r Rc : ℝ) : ℝ :=
  Lw + 10 * log (S0 * (Q / (4 * π * r ^ 2) + 4 / Rc)) / log 10

/-- Direct field (spec `limits[0]`): as the room constant `R_c → ∞` the level tends to
`L_w + 10 log₁₀(S₀ Q/(4π r²))`. -/
theorem hopkinsStryker_direct {S0 Q r : ℝ} (Lw : ℝ) (hS : 0 < S0) (hQ : 0 < Q) (hr : 0 < r) :
    Tendsto (fun Rc => hopkinsStryker Lw S0 Q r Rc) atTop
      (𝓝 (Lw + 10 * log (S0 * Q / (4 * π * r ^ 2)) / log 10)) := by
  have h0 : Tendsto (fun Rc : ℝ => 4 / Rc) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun Rc : ℝ => S0 * (Q / (4 * π * r ^ 2) + 4 / Rc)) atTop
      (𝓝 (S0 * Q / (4 * π * r ^ 2))) := by
    have := (h0.const_add (Q / (4 * π * r ^ 2))).const_mul S0
    rwa [add_zero, ← mul_div_assoc] at this
  have h2 := h1.log (by positivity)
  exact ((h2.const_mul 10).div_const (log 10)).const_add Lw

/-- Reverberant field (spec `limits[1]`): as the distance `r → ∞` the level tends to
`L_w + 10 log₁₀(4 S₀/R_c)`. -/
theorem hopkinsStryker_reverberant {S0 Rc : ℝ} (Lw Q : ℝ) (hS : 0 < S0) (hR : 0 < Rc) :
    Tendsto (fun r => hopkinsStryker Lw S0 Q r Rc) atTop
      (𝓝 (Lw + 10 * log (4 * S0 / Rc) / log 10)) := by
  have h0 : Tendsto (fun r : ℝ => Q / (4 * π * r ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity))
  have h1 : Tendsto (fun r : ℝ => S0 * (Q / (4 * π * r ^ 2) + 4 / Rc)) atTop
      (𝓝 (4 * S0 / Rc)) := by
    have := (h0.add_const (4 / Rc)).const_mul S0
    rw [zero_add] at this
    convert this using 2
    ring
  have h2 := h1.log (by positivity)
  exact ((h2.const_mul 10).div_const (log 10)).const_add Lw

/-! ## Rectangular room modes -/

/-- Mode frequency of a rigid-walled rectangular room,
`f = (c/2) √((n_x/L_x)² + (n_y/L_y)² + (n_z/L_z)²)`. -/
def roomMode (c nx ny nz Lx Ly Lz : ℝ) : ℝ :=
  c / 2 * √((nx / Lx) ^ 2 + (ny / Ly) ^ 2 + (nz / Lz) ^ 2)

/-- Axial mode (spec `limits[0]`): with `n_y = n_z = 0` the frequency is the closed-tube
resonance `c n_x/(2 L_x)`. -/
theorem roomMode_axial {nx Lx : ℝ} (c Ly Lz : ℝ) (hn : 0 ≤ nx) (hL : 0 < Lx) :
    roomMode c nx 0 0 Lx Ly Lz = c * nx / (2 * Lx) := by
  unfold roomMode
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Real.sqrt_sq (div_nonneg hn hL.le)]
  field_simp

/-- Cubic room (spec `limits[2]`): `f = c √(n_x² + n_y² + n_z²)/(2 L)`. -/
theorem roomMode_cubic {L : ℝ} (c nx ny nz : ℝ) (hL : 0 < L) :
    roomMode c nx ny nz L L L = c * √(nx ^ 2 + ny ^ 2 + nz ^ 2) / (2 * L) := by
  unfold roomMode
  have h : (nx / L) ^ 2 + (ny / L) ^ 2 + (nz / L) ^ 2 = (nx ^ 2 + ny ^ 2 + nz ^ 2) / L ^ 2 := by
    field_simp
  rw [h, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hL.le]
  field_simp

end Stoodfast.Fields.Acoustics.RoomAcoustics

end

#print axioms Stoodfast.Fields.Acoustics.RoomAcoustics.sabine_decay
#print axioms Stoodfast.Fields.Acoustics.RoomAcoustics.eyring_div_sabine_tendsto
#print axioms Stoodfast.Fields.Acoustics.RoomAcoustics.schroeder_modal_overlap
#print axioms Stoodfast.Fields.Acoustics.RoomAcoustics.hopkinsStryker_direct
#print axioms Stoodfast.Fields.Acoustics.RoomAcoustics.hopkinsStryker_reverberant
#print axioms Stoodfast.Fields.Acoustics.RoomAcoustics.roomMode_cubic
