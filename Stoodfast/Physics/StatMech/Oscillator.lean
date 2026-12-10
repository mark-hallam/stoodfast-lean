/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.Canonical

/-!
# Physics layer · statistical mechanics · the quantum harmonic oscillator

A quantum harmonic oscillator of angular frequency `ω` has the levels `E_n = (n + 1/2) ε`,
`n = 0, 1, 2, ...`, with quantum `ε = ħω`. This file puts that ladder into the canonical
ensemble of `Stoodfast/Physics/StatMech/Canonical.lean` and reads off everything the
phonon, photon and Einstein-solid formulas need.

## Main results

No `sorry`, no new axioms.

* `hasSum_partitionFunction`, `partitionFunction_eq`: `Z = Σ_n exp(−β E_n)` is a geometric
  series with sum `e^{−βε/2} / (1 − e^{−βε})`.
* `meanEnergy_eq`: the canonical mean energy (the Boltzmann-weighted average
  `U = Σ E_n p_n` of `Canonical.lean`, through the theorem `U = −d ln Z/dβ`) is
  `ε (1/2 + 1/(e^{βε} − 1))`.
* `meanOccupation_eq`: the mean quantum number `⟨n⟩ = Σ n p_n` is the Bose–Einstein (Planck)
  occupation `1/(e^{βε} − 1)` (`planckOcc`).
* `hasDerivAt_meanEnergy_T`: at `β = 1/(kT)`, `dU/dT = k x² eˣ/(eˣ − 1)²` with `x = ε/(kT)`
  (the heat capacity of one oscillator; `heatCapacity_eq` with the `heatCapacity` of
  `Canonical.lean`).
* Limits of the two kernels:
  * `tendsto_einsteinFn_zero`: `x² eˣ/(eˣ−1)² → 1` as `x → 0`;
  * `einsteinFn_div_tendsto_atTop`: `x² eˣ/(eˣ−1)² ÷ x² e^{−x} → 1` as `x → ∞`;
  * `mul_planckOcc_tendsto_zero`: `x/(eˣ − 1) → 1` as `x → 0`;
  * `planckOcc_div_tendsto_atTop`: `(1/(eˣ − 1)) ÷ e^{−x} → 1` as `x → ∞`.
* `einsteinFn_pos`, `einsteinFn_le_one`: the bounds `0 < einsteinFn x ≤ 1` for `x > 0`.

## Assumptions

As definitions, never axioms: the level ladder `(n + 1/2) ε` with `ε > 0`
(standard quantum mechanics); the canonical ensemble of `Canonical.lean` with `β > 0`.

## Not proved

That a real vibration mode is harmonic; the quantum mechanics that
produces the ladder.

## References

* M. Planck, *Ann. Phys.* 4, 553 (1901) — the mean oscillator energy `ε/(e^{ε/kT} − 1)`.
* F. Reif, *Fundamentals of Statistical and Thermal Physics* (1965), ch. 7 (harmonic
  oscillator in the canonical ensemble) — section number to check.
* C. Kittel and H. Kroemer, *Thermal Physics*, 2nd ed. (1980), ch. 4 (Planck distribution,
  `⟨s⟩ = 1/(e^{ħω/τ} − 1)`).
-/

noncomputable section

namespace Stoodfast.Physics.StatMech.Oscillator

open Real Filter Topology Set Stoodfast.Physics.StatMech

/-! ## Definitions -/

/-- Level `n` of the harmonic oscillator, `E_n = (n + 1/2) ε` with `ε = ħω`. -/
def level (ε : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * ε

/-- Bose–Einstein (Planck) occupation `1/(eˣ − 1)` (Kittel & Kroemer ch. 4). -/
def planckOcc (x : ℝ) : ℝ := 1 / (exp x - 1)

/-- The Einstein kernel `x² eˣ/(eˣ − 1)²`: the heat capacity of one mode in units of `k`. -/
def einsteinFn (x : ℝ) : ℝ := x ^ 2 * exp x / (exp x - 1) ^ 2

/-- The oscillator levels are non-negative (stated as `−0 ≤ E_n`, the lower bound `−m` with
`m = 0` used by `Canonical.lean`). -/
lemma level_nonneg {ε : ℝ} (hε : 0 < ε) (n : ℕ) : -0 ≤ level ε n := by
  unfold level; rw [neg_zero]; positivity

/-! ## Partition function -/

/-- The Boltzmann series of the oscillator is geometric:
`Σ_n exp(−β E_n) = e^{−βε/2}/(1 − e^{−βε})` for `β, ε > 0`. -/
theorem hasSum_partitionFunction {ε β : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    HasSum (fun n : ℕ => exp (-β * level ε n)) (exp (-β * ε / 2) / (1 - exp (-β * ε))) := by
  have hr : exp (-β * ε) < 1 := by rw [exp_lt_one_iff]; nlinarith
  have hs := (hasSum_geometric_of_lt_one (exp_pos _).le hr).mul_left (exp (-β * ε / 2))
  rw [div_eq_mul_inv]
  convert hs using 1
  funext n
  rw [← exp_nat_mul, ← exp_add, level]
  congr 1; ring

/-- The Boltzmann series `Σ_n exp(−β E_n)` of the oscillator converges for `β, ε > 0`. -/
theorem summable_boltzmann {ε β : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    Summable (fun n : ℕ => exp (-β * level ε n)) :=
  (hasSum_partitionFunction hβ hε).summable

/-- `Z = e^{−βε/2}/(1 − e^{−βε})`. -/
theorem partitionFunction_eq {ε β : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    partitionFunction (level ε) β = exp (-β * ε / 2) / (1 - exp (-β * ε)) :=
  (hasSum_partitionFunction hβ hε).tsum_eq

/-! ## Mean energy and mean occupation -/

/-- **Planck's oscillator energy**: the canonical mean energy is `ε (1/2 + 1/(e^{βε} − 1))`. -/
theorem meanEnergy_eq {ε β : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    meanEnergy (level ε) β = ε * (1 / 2 + planckOcc (β * ε)) := by
  have hβ2 : β / 2 < β := by linarith
  rw [meanEnergy_eq_neg_deriv_log (level_nonneg hε) hβ2 (summable_boltzmann (by linarith) hε)]
  let F : ℝ → ℝ := fun b => -b * ε / 2 - log (1 - exp (-b * ε))
  have hlt : ∀ b, 0 < b → exp (-b * ε) < 1 := fun b hb => by
    rw [exp_lt_one_iff]; nlinarith
  have heq : (fun b => log (partitionFunction (level ε) b)) =ᶠ[𝓝 β] F := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    have h1 := hlt b hb
    rw [partitionFunction_eq hb hε, log_div (exp_pos _).ne' (by linarith), log_exp]
  have hne : 1 - exp (-β * ε) ≠ 0 := by linarith [hlt β hβ]
  have hexp : HasDerivAt (fun b => exp (-b * ε)) (exp (-β * ε) * (-1 * ε)) β :=
    ((hasDerivAt_neg β).mul_const ε).exp
  have hF : HasDerivAt F (-1 * ε / 2 - (0 - exp (-β * ε) * (-1 * ε)) / (1 - exp (-β * ε))) β :=
    (((hasDerivAt_neg β).mul_const ε).div_const 2).sub (((hasDerivAt_const β 1).sub hexp).log hne)
  rw [heq.deriv_eq, hF.deriv, planckOcc]
  have hpos : 1 < exp (β * ε) := one_lt_exp_iff.2 (by positivity)
  have hne2 : exp (β * ε) - 1 ≠ 0 := by linarith
  simp only [neg_mul, exp_neg] at hne ⊢
  have hE : exp (β * ε) ≠ 0 := (exp_pos _).ne'
  field_simp
  ring

/-- **Bose–Einstein occupation**: the mean quantum number `⟨n⟩ = Σ n p_n` equals
`1/(e^{βε} − 1)`. -/
theorem meanOccupation_eq {ε β : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    mean (fun n : ℕ => (n : ℝ)) (level ε) β = planckOcc (β * ε) := by
  have hs := summable_boltzmann hβ hε
  have hβ2 : β / 2 < β := by linarith
  have hsE : Summable fun n => level ε n * boltzmannProb (level ε) β n := by
    have := (summable_energy_mul_exp (level_nonneg hε) hβ2
      (summable_boltzmann (by linarith : 0 < β / 2) hε)).div_const (partitionFunction (level ε) β)
    refine this.congr fun n => ?_
    simp only [boltzmannProb, mul_div_assoc]
  have hsp := summable_boltzmannProb hs
  have hsum := tsum_boltzmannProb hs
  have hU := meanEnergy_eq hβ hε
  have hpt : (fun n : ℕ => (n : ℝ) * boltzmannProb (level ε) β n) =
      fun n => (1 / ε) * (level ε n * boltzmannProb (level ε) β n) -
        (1 / 2) * boltzmannProb (level ε) β n := by
    funext n; simp only [level]; field_simp; ring
  rw [mean, hpt, (hsE.mul_left _).tsum_sub (hsp.mul_left _), tsum_mul_left, tsum_mul_left, hsum]
  rw [meanEnergy, mean] at hU
  rw [hU]
  field_simp
  ring

/-! ## Heat capacity of one oscillator -/

/-- **Heat capacity of one mode**: `d/dT U(β = 1/(kT)) = k x² eˣ/(eˣ − 1)²`, `x = ε/(kT)`. -/
theorem hasDerivAt_meanEnergy_T {ε k T : ℝ} (hε : 0 < ε) (hk : 0 < k) (hT : 0 < T) :
    HasDerivAt (fun t => meanEnergy (level ε) (1 / (k * t))) (k * einsteinFn (ε / (k * T))) T := by
  set a := ε / k with ha
  have ha0 : 0 < a := div_pos hε hk
  let G : ℝ → ℝ := fun t => ε * (1 / 2 + 1 / (exp (a / t) - 1))
  have heq : (fun t => meanEnergy (level ε) (1 / (k * t))) =ᶠ[𝓝 T] G := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    have ht' : (0 : ℝ) < t := ht
    have hβ : 0 < 1 / (k * t) := by positivity
    have harg : 1 / (k * t) * ε = a / t := by rw [ha]; field_simp
    simp only [G, meanEnergy_eq hβ hε, planckOcc, harg]
  have hx : HasDerivAt (fun t => a / t) ((0 * T - a * 1) / T ^ 2) T :=
    (hasDerivAt_const T a).div (hasDerivAt_id' T) hT.ne'
  have hpos : 1 < exp (a / T) := one_lt_exp_iff.2 (by positivity)
  have hne : exp (a / T) - 1 ≠ 0 := by linarith
  have hG := (((hasDerivAt_const T (1 : ℝ)).div (hx.exp.sub_const 1) hne).const_add
    (1 / 2 : ℝ)).const_mul ε
  apply hG.congr_of_eventuallyEq heq |>.congr_deriv
  have harg : ε / (k * T) = a / T := by rw [ha]; field_simp
  rw [einsteinFn, harg]
  have hεa : ε = k * a := by rw [ha]; field_simp
  rw [hεa]
  generalize exp (a / T) = E at hne ⊢
  field_simp
  ring

/-- The heat capacity `C = dU/dT` of one oscillator (definition `heatCapacity` of
`Canonical.lean`) is `k x² eˣ/(eˣ − 1)²`. -/
theorem heatCapacity_eq {ε k T : ℝ} (hε : 0 < ε) (hk : 0 < k) (hT : 0 < T) :
    heatCapacity (level ε) k T = k * einsteinFn (ε / (k * T)) :=
  (hasDerivAt_meanEnergy_T hε hk hT).deriv

/-! ## Bounds and limits of the kernels -/

/-- `eˣ − 1 > 0` for `x > 0`. -/
lemma exp_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < exp x - 1 := by
  linarith [one_lt_exp_iff.2 hx]

/-- The Einstein kernel is positive for `x > 0`. -/
theorem einsteinFn_pos {x : ℝ} (hx : 0 < x) : 0 < einsteinFn x := by
  unfold einsteinFn; have := exp_sub_one_pos hx; positivity

/-- `x² eˣ ≤ (eˣ − 1)²`, i.e. `x ≤ 2 sinh(x/2)`. -/
theorem einsteinFn_le_one (x : ℝ) : einsteinFn x ≤ 1 := by
  unfold einsteinFn
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  have hpos : 0 < (exp x - 1) ^ 2 := by
    have : exp x - 1 ≠ 0 := by
      intro h0; exact h ((exp_eq_one_iff x).1 (by linarith))
    positivity
  rw [div_le_one hpos]
  -- `x e^{x/2} ≤ e^x − 1` in absolute value: use `|x| ≤ |2 sinh(x/2)|`
  have hh : exp x = exp (x / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; ring
  set u := exp (x / 2) with hu
  have hu0 : 0 < u := exp_pos _
  have hs : |x| ≤ |u - u⁻¹| := by
    have h1 : u - u⁻¹ = 2 * sinh (x / 2) := by
      rw [sinh_eq, hu, exp_neg]; ring
    rw [h1, abs_mul, abs_two]
    have h2 := Real.abs_sinh (x / 2)
    have h3 : |x / 2| ≤ |sinh (x / 2)| := by
      rcases le_total 0 (x / 2) with h4 | h4
      · rw [abs_of_nonneg h4, abs_of_nonneg (sinh_nonneg_iff.2 h4)]
        exact self_le_sinh_iff.2 h4
      · rw [abs_of_nonpos h4, abs_of_nonpos (sinh_nonpos_iff.2 h4)]
        have := sinh_le_self_iff.2 h4; linarith
    rw [abs_div, abs_two] at h3
    linarith
  have hsq : x ^ 2 ≤ (u - u⁻¹) ^ 2 := by
    have := mul_le_mul hs hs (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul, ← abs_mul, abs_mul_self, abs_mul_self] at this
    nlinarith
  rw [hh]
  have : (u ^ 2 - 1) ^ 2 = u ^ 2 * (u - u⁻¹) ^ 2 := by field_simp
  rw [this]
  nlinarith [sq_nonneg u]

/-- `x² eˣ/(eˣ − 1)² → 1` as `x → 0`, `x ≠ 0` (the classical, equipartition limit). -/
theorem tendsto_einsteinFn_zero : Tendsto einsteinFn (𝓝[≠] 0) (𝓝 1) := by
  have hslope : Tendsto (fun t : ℝ => (exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    have := (hasDerivAt_exp 0).tendsto_slope_zero
    simp only [zero_add, exp_zero, smul_eq_mul] at this
    refine this.congr (fun t => ?_)
    rw [div_eq_inv_mul]
  have hexp : Tendsto exp (𝓝[≠] 0) (𝓝 1) := by
    simpa using (continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := hexp.div (hslope.pow 2) (by norm_num)
  simp only [one_pow, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  have hE : exp x - 1 ≠ 0 := by
    intro h0; exact hx' ((exp_eq_one_iff x).1 (by linarith))
  simp only [Pi.div_apply, einsteinFn]
  field_simp

/-- `x/(eˣ − 1) → 1` as `x → 0`, `x ≠ 0` (Rayleigh–Jeans regime). -/
theorem mul_planckOcc_tendsto_zero : Tendsto (fun x => x * planckOcc x) (𝓝[≠] 0) (𝓝 1) := by
  have hslope : Tendsto (fun t : ℝ => (exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    have := (hasDerivAt_exp 0).tendsto_slope_zero
    simp only [zero_add, exp_zero, smul_eq_mul] at this
    refine this.congr (fun t => ?_)
    rw [div_eq_inv_mul]
  have h := hslope.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [planckOcc, inv_div]
  ring

/-- `(1/(eˣ − 1)) / e^{−x} = 1/(1 − e^{−x}) → 1` as `x → ∞` (Wien regime). -/
theorem planckOcc_div_tendsto_atTop :
    Tendsto (fun x => planckOcc x / exp (-x)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - exp (-x)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_exp_neg_atTop_nhds_zero)
  rw [sub_zero] at h1
  have h := h1.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h2 := exp_sub_one_pos hx
  have h4 : 0 < exp x := exp_pos x
  simp only [planckOcc, exp_neg]
  field_simp

/-- `x² eˣ/(eˣ − 1)² ÷ (x² e^{−x}) = (1/(1 − e^{−x}))² → 1` as `x → ∞` (exponential
freeze-out). -/
theorem einsteinFn_div_tendsto_atTop :
    Tendsto (fun x => einsteinFn x / (x ^ 2 * exp (-x))) atTop (𝓝 1) := by
  have h := planckOcc_div_tendsto_atTop.pow 2
  rw [one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h2 := exp_sub_one_pos hx
  have h4 : 0 < exp x := exp_pos x
  have hx0 : x ≠ 0 := hx.ne'
  simp only [planckOcc, einsteinFn, exp_neg]
  field_simp

/-! ## Units -/

open Dim in
/-- `βε = ε/(kT)` is dimensionless when `ε = ħω`: (J s)(s⁻¹)/((J K⁻¹) K). -/
theorem dim_x : (SI.dim_h * frequency) / (SI.dim_k * Θ) = (1 : Dim) := by dim_eq

end Stoodfast.Physics.StatMech.Oscillator

end

#print axioms Stoodfast.Physics.StatMech.Oscillator.partitionFunction_eq
#print axioms Stoodfast.Physics.StatMech.Oscillator.meanEnergy_eq
#print axioms Stoodfast.Physics.StatMech.Oscillator.meanOccupation_eq
#print axioms Stoodfast.Physics.StatMech.Oscillator.heatCapacity_eq
#print axioms Stoodfast.Physics.StatMech.Oscillator.einsteinFn_le_one
#print axioms Stoodfast.Physics.StatMech.Oscillator.tendsto_einsteinFn_zero
#print axioms Stoodfast.Physics.StatMech.Oscillator.einsteinFn_div_tendsto_atTop
#print axioms Stoodfast.Physics.StatMech.Oscillator.mul_planckOcc_tendsto_zero
#print axioms Stoodfast.Physics.StatMech.Oscillator.planckOcc_div_tendsto_atTop
