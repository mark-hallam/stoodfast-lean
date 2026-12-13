/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · superconductivity · critical state, flux creep, thin films and fluctuations

Seven closed forms (M. Tinkham, *Introduction to Superconductivity*, 2nd ed., chapters 4, 5,
8 and 9, to check), each taken as a definition, with its model equation or stated limits
proved.

## Main results

No `sorry`, no new axioms.
* Bean slab, descending branch: `beanM_full_reversal` (`M = J_c a/2` once
  `H_m − H ≥ 2 J_c a`), `beanM_partial` (the parabolic branch
  `M = −J_c a/2 + (H_m − H) − (H_m − H)²/(4 J_c a)` before that), `beanM_turning`.
* Anderson–Kim creep: `hasDerivAt_andersonKim` (the logarithmic decay solves the activated
  creep equation `M' = −(M_c k_B T/(U₀ t₀)) exp(−U₀ (1 − M/M_c)/(k_B T))`),
  `andersonKim_zero`, `andersonKim_high_barrier`.
* Norris strip: `norrisQ_full_penetration` (`Q → μ₀ I_c² (2 log 2 − 1)/π` as the current
  ratio tends to one), `norrisQ_zero`.
* Tinkham thin film: `tinkham_equation` (the formula solves
  `B |sin θ|/B_⊥ + (B cos θ/B_∥)² = 1`), `tinkham_parallel`, `tinkham_perpendicular`.
* Kinetic inductance: `tendsto_tanh_atTop`, `kineticInductance_zero_temperature`.
* Halperin–Nelson: `halperinNelson_high_temperature` (`R → R₀` as `T → ∞`).
* Aslamazov–Larkin: `aslamazovLarkin_near_Tc` (the `log(T/T_c)` form over the
  `T_c/(T − T_c)` form tends to one as `T → T_c⁺`).

## Assumptions

The Bean critical state with constant `J_c`; a pinning barrier falling linearly with
magnetisation; the stated closed forms as definitions.

## Not proved

The field profiles of the Bean slab; the Norris conformal-map solution and its low-current
`F⁴` law; the Ginzburg–Landau derivation of Tinkham's formula; the Mattis–Bardeen,
Kosterlitz–Thouless and fluctuation theories behind the last three.
-/

noncomputable section

namespace Stoodfast.Fields.Superconductivity.CriticalState

open Real Filter Topology

/-! ## Bean critical state (spec `bean-critical-state-magnetization`) -/

/-- Magnetisation of a Bean slab of half-width `a` on the descending branch from the turning
field `H_m`: with `p = (H_m − H)/2 + J_c a − |(H_m − H)/2 − J_c a|`,
`M = −J_c a/2 + p − p²/(4 J_c a)`. -/
def beanM (H Hm Jc a : ℝ) : ℝ :=
  -Jc * a / 2 + (Hm - H) / 2 + Jc * a - |(Hm - H) / 2 - Jc * a| -
    ((Hm - H) / 2 + Jc * a - |(Hm - H) / 2 - Jc * a|) ^ 2 / (4 * Jc * a)

/-- Fully reversed critical state (spec `limits[0]`): `M = J_c a/2` once
`H_m − H ≥ 2 J_c a`. -/
theorem beanM_full_reversal {H Hm Jc a : ℝ} (hJa : Jc * a ≠ 0) (h : 2 * Jc * a ≤ Hm - H) :
    beanM H Hm Jc a = Jc * a / 2 := by
  have hJ : Jc ≠ 0 := left_ne_zero_of_mul hJa
  have ha : a ≠ 0 := right_ne_zero_of_mul hJa
  rw [beanM, abs_of_nonneg (by linarith)]
  field_simp
  ring

/-- Partial reversal: for `H_m − H ≤ 2 J_c a` the magnetisation is the parabola
`M = −J_c a/2 + (H_m − H) − (H_m − H)²/(4 J_c a)`, whose first-order part is the spec's
"small reversal" form `−J_c a/2 + (H_m − H)` (perfect screening of the field change). -/
theorem beanM_partial {H Hm Jc a : ℝ} (hJa : Jc * a ≠ 0) (h : Hm - H ≤ 2 * Jc * a) :
    beanM H Hm Jc a = -Jc * a / 2 + (Hm - H) - (Hm - H) ^ 2 / (4 * Jc * a) := by
  have hJ : Jc ≠ 0 := left_ne_zero_of_mul hJa
  have ha : a ≠ 0 := right_ne_zero_of_mul hJa
  rw [beanM, abs_of_nonpos (by linarith)]
  field_simp
  ring

/-- At the turning field the slab carries the full critical-state magnetisation
`−J_c a/2`. -/
theorem beanM_turning {Jc a : ℝ} (hJ : 0 < Jc) (ha : 0 < a) (Hm : ℝ) :
    beanM Hm Hm Jc a = -Jc * a / 2 := by
  have h := beanM_partial (H := Hm) (Hm := Hm) (mul_pos hJ ha).ne' (by nlinarith [mul_pos hJ ha])
  rw [h]
  simp

/-! ## Anderson–Kim flux creep (spec `anderson-kim-flux-creep`) -/

/-- Anderson–Kim logarithmic decay `M = M_c (1 − (k_B T/U₀) log(1 + t/t₀))`. -/
def andersonKim (Mc kB T U0 t0 t : ℝ) : ℝ := Mc * (1 - kB * T / U0 * log (1 + t / t0))

/-- The decay starts from the critical-state magnetisation. -/
theorem andersonKim_zero (Mc kB T U0 t0 : ℝ) : andersonKim Mc kB T U0 t0 0 = Mc := by
  simp [andersonKim]

/-- The logarithmic decay solves the thermally activated creep equation with a barrier that
falls linearly with magnetisation, `U = U₀ (1 − M/M_c)`:
`M' = −(M_c k_B T/(U₀ t₀)) · exp(−U₀ (1 − M/M_c)/(k_B T))`. -/
theorem hasDerivAt_andersonKim {Mc kB T U0 t0 t : ℝ} (hMc : Mc ≠ 0) (hkT : kB * T ≠ 0)
    (hU : U0 ≠ 0) (ht0 : 0 < t0) (ht : 0 ≤ t) :
    HasDerivAt (andersonKim Mc kB T U0 t0)
      (-(Mc * kB * T / (U0 * t0)) *
        exp (-(U0 * (1 - andersonKim Mc kB T U0 t0 t / Mc) / (kB * T)))) t := by
  have hk : kB ≠ 0 := left_ne_zero_of_mul hkT
  have hT : T ≠ 0 := right_ne_zero_of_mul hkT
  have hx : 0 < 1 + t / t0 := by positivity
  have h := (((((hasDerivAt_id' t).div_const t0).const_add 1).log hx.ne').const_mul
    (kB * T / U0)).const_sub 1 |>.const_mul Mc
  have e : U0 * (1 - andersonKim Mc kB T U0 t0 t / Mc) / (kB * T) = log (1 + t / t0) := by
    rw [andersonKim]
    field_simp
    ring
  rw [e, exp_neg, exp_log hx]
  unfold andersonKim
  convert h using 1
  field_simp

/-- High barrier (spec `limits[2]`): `M → M_c` as `U₀ → ∞`. -/
theorem andersonKim_high_barrier (Mc kB T t0 t : ℝ) :
    Tendsto (fun U0 => andersonKim Mc kB T U0 t0 t) atTop (𝓝 Mc) := by
  have h0 : Tendsto (fun U0 : ℝ => kB * T / U0) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := ((h0.mul_const (log (1 + t / t0))).const_sub 1).const_mul Mc
  simpa [andersonKim] using h

/-! ## Norris strip (spec `norris-strip-ac-loss`) -/

/-- Norris hysteresis loss per cycle and unit length of a thin strip, `F = I_peak/I_c`:
`Q = (μ₀ I_c²/π)·((1 − F) log(1 − F) + (1 + F) log(1 + F) − F²)`. -/
def norrisQ (μ0 Ic F : ℝ) : ℝ :=
  μ0 * Ic ^ 2 / π * ((1 - F) * log (1 - F) + (1 + F) * log (1 + F) - F ^ 2)

/-- No current, no loss. -/
theorem norrisQ_zero (μ0 Ic : ℝ) : norrisQ μ0 Ic 0 = 0 := by
  simp [norrisQ]

/-- The Norris loss is a continuous function of the current ratio (including the endpoint
`F = 1`, where `(1 − F) log(1 − F)` extends by zero). -/
theorem continuous_norrisQ (μ0 Ic : ℝ) : Continuous (norrisQ μ0 Ic) := by
  have h1 : Continuous fun F : ℝ => (1 - F) * log (1 - F) :=
    continuous_mul_log.comp (continuous_const.sub continuous_id)
  have h2 : Continuous fun F : ℝ => (1 + F) * log (1 + F) :=
    continuous_mul_log.comp (continuous_const.add continuous_id)
  exact ((h1.add h2).sub (continuous_pow 2)).const_mul _

/-- Full penetration (spec `limits[1]`): as `F → 1⁻`,
`Q → (μ₀ I_c²/π)·(2 log 2 − 1)`. -/
theorem norrisQ_full_penetration (μ0 Ic : ℝ) :
    Tendsto (norrisQ μ0 Ic) (𝓝[<] 1) (𝓝 (μ0 * Ic ^ 2 / π * (2 * log 2 - 1))) := by
  have h := ((continuous_norrisQ μ0 Ic).tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have e : norrisQ μ0 Ic 1 = μ0 * Ic ^ 2 / π * (2 * log 2 - 1) := by
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [norrisQ, sub_self, zero_mul, zero_add, h2]
    ring
  rwa [e] at h

/-! ## Tinkham angular critical field (spec `tinkham-angular-critical-field`) -/

/-- Tinkham's critical field of a thin film at angle `θ` from the film plane:
`B_c = 2/(|sin θ|/B_⊥ + √((sin θ/B_⊥)² + 4 (cos θ/B_∥)²))`. -/
def tinkham (Bp Bpar θ : ℝ) : ℝ :=
  2 / (|sin θ| / Bp + √((sin θ / Bp) ^ 2 + 4 * (cos θ / Bpar) ^ 2))

/-- The formula solves Tinkham's thin-film equation
`B_c |sin θ|/B_⊥ + (B_c cos θ/B_∥)² = 1`. -/
theorem tinkham_equation {Bp Bpar : ℝ} (hp : 0 < Bp) (hpar : 0 < Bpar) (θ : ℝ) :
    tinkham Bp Bpar θ * |sin θ| / Bp + (tinkham Bp Bpar θ * cos θ / Bpar) ^ 2 = 1 := by
  have hsq : (sin θ / Bp) ^ 2 = (|sin θ| / Bp) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  rw [tinkham, hsq]
  have hu0 : 0 ≤ |sin θ| / Bp := by positivity
  have hw0 : 0 ≤ (cos θ / Bpar) ^ 2 := by positivity
  generalize hu : |sin θ| / Bp = u at *
  generalize hw : (cos θ / Bpar) ^ 2 = w at *
  have hs : √(u ^ 2 + 4 * w) ^ 2 = u ^ 2 + 4 * w := sq_sqrt (by positivity)
  have hs0 := sqrt_nonneg (u ^ 2 + 4 * w)
  have hpos : 0 < u + √(u ^ 2 + 4 * w) := by
    by_contra hcon
    have hu' : u = 0 := by linarith
    have hs' : √(u ^ 2 + 4 * w) = 0 := by linarith
    have hw' : w = 0 := by
      rw [hs', hu'] at hs
      linarith
    have h1 : sin θ = 0 := by
      rw [← hu, div_eq_zero_iff] at hu'
      rcases hu' with h | h
      · exact abs_eq_zero.1 h
      · exact absurd h hp.ne'
    have h2 : cos θ = 0 := by
      rw [← hw] at hw'
      rcases div_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 hw') with h | h
      · exact h
      · exact absurd h hpar.ne'
    have h3 := sin_sq_add_cos_sq θ
    rw [h1, h2] at h3
    norm_num at h3
  have e : 2 / (u + √(u ^ 2 + 4 * w)) * |sin θ| / Bp +
      (2 / (u + √(u ^ 2 + 4 * w)) * cos θ / Bpar) ^ 2 =
      2 / (u + √(u ^ 2 + 4 * w)) * u + (2 / (u + √(u ^ 2 + 4 * w))) ^ 2 * w := by
    rw [← hu, ← hw]
    ring
  rw [e]
  field_simp
  linear_combination (-1 : ℝ) * hs

/-- Parallel field (spec `limits[0]`): `B_c = B_∥` at `θ = 0`. -/
theorem tinkham_parallel (Bp : ℝ) {Bpar : ℝ} (hpar : 0 < Bpar) : tinkham Bp Bpar 0 = Bpar := by
  have h : (4 : ℝ) * (1 / Bpar) ^ 2 = (2 / Bpar) ^ 2 := by ring
  rw [tinkham, sin_zero, cos_zero, abs_zero, zero_div, zero_pow two_ne_zero, zero_add,
    zero_add, h, sqrt_sq (by positivity)]
  field_simp

/-- Perpendicular field (spec `limits[1]`): `B_c = B_⊥` at `θ = π/2`. -/
theorem tinkham_perpendicular {Bp : ℝ} (hp : 0 < Bp) (Bpar : ℝ) :
    tinkham Bp Bpar (π / 2) = Bp := by
  rw [tinkham, sin_pi_div_two, cos_pi_div_two, abs_one, zero_div, zero_pow two_ne_zero, mul_zero,
    add_zero, sqrt_sq (by positivity)]
  field_simp
  ring

/-! ## Kinetic inductance (spec `kinetic-inductance-thin-film`) -/

/-- `tanh x = (1 − e^{−2x})/(1 + e^{−2x})`. -/
lemma tanh_eq_exp_neg (x : ℝ) : tanh x = (1 - exp (-(2 * x))) / (1 + exp (-(2 * x))) := by
  have h1 : exp (-(2 * x)) = exp (-x) / exp x := by
    rw [← exp_sub]
    congr 1
    ring
  have h2 := exp_pos x
  have h3 := exp_pos (-x)
  have h4 : exp x + exp (-x) ≠ 0 := by positivity
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, h1]
  field_simp

/-- `tanh x → 1` as `x → ∞`. -/
theorem tendsto_tanh_atTop : Tendsto tanh atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => exp (-(2 * x))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h0 |>.div
    ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)
  rw [sub_zero, add_zero, div_one] at h
  exact h.congr (fun x => (tanh_eq_exp_neg x).symm)

/-- Kinetic inductance per square of a dirty film:
`L_k = ħ R_n/(π Δ tanh(Δ/(2 k_B T)))`. -/
def kineticInductance (ħ kB Rn Δ T : ℝ) : ℝ := ħ * Rn / (π * Δ * tanh (Δ / (2 * kB * T)))

/-- Zero temperature (spec `limits[0]`): `L_k → ħ R_n/(π Δ)` as `T → 0⁺`. -/
theorem kineticInductance_zero_temperature (ħ Rn : ℝ) {kB Δ : ℝ} (hk : 0 < kB) (hΔ : 0 < Δ) :
    Tendsto (fun T => kineticInductance ħ kB Rn Δ T) (𝓝[>] 0) (𝓝 (ħ * Rn / (π * Δ))) := by
  have h1 : Tendsto (fun T : ℝ => Δ / (2 * kB * T)) (𝓝[>] 0) atTop := by
    have hc : 0 < Δ / (2 * kB) := by positivity
    have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hc
    refine h.congr (fun T => ?_)
    ring
  have h2 := tendsto_tanh_atTop.comp h1
  have h3 := (tendsto_const_nhds (x := ħ * Rn)).div (h2.const_mul (π * Δ))
    (by rw [mul_one]; positivity)
  rw [mul_one] at h3
  exact h3

/-! ## Halperin–Nelson resistance (spec `halperin-nelson-bkt-resistance`) -/

/-- Halperin–Nelson sheet resistance above the BKT transition:
`R = R₀ exp(−b/√(T/T_BKT − 1))`. -/
def halperinNelson (T TB R0 b : ℝ) : ℝ := R0 * exp (-b / √(T / TB - 1))

/-- High temperature (spec `limits[0]`): `R → R₀` as `T → ∞`. -/
theorem halperinNelson_high_temperature {TB : ℝ} (hTB : 0 < TB) (R0 b : ℝ) :
    Tendsto (fun T => halperinNelson T TB R0 b) atTop (𝓝 R0) := by
  have h1 : Tendsto (fun T : ℝ => T / TB - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_id.atTop_div_const hTB)
  have h2 : Tendsto (fun T : ℝ => -b / √(T / TB - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp h1)
  have h3 := ((continuous_exp.tendsto 0).comp h2).const_mul R0
  rw [exp_zero, mul_one] at h3
  exact h3

/-! ## Aslamazov–Larkin paraconductivity (spec `aslamazov-larkin-paraconductivity`) -/

/-- Aslamazov–Larkin excess conductivity of a film of thickness `d`:
`σ = e²/(16 ħ d log(T/T_c))`. -/
def aslamazovLarkin (e ħ d T Tc : ℝ) : ℝ := e ^ 2 / (16 * ħ * d * log (T / Tc))

/-- Near the transition (spec `limits[0]`): as `T → T_c⁺` the ratio of the exact form to
`e² T_c/(16 ħ d (T − T_c))` tends to one. -/
theorem aslamazovLarkin_near_Tc {e ħ d Tc : ℝ} (he : e ≠ 0) (hħ : ħ ≠ 0) (hd : d ≠ 0)
    (hTc : 0 < Tc) :
    Tendsto (fun T => aslamazovLarkin e ħ d T Tc / (e ^ 2 * Tc / (16 * ħ * d * (T - Tc))))
      (𝓝[>] Tc) (𝓝 1) := by
  have hder : HasDerivAt (fun T : ℝ => log (T / Tc)) (1 / Tc) Tc := by
    have h := ((hasDerivAt_id' Tc).div_const Tc).log (by rw [div_self hTc.ne']; norm_num)
    convert h using 1
    field_simp
  have hs := (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
    (nhdsWithin_mono Tc (show Set.Ioi Tc ⊆ {Tc}ᶜ from fun x hx => ne_of_gt hx))
  have h := ((hs.mul_const Tc).inv₀ (by rw [one_div, inv_mul_cancel₀ hTc.ne']; norm_num))
  rw [one_div, inv_mul_cancel₀ hTc.ne', inv_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' : Tc < T := hT
  have hL : 0 < log (T / Tc) := log_pos ((one_lt_div hTc).2 hT')
  have h1 : T - Tc ≠ 0 := by linarith
  rw [aslamazovLarkin, slope_def_field, div_self hTc.ne', log_one, sub_zero]
  field_simp

end Stoodfast.Fields.Superconductivity.CriticalState

#print axioms Stoodfast.Fields.Superconductivity.CriticalState.beanM_full_reversal
#print axioms Stoodfast.Fields.Superconductivity.CriticalState.beanM_partial
#print axioms Stoodfast.Fields.Superconductivity.CriticalState.hasDerivAt_andersonKim
#print axioms Stoodfast.Fields.Superconductivity.CriticalState.andersonKim_high_barrier
#print axioms Stoodfast.Fields.Superconductivity.CriticalState.norrisQ_full_penetration
#print axioms Stoodfast.Fields.Superconductivity.CriticalState.tinkham_equation
#print axioms Stoodfast.Fields.Superconductivity.CriticalState.tinkham_parallel
#print axioms Stoodfast.Fields.Superconductivity.CriticalState.tinkham_perpendicular
#print axioms Stoodfast.Fields.Superconductivity.CriticalState.kineticInductance_zero_temperature
#print axioms Stoodfast.Fields.Superconductivity.CriticalState.halperinNelson_high_temperature
#print axioms Stoodfast.Fields.Superconductivity.CriticalState.aslamazovLarkin_near_Tc
