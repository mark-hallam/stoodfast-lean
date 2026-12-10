/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Mechanics specs about rockets and relativistic kinematics

## Main results

Spec `tsiolkovsky-gravity-loss` (derived):
* `tsiolkovsky_gravity_loss`: a rocket climbing vertically in uniform gravity `g`, whose mass
  `m(t) > 0` and speed `v(t)` obey the rocket equation `m v' = −v_e m' − g m` on
  `[0, t_burn]`, gains exactly `v_e*log(m0/mf) - g_n*t_burn`.
* `tsiolkovsky_short_burn`: as `t_burn → 0`, the impulsive value `v_e log(m0/mf)`.
* `tsiolkovsky_small_fraction`: as `m0 → mf` the error of `v_e (m0 − mf)/mf − g t` is small
  compared with `(m0 − mf)/mf`.

Spec `relativistic-velocity-addition` (derived):
* `boost_comp`: composing two Lorentz boosts of speeds `v` and `u` (`|u|, |v| < c`) gives the
  boost of speed `(u + v)/(1 + u*v/c^2)`.
* `velAdd_galilean`: `→ u + v` as `c → ∞`.
* `velAdd_first_order`: the derivative in `u` at `u = 0` is `1 − v²/c²` (first order in
  small `u`).

Spec `relativistic-rocket-equation` (identity + limits):
* `photon_rocket`: `c*tanh((u/c)*log(R))` equals `c*(R^2 - 1)/(R^2 + 1)` when `u = c`
  (photon rocket, exact).
* `relativistic_rocket_tsiolkovsky`: it tends to `u*log(R)` as `c → ∞` (Tsiolkovsky).

## Assumptions

The rocket equation `m v' = −v_e m' − g m` (Newton's second law for a body
ejecting mass at relative speed `v_e`, with constant `g`); the Lorentz boost
`(t, x) ↦ (γ(t − v x/c²), γ(x − v t))`.

## Not proved

The relativistic rocket formula itself (from momentum–energy conservation);
drag, varying gravity.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology

/-! ## `tsiolkovsky-gravity-loss` -/

/-- **Spec `tsiolkovsky-gravity-loss`, derived.** If on `[0, t_b]` the mass `m > 0` and speed
`v` are differentiable and obey the rocket equation `m v' = −v_e m' − g m`
(K. E. Tsiolkovsky (1903); G. P. Sutton and O. Biblarz, *Rocket Propulsion Elements*,
§4.1 on gravity loss, section number to check), then
`v(t_b) − v(0) = v_e*log(m0/mf) - g_n*t_burn` with `m0 = m(0)`, `mf = m(t_b)`. -/
theorem tsiolkovsky_gravity_loss {m v m' v' : ℝ → ℝ} {v_e g t_b : ℝ} (htb : 0 ≤ t_b)
    (hm : ∀ t ∈ Icc 0 t_b, HasDerivAt m (m' t) t) (hv : ∀ t ∈ Icc 0 t_b, HasDerivAt v (v' t) t)
    (hpos : ∀ t ∈ Icc 0 t_b, 0 < m t)
    (hlaw : ∀ t ∈ Icc 0 t_b, m t * v' t = -(v_e * m' t) - g * m t) :
    v t_b - v 0 = v_e * log (m 0 / m t_b) - g * t_b := by
  set q : ℝ → ℝ := fun t => v t + v_e * log (m t) + g * t with hq
  have hd : ∀ t ∈ Icc 0 t_b, HasDerivAt q 0 t := by
    intro t ht
    have h := ((hv t ht).add (((hm t ht).log (hpos t ht).ne').const_mul v_e)).add
      ((hasDerivAt_id t).const_mul g)
    have := hlaw t ht
    have hp := (hpos t ht).ne'
    refine h.congr_deriv ?_
    field_simp
    linear_combination this
  have hc := constant_of_has_deriv_right_zero (f := q) (a := 0) (b := t_b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) t_b ⟨htb, le_rfl⟩
  simp only [hq, mul_zero, add_zero] at hc
  rw [log_div (hpos 0 ⟨le_rfl, htb⟩).ne' (hpos t_b ⟨htb, le_rfl⟩).ne']
  linarith

/-- **Limit "very short burn".** As `t_burn → 0`, the gain tends to `v_e*log(m0/mf)`. -/
theorem tsiolkovsky_short_burn (v_e m0 mf g : ℝ) :
    Tendsto (fun t_b => v_e * log (m0 / mf) - g * t_b) (𝓝 0) (𝓝 (v_e * log (m0 / mf))) := by
  have : Tendsto (fun t_b => v_e * log (m0 / mf) - g * t_b) (𝓝 0)
      (𝓝 (v_e * log (m0 / mf) - g * 0)) := ((continuous_const.sub
        (continuous_const.mul continuous_id)).tendsto 0)
  simpa using this

/-- **Limit "small propellant fraction".** As `m0 → mf`, the gain minus
`v_e*(m0 - mf)/mf - g_n*t_burn` is small compared with `(m0 − mf)/mf`. -/
theorem tsiolkovsky_small_fraction (v_e mf g t_b : ℝ) (hmf : 0 < mf) :
    Tendsto (fun m0 => ((v_e * log (m0 / mf) - g * t_b) - (v_e * (m0 - mf) / mf - g * t_b)) /
      ((m0 - mf) / mf)) (𝓝[≠] mf) (𝓝 0) := by
  -- the slope of `log` at 1 is 1
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0))
  simp only [inv_one, log_one, sub_zero, smul_eq_mul] at hs
  have hx : Tendsto (fun m0 => (m0 - mf) / mf) (𝓝[≠] mf) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun m0 => (m0 - mf) / mf) (𝓝 mf) (𝓝 ((mf - mf) / mf)) :=
        ((continuous_id.sub continuous_const).div_const mf).tendsto mf
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m0 hm0
      have : m0 ≠ mf := hm0
      exact div_ne_zero (sub_ne_zero.2 this) hmf.ne'
  have := ((hs.comp hx).sub_const 1).const_mul v_e
  simp only [sub_self, mul_zero] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with m0 hm0
  have h1 : m0 - mf ≠ 0 := sub_ne_zero.2 hm0
  simp only [Function.comp]
  rw [show 1 + (m0 - mf) / mf = m0 / mf by field_simp; ring]
  field_simp
  ring

/-! ## `relativistic-velocity-addition` -/

/-- Lorentz factor `γ = 1/√(1 − v²/c²)`. -/
def lorentzGamma (c v : ℝ) : ℝ := 1 / √(1 - v ^ 2 / c ^ 2)

/-- The Lorentz boost of speed `v` along `x`: `(t, x) ↦ (γ (t − v x/c²), γ (x − v t))`
(A. Einstein, Ann. Phys. 17, 891 (1905), §3; L. D. Landau and E. M. Lifshitz,
*The Classical Theory of Fields*, §4, eq. (4.3), to check). -/
def boost (c v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lorentzGamma c v * (p.1 - v * p.2 / c ^ 2), lorentzGamma c v * (p.2 - v * p.1))

/-- The spec's composed speed `(u + v)/(1 + u*v/c^2)`. -/
def velAdd (c u v : ℝ) : ℝ := (u + v) / (1 + u * v / c ^ 2)

/-- For `c > 0` and `1 + u v/c² > 0`, the composed speed `w = velAdd c u v` satisfies
`1 − w²/c² = (1 − u²/c²)(1 − v²/c²)/(1 + u v/c²)²`. -/
theorem one_sub_velAdd_sq {c u v : ℝ} (hc : 0 < c) (hd : 0 < 1 + u * v / c ^ 2) :
    1 - velAdd c u v ^ 2 / c ^ 2 =
      (1 - u ^ 2 / c ^ 2) * (1 - v ^ 2 / c ^ 2) / (1 + u * v / c ^ 2) ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := by positivity
  have h' : c ^ 2 + u * v ≠ 0 := by
    have : 0 < c ^ 2 * (1 + u * v / c ^ 2) := by positivity
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc2] at this
    exact this.ne'
  have e : velAdd c u v = (u + v) * c ^ 2 / (c ^ 2 + u * v) := by
    unfold velAdd; field_simp
  have e2 : 1 + u * v / c ^ 2 = (c ^ 2 + u * v) / c ^ 2 := by field_simp
  rw [e, e2]
  field_simp
  ring

/-- **Spec `relativistic-velocity-addition`, derived.** For `c > 0` and `|u|, |v| < c`,
boosting by `v` then by `u` is the single boost by `(u + v)/(1 + u v/c²)`. -/
theorem boost_comp {c u v : ℝ} (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) (p : ℝ × ℝ) :
    boost c u (boost c v p) = boost c (velAdd c u v) p := by
  have hu2 : u ^ 2 < c ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hu (abs_nonneg _) two_ne_zero
  have hv2 : v ^ 2 < c ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hv (abs_nonneg _) two_ne_zero
  have hc2 : 0 < c ^ 2 := by positivity
  have hau : 0 < 1 - u ^ 2 / c ^ 2 := by rw [sub_pos, div_lt_one hc2]; exact hu2
  have hav : 0 < 1 - v ^ 2 / c ^ 2 := by rw [sub_pos, div_lt_one hc2]; exact hv2
  have huv : |u * v| < c ^ 2 := by
    rw [abs_mul, sq]; exact mul_lt_mul'' hu hv (abs_nonneg _) (abs_nonneg _)
  have hd : 0 < 1 + u * v / c ^ 2 := by
    have := neg_abs_le (u * v)
    have : -(c ^ 2) < u * v := by linarith
    have : -1 < u * v / c ^ 2 := by rw [lt_div_iff₀ hc2]; linarith
    linarith
  -- the key identity γ_u γ_v (1 + uv/c²) = γ_w
  have hγ : lorentzGamma c u * lorentzGamma c v * (1 + u * v / c ^ 2) =
      lorentzGamma c (velAdd c u v) := by
    unfold lorentzGamma
    rw [one_sub_velAdd_sq hc hd, sqrt_div (mul_pos hau hav).le, sqrt_sq hd.le,
      sqrt_mul hau.le]
    have := sqrt_pos.2 hau
    have := sqrt_pos.2 hav
    field_simp
  have hd' : c ^ 2 + u * v ≠ 0 := by
    have : -(c ^ 2) < u * v := by linarith [neg_abs_le (u * v)]
    linarith
  have hd'' : c ^ 2 + v * u ≠ 0 := by rw [mul_comm]; exact hd'
  have hd''' : v * u + c ^ 2 ≠ 0 := by rw [add_comm]; exact hd''
  obtain ⟨t, x⟩ := p
  simp only [boost, Prod.mk.injEq]
  rw [← hγ]
  unfold velAdd
  constructor
  · field_simp; ring
  · field_simp; ring

/-- **Limit "low speeds (Galilean addition)".** As `c → ∞`, `(u + v)/(1 + uv/c²) → u + v`. -/
theorem velAdd_galilean (u v : ℝ) : Tendsto (fun c => velAdd c u v) atTop (𝓝 (u + v)) := by
  have h : Tendsto (fun c : ℝ => u * v / c ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have := (tendsto_const_nhds (x := u + v)).div (h.const_add 1) (by norm_num)
  simp only [add_zero, div_one] at this
  exact this

/-- **Limit "first order in small u".** `d/du [(u + v)/(1 + uv/c²)]` at `u = 0` is
`1 − v²/c²`, i.e. `w = v + u (1 − v²/c²) + O(u²)`. -/
theorem velAdd_first_order {c v : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun u => velAdd c u v) (1 - v ^ 2 / c ^ 2) 0 := by
  have h1 : HasDerivAt (fun u : ℝ => u + v) 1 0 := (hasDerivAt_id 0).add_const v
  have h2 : HasDerivAt (fun u : ℝ => 1 + u * v / c ^ 2) (v / c ^ 2) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const v).div_const (c ^ 2) |>.const_add 1
    simpa using this
  have := h1.div h2 (by simp)
  unfold velAdd
  convert this using 1
  simp only [zero_mul, zero_div, add_zero, zero_add, one_pow, div_one, one_mul]
  field_simp

/-! ## `relativistic-rocket-equation` -/

/-- **Spec `relativistic-rocket-equation`, limit "photon rocket" (exact identity).** With
`u = c`, `c*tanh((u/c)*log(R)) = c*(R^2 - 1)/(R^2 + 1)` for every mass ratio `R > 0`. -/
theorem photon_rocket {c R : ℝ} (hc : c ≠ 0) (hR : 0 < R) :
    c * tanh ((c / c) * log R) = c * (R ^ 2 - 1) / (R ^ 2 + 1) := by
  rw [div_self hc, one_mul, tanh_eq_sinh_div_cosh, sinh_log hR, cosh_log hR]
  have : R ^ 2 + 1 ≠ 0 := by positivity
  field_simp

/-- `c · tanh(a/c) → a` as `c → ∞`. -/
theorem tendsto_mul_tanh_div (a : ℝ) : Tendsto (fun c => c * tanh (a / c)) atTop (𝓝 a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  -- slope of sinh at 0 is cosh 0 = 1
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_sinh 0)
  simp only [zero_add, sinh_zero, sub_zero, smul_eq_mul, cosh_zero] at hs
  have hx : Tendsto (fun c : ℝ => a / c) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using tendsto_const_nhds.div_atTop tendsto_id
    · filter_upwards [eventually_gt_atTop 0] with c hc
      exact div_ne_zero ha hc.ne'
  have hcosh : Tendsto (fun c : ℝ => cosh (a / c)) atTop (𝓝 1) := by
    have := (continuous_cosh.tendsto 0).comp (hx.mono_right nhdsWithin_le_nhds)
    simp only [cosh_zero] at this
    exact this
  have := ((hs.comp hx).div hcosh (by norm_num)).const_mul a
  simp only [mul_one, div_one] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with c hc
  simp only [Function.comp, Pi.div_apply, tanh_eq_sinh_div_cosh]
  have := (cosh_pos (a / c)).ne'
  have hc' := hc.ne'
  field_simp

/-- **Spec `relativistic-rocket-equation`, limit "low exhaust speed (Tsiolkovsky)".**
As `c → ∞` at fixed exhaust speed `u`, `c*tanh((u/c)*log(R)) → u*log(R)`. -/
theorem relativistic_rocket_tsiolkovsky (u R : ℝ) :
    Tendsto (fun c => c * tanh ((u / c) * log R)) atTop (𝓝 (u * log R)) := by
  apply (tendsto_mul_tanh_div (u * log R)).congr
  intro c; congr 2; ring

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.tsiolkovsky_gravity_loss
#print axioms Stoodfast.Fields.Mechanics.tsiolkovsky_short_burn
#print axioms Stoodfast.Fields.Mechanics.tsiolkovsky_small_fraction
#print axioms Stoodfast.Fields.Mechanics.boost_comp
#print axioms Stoodfast.Fields.Mechanics.velAdd_galilean
#print axioms Stoodfast.Fields.Mechanics.velAdd_first_order
#print axioms Stoodfast.Fields.Mechanics.photon_rocket
#print axioms Stoodfast.Fields.Mechanics.relativistic_rocket_tsiolkovsky
