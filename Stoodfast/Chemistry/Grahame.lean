/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Chemistry.Electrolyte
import Stoodfast.Physics.Kinetics.ForwardUniqueness

/-!
# Chemistry layer · the Grahame equation (surface charge of a flat double layer)

**Model (Gouy–Chapman).** A flat charged wall at `x = 0` in a symmetric `z:z` electrolyte of
bulk concentration `c` (mol m⁻³). The potential `ψ(x)` obeys the Poisson–Boltzmann equation

  `ε₀ ε_r ψ'' = −ρ(ψ)`,   `ρ(ψ) = z e N_A c (e^{−zeψ/(k_B T)} − e^{zeψ/(k_B T)})`

(the charge density of Boltzmann-distributed ions, `Electrolyte.chargeDensity` for the two
ions `±z`), with `ψ, ψ' → 0` far from the wall. Gauss's law gives the surface charge
`σ = −ε₀ ε_r ψ'(0)`.

**Grahame equation.** `σ = √(8 ε₀ ε_r c N_A k_B T) · sinh(z e ψ₀ / (2 k_B T))`, `ψ₀ = ψ(0)`.

Sources: D. C. Grahame, *Chem. Rev.* 41 (1947) 441–501; J. N. Israelachvili, *Intermolecular
and Surface Forces*, 3rd ed. (2011), section 14.6 (section to check); R. J. Hunter,
*Foundations of Colloid Science*, 2nd ed., ch. 7 (to check).

## Main results

* `chargeDensity_zz`: `ρ(ψ) = −2 z e N_A c sinh(zeψ/(k_B T))`.
* `pb_first_integral`: along any solution, the "energy"
  `(ε/2) ψ'² − 2 c N_A k_B T (cosh(zeψ/(k_B T)) − 1)` is zero for all `x ≥ 0` (it is constant
  by the equation and vanishes far away).
* `spec_grahame_derived`: the spec's Grahame equation, derived from the first integral, when
  the field at the wall points away from a like-signed wall (`ψ'(0) ψ(0) ≤ 0`).
* `spec_grahame_low_potential`, `spec_grahame_high_potential`: the two stated limits as
  ratios tending to 1 (`ψ₀ → 0⁺` and `ψ₀ → ∞`).

## Assumptions

Mean-field Poisson–Boltzmann electrostatics, point ions, uniform `ε_r`, a symmetric
electrolyte, and the sign condition above.

## Not proved

That the sign condition follows from decay (it does, by a monotonicity argument not
formalised here); Stern-layer corrections.
-/

noncomputable section

namespace Stoodfast.Chemistry.Grahame

open Real Filter Topology Stoodfast.Chemistry.Electrolyte Stoodfast.Physics.Kinetics

/-- Charge density of a symmetric `z:z` electrolyte. -/
theorem chargeDensity_zz (z c e N_A k_B T ψ : ℝ) :
    chargeDensity ![z, -z] ![c, c] e N_A k_B T ψ =
      -(2 * z * e * N_A * c * sinh (z * e * ψ / (k_B * T))) := by
  simp only [chargeDensity, ionConc, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, sinh_eq]
  rw [show -(-z * e * ψ) / (k_B * T) = z * e * ψ / (k_B * T) by ring,
    show -(z * e * ψ) / (k_B * T) = -(z * e * ψ / (k_B * T)) by ring]
  ring

/-- **Poisson–Boltzmann for a flat wall** in a `z:z` electrolyte, with decay at infinity. -/
def FlatDoubleLayer (eps0 eps_r c N_A z e k_B T : ℝ) (ψ ψ' : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ x → HasDerivAt ψ (ψ' x) x) ∧
  (∀ x, 0 ≤ x → HasDerivAt ψ'
      (-(chargeDensity ![z, -z] ![c, c] e N_A k_B T (ψ x)) / (eps0 * eps_r)) x) ∧
  Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ' atTop (𝓝 0)

/-- **First integral of Poisson–Boltzmann.** -/
theorem pb_first_integral {eps0 eps_r c N_A z e k_B T : ℝ} {ψ ψ' : ℝ → ℝ}
    (hε : 0 < eps0 * eps_r) (hkT : 0 < k_B * T)
    (h : FlatDoubleLayer eps0 eps_r c N_A z e k_B T ψ ψ') (x : ℝ) (hx : 0 ≤ x) :
    eps0 * eps_r / 2 * ψ' x ^ 2 - 2 * c * N_A * (k_B * T) * (cosh (z * e * ψ x / (k_B * T)) - 1)
      = 0 := by
  obtain ⟨h1, h2, hψ, hψ'⟩ := h
  set E : ℝ → ℝ := fun x => eps0 * eps_r / 2 * ψ' x ^ 2 -
    2 * c * N_A * (k_B * T) * (cosh (z * e * ψ x / (k_B * T)) - 1) with hE
  have hd : ∀ x, 0 ≤ x → HasDerivAt E 0 x := by
    intro x hx
    have ha := (((h1 x hx).const_mul (z * e)).div_const (k_B * T)).cosh
    have := (((h2 x hx).pow 2).const_mul (eps0 * eps_r / 2)).sub
      ((ha.sub_const 1).const_mul (2 * c * N_A * (k_B * T)))
    convert this using 1
    rw [chargeDensity_zz]
    have hk0 : k_B ≠ 0 := left_ne_zero_of_mul hkT.ne'
    have hT0 : T ≠ 0 := right_ne_zero_of_mul hkT.ne'
    have he0 : eps0 ≠ 0 := left_ne_zero_of_mul hε.ne'
    have hr0 : eps_r ≠ 0 := right_ne_zero_of_mul hε.ne'
    field_simp
    ring
  have hconst := eq_of_hasDerivAt_zero_Ici hd
  have hlim : Tendsto E atTop (𝓝 (eps0 * eps_r / 2 * 0 ^ 2 -
      2 * c * N_A * (k_B * T) * (cosh (z * e * 0 / (k_B * T)) - 1))) := by
    apply Tendsto.sub
    · exact (hψ'.pow 2).const_mul _
    · apply Tendsto.const_mul
      apply Tendsto.sub_const
      exact (continuous_cosh.tendsto _).comp ((hψ.const_mul (z * e)).div_const _)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    cosh_zero, sub_self] at hlim
  have hE0 : E 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact (hconst y hy).symm
  have := hconst x hx
  rw [hE0] at this
  exact this

/-- **Grahame equation, derived** from the first integral and Gauss's law
`σ = −ε₀ ε_r ψ'(0)`, for a field pointing away from a like-signed wall. -/
theorem spec_grahame_derived {eps0 eps_r c N_A z e k_B T : ℝ} {ψ ψ' : ℝ → ℝ}
    (h0 : 0 < eps0) (hr : 0 < eps_r) (hc : 0 < c) (hN : 0 < N_A) (hz : 0 < z) (he : 0 < e)
    (hk : 0 < k_B) (hT : 0 < T) (h : FlatDoubleLayer eps0 eps_r c N_A z e k_B T ψ ψ')
    (hsign : ψ' 0 * ψ 0 ≤ 0) :
    -(eps0 * eps_r * ψ' 0) =
      sqrt (8 * eps0 * eps_r * c * N_A * k_B * T) * sinh (z * e * ψ 0 / (2 * k_B * T)) := by
  have hε : 0 < eps0 * eps_r := mul_pos h0 hr
  have hkT : 0 < k_B * T := mul_pos hk hT
  have hfi := pb_first_integral hε hkT h 0 le_rfl
  set u := z * e * ψ 0 / (2 * k_B * T) with hu
  have hcosh : cosh (z * e * ψ 0 / (k_B * T)) - 1 = 2 * sinh u ^ 2 := by
    rw [show z * e * ψ 0 / (k_B * T) = 2 * u by rw [hu]; field_simp, cosh_two_mul, cosh_sq]
    ring
  rw [hcosh] at hfi
  set S := sqrt (8 * eps0 * eps_r * c * N_A * k_B * T)
  have hS2 : S ^ 2 = 8 * eps0 * eps_r * c * N_A * k_B * T := sq_sqrt (by positivity)
  have hSpos : 0 < S := sqrt_pos.mpr (by positivity)
  have hsq : (-(eps0 * eps_r * ψ' 0)) ^ 2 = (S * sinh u) ^ 2 := by
    rw [mul_pow, hS2]
    have : eps0 * eps_r / 2 * ψ' 0 ^ 2 = 2 * c * N_A * (k_B * T) * (2 * sinh u ^ 2) := by
      linarith
    have h2 : (eps0 * eps_r) ^ 2 * ψ' 0 ^ 2 =
        8 * eps0 * eps_r * c * N_A * k_B * T * sinh u ^ 2 := by
      linear_combination (2 * (eps0 * eps_r)) * this
    linear_combination h2
  have hσψ : 0 ≤ (-(eps0 * eps_r * ψ' 0)) * ψ 0 := by
    nlinarith [hsign, hε]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · exact h1
  · rcases lt_trichotomy (ψ 0) 0 with hn | hz0 | hp
    · have hs : sinh u < 0 := by
        rw [sinh_neg_iff, hu]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hz he) hn) (by positivity)
      have : (-(eps0 * eps_r * ψ' 0)) * ψ 0 < 0 := by
        rw [h1]; exact mul_neg_of_pos_of_neg (by nlinarith) hn
      linarith
    · have hs : sinh u = 0 := by rw [hu, hz0]; simp
      rw [h1, hs]; ring
    · have hs : 0 < sinh u := by
        rw [sinh_pos_iff, hu]; positivity
      have : (-(eps0 * eps_r * ψ' 0)) * ψ 0 < 0 := by
        rw [h1]; exact mul_neg_of_neg_of_pos (by nlinarith) hp
      linarith

/-- The Grahame surface charge as a function of `ψ₀` (the spec's exact expression). -/
def grahame (eps0 eps_r c N_A k_B T z e ψ0 : ℝ) : ℝ :=
  sqrt (8 * eps0 * eps_r * c * N_A * k_B * T) * sinh (z * e * ψ0 / (2 * k_B * T))

/-- `sinh u / u → 1` as `u → 0⁺`. -/
theorem tendsto_sinh_div_self : Tendsto (fun u => sinh u / u) (𝓝[>] 0) (𝓝 1) := by
  have h := (hasDerivAt_sinh 0).tendsto_slope_zero_right
  simp only [zero_add, sinh_zero, sub_zero, smul_eq_mul, cosh_zero] at h
  refine h.congr' ?_
  filter_upwards with u
  ring

/-- **Low-potential (linear Debye–Hückel) limit**: `σ / (ε₀ ε_r ψ₀ √(2 c N_A z² e²/(ε₀ ε_r k_B T)))
→ 1` as `ψ₀ → 0⁺`. -/
theorem spec_grahame_low_potential {eps0 eps_r c N_A z e k_B T : ℝ} (h0 : 0 < eps0)
    (hr : 0 < eps_r) (hc : 0 < c) (hN : 0 < N_A) (hz : 0 < z) (he : 0 < e) (hk : 0 < k_B)
    (hT : 0 < T) :
    Tendsto (fun psi0 => sqrt (8 * eps0 * eps_r * c * N_A * k_B * T) *
        sinh (z * e * psi0 / (2 * k_B * T)) /
        (eps0 * eps_r * psi0 * sqrt (2 * c * N_A * z ^ 2 * e ^ 2 / (eps0 * eps_r * k_B * T))))
      (𝓝[>] 0) (𝓝 1) := by
  set a := z * e / (2 * k_B * T) with ha
  have hapos : 0 < a := by positivity
  have hu : Tendsto (fun p : ℝ => a * p) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have := ((continuous_const_mul a).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact mul_pos hapos hp
  have hid : eps0 * eps_r * sqrt (2 * c * N_A * z ^ 2 * e ^ 2 / (eps0 * eps_r * k_B * T)) =
      sqrt (8 * eps0 * eps_r * c * N_A * k_B * T) * a := by
    have hL : 0 ≤ eps0 * eps_r * sqrt (2 * c * N_A * z ^ 2 * e ^ 2 / (eps0 * eps_r * k_B * T)) :=
      by positivity
    have hR : 0 ≤ sqrt (8 * eps0 * eps_r * c * N_A * k_B * T) * a := by positivity
    rw [← sqrt_sq hL, ← sqrt_sq hR]
    congr 1
    simp only [mul_pow]
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity), ha]
    field_simp
    ring
  have hS : 0 < sqrt (8 * eps0 * eps_r * c * N_A * k_B * T) := sqrt_pos.mpr (by positivity)
  refine (tendsto_sinh_div_self.comp hu).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : (p:ℝ) ≠ 0 := ne_of_gt hp
  simp only [Function.comp]
  rw [show eps0 * eps_r * p * sqrt (2 * c * N_A * z ^ 2 * e ^ 2 / (eps0 * eps_r * k_B * T)) =
      p * (eps0 * eps_r * sqrt (2 * c * N_A * z ^ 2 * e ^ 2 / (eps0 * eps_r * k_B * T))) by ring,
    hid, show z * e * p / (2 * k_B * T) = a * p by rw [ha]; ring]
  field_simp

/-- **High-potential (exponential) limit**:
`σ / (√(2 ε₀ ε_r c N_A k_B T) exp(z e ψ₀/(2 k_B T))) → 1` as `ψ₀ → ∞`. -/
theorem spec_grahame_high_potential {eps0 eps_r c N_A z e k_B T : ℝ} (h0 : 0 < eps0)
    (hr : 0 < eps_r) (hc : 0 < c) (hN : 0 < N_A) (hz : 0 < z) (he : 0 < e) (hk : 0 < k_B)
    (hT : 0 < T) :
    Tendsto (fun psi0 => sqrt (8 * eps0 * eps_r * c * N_A * k_B * T) *
        sinh (z * e * psi0 / (2 * k_B * T)) /
        (sqrt (2 * eps0 * eps_r * c * N_A * k_B * T) * exp (z * e * psi0 / (2 * k_B * T))))
      atTop (𝓝 1) := by
  set a := z * e / (2 * k_B * T) with ha
  have hapos : 0 < a := by positivity
  have hS : sqrt (8 * eps0 * eps_r * c * N_A * k_B * T) =
      2 * sqrt (2 * eps0 * eps_r * c * N_A * k_B * T) := by
    rw [show 8 * eps0 * eps_r * c * N_A * k_B * T = 2 ^ 2 * (2 * eps0 * eps_r * c * N_A * k_B * T)
      by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have hS2 : 0 < sqrt (2 * eps0 * eps_r * c * N_A * k_B * T) := sqrt_pos.mpr (by positivity)
  have hlim : Tendsto (fun p : ℝ => 1 - exp (-(2 * (a * p)))) atTop (𝓝 (1 - 0)) := by
    apply tendsto_const_nhds.sub
    apply tendsto_exp_atBot.comp
    apply tendsto_neg_atTop_atBot.comp
    exact (tendsto_id.const_mul_atTop hapos).const_mul_atTop two_pos
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards with p
  rw [hS, show z * e * p / (2 * k_B * T) = a * p by rw [ha]; ring, sinh_eq]
  have hE := exp_pos (a * p)
  rw [show -(2 * (a * p)) = -(a * p) + -(a * p) by ring, exp_add]
  field_simp
  rw [exp_neg]
  field_simp

end Stoodfast.Chemistry.Grahame

end

#print axioms Stoodfast.Chemistry.Grahame.chargeDensity_zz
#print axioms Stoodfast.Chemistry.Grahame.pb_first_integral
#print axioms Stoodfast.Chemistry.Grahame.spec_grahame_derived
#print axioms Stoodfast.Chemistry.Grahame.spec_grahame_low_potential
#print axioms Stoodfast.Chemistry.Grahame.spec_grahame_high_potential
