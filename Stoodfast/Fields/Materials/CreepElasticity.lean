/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · materials · creep laws, rubber elasticity, composite bounds, time–temperature shift

Stated limits of five closed forms, each proved from the exact expression.

* Nabarro–Herring creep rate `B D_v sinh(σΩ/(k_B T))/d²` (spec `nabarro-herring-creep-rate`).
* Garofalo creep rate `A sinh(ασ)^n exp(−Q/(RT))` (spec `garofalo-sinh-creep-rate`).
* Neo-Hookean uniaxial true stress `μ(λ² − 1/λ)` (spec `neo-hookean-uniaxial-stress`).
* Hashin–Shtrikman bulk-modulus expression
  `1/((1−f)/(K₁ + 4G/3) + f/(K₂ + 4G/3)) − 4G/3` (spec
  `hashin-shtrikman-bulk-modulus-bounds`).
* Williams–Landel–Ferry shift factor `10^(−C₁(T − T_r)/(C₂ + T − T_r))` (spec
  `williams-landel-ferry-shift-factor`).

## Main results

No `sorry`, no new axioms.
* `nabarroHerring_low_stress`: rate/σ → `B D_v Ω/(d² k_B T)` as `σ → 0` (Newtonian regime);
  `nabarroHerring_high_stress`: rate divided by `B D_v exp(σΩ/(k_B T))/(2d²)` tends to 1 as
  `σ → ∞`.
* `garofalo_low_stress`: rate divided by the Norton form `A (ασ)^n exp(−Q/(RT))` tends to 1 as
  `σ → 0⁺`; `garofalo_high_stress`: rate divided by `A 2^(−n) exp(nασ − Q/(RT))` tends to 1
  as `σ → ∞`.
* `neoHookean_one`, `neoHookean_hasDerivAt_one`: zero stress at `λ = 1` with slope `3μ`
  (Hooke's law with `E = 3μ`); `neoHookean_large_stretch`: stress/(μλ²) → 1 as `λ → ∞`.
* `hsBulk_zero_shear`: at `G = 0` the expression is the Reuss bound; `hsBulk_eq`: a single
  rational form; `hsBulk_tendsto_voigt`: as `G → ∞` it tends to the Voigt bound
  `(1 − f) K₁ + f K₂`; `hsBulk_f_zero`: at `f = 0` it is `K₁`.
* `wlf_reference`: the shift factor is 1 at `T = T_r`; `wlf_tendsto_atTop`: it tends to
  `10^(−C₁)` as `T → ∞`.

## Assumptions

Each formula is taken as a definition (empirical or model law); positivity hypotheses are
stated on each theorem.

## Not proved

The diffusional-creep derivation of the Nabarro–Herring rate; the Hashin–Shtrikman variational
principle (that the expression bounds the modulus) and its dilute limit; the neo-Hookean
strain-energy derivation; the WLF near-reference linearisation; that any material obeys
these laws.
-/

noncomputable section

namespace Stoodfast.Fields.Materials.CreepElasticity

open Real Filter Topology Set

/-! ## Two facts about `sinh` -/

/-- `sinh(cσ)/σ → c` as `σ → 0`, `σ ≠ 0`. -/
lemma sinh_mul_div_tendsto (c : ℝ) :
    Tendsto (fun σ : ℝ => sinh (c * σ) / σ) (𝓝[≠] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun σ : ℝ => sinh (c * σ)) c 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul c).sinh
  have h := hd.tendsto_slope_zero
  simp only [zero_add, mul_zero, sinh_zero, sub_zero, smul_eq_mul] at h
  refine h.congr (fun u => ?_)
  rw [div_eq_inv_mul]

/-- `2 sinh u / e^u → 1` as `u → ∞`. -/
lemma two_sinh_div_exp_tendsto : Tendsto (fun u : ℝ => 2 * sinh u / exp u) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_exp_neg_atTop_nhds_zero.mul tendsto_exp_neg_atTop_nhds_zero)
  simp only [mul_zero, sub_zero] at h
  refine h.congr (fun u => ?_)
  rw [sinh_eq, exp_neg]
  field_simp

/-! ## Nabarro–Herring -/

/-- Nabarro–Herring creep rate `B D_v sinh(σΩ/(k_B T))/d²`. -/
def nabarroHerring (B Dv Ω kB T d σ : ℝ) : ℝ := B * Dv * sinh (σ * Ω / (kB * T)) / d ^ 2

/-- Low stress (spec `limits[0]`): rate/σ → `B D_v Ω/(d² k_B T)` as `σ → 0`. -/
theorem nabarroHerring_low_stress (B Dv Ω kB T d : ℝ) :
    Tendsto (fun σ => nabarroHerring B Dv Ω kB T d σ / σ) (𝓝[≠] 0)
      (𝓝 (B * Dv * Ω / (d ^ 2 * kB * T))) := by
  have h := (sinh_mul_div_tendsto (Ω / (kB * T))).const_mul (B * Dv / d ^ 2)
  have e : B * Dv / d ^ 2 * (Ω / (kB * T)) = B * Dv * Ω / (d ^ 2 * kB * T) := by ring
  rw [← e]
  refine h.congr (fun σ => ?_)
  simp only [nabarroHerring]
  rw [show σ * Ω / (kB * T) = Ω / (kB * T) * σ by ring]
  ring

/-- High stress (spec `limits[1]`): the rate divided by `B D_v exp(σΩ/(k_B T))/(2d²)` tends
to 1 as `σ → ∞`. -/
theorem nabarroHerring_high_stress {B Dv Ω kB T d : ℝ} (hB : B ≠ 0) (hDv : Dv ≠ 0)
    (hd : d ≠ 0) (hc : 0 < Ω / (kB * T)) :
    Tendsto (fun σ => nabarroHerring B Dv Ω kB T d σ /
      (B * Dv * exp (σ * Ω / (kB * T)) / (2 * d ^ 2))) atTop (𝓝 1) := by
  have hu : Tendsto (fun σ : ℝ => σ * Ω / (kB * T)) atTop atTop := by
    refine (tendsto_id.const_mul_atTop hc).congr (fun σ => ?_)
    simp only [id]
    ring
  refine (two_sinh_div_exp_tendsto.comp hu).congr (fun σ => ?_)
  simp only [Function.comp_apply, nabarroHerring]
  field_simp

/-! ## Garofalo -/

/-- Garofalo creep rate `A sinh(ασ)^n exp(−Q/(RT))`. -/
def garofalo (A α n Q R T σ : ℝ) : ℝ := A * sinh (α * σ) ^ n * exp (-Q / (R * T))

/-- Low stress (spec `limits[0]`): the rate divided by Norton's power law
`A (ασ)^n exp(−Q/(RT))` tends to 1 as `σ → 0⁺`. -/
theorem garofalo_low_stress {A α : ℝ} (hA : A ≠ 0) (hα : 0 < α) (n Q R T : ℝ) :
    Tendsto (fun σ => garofalo A α n Q R T σ / (A * (α * σ) ^ n * exp (-Q / (R * T))))
      (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun σ : ℝ => sinh (α * σ) / σ / α) (𝓝[>] 0) (𝓝 (α / α)) :=
    ((sinh_mul_div_tendsto α).div_const α).mono_left
      (nhdsWithin_mono 0 (fun x (hx : 0 < x) => hx.ne'))
  rw [div_self hα.ne'] at h1
  have h2 := h1.rpow_const (p := n) (Or.inl one_ne_zero)
  rw [one_rpow] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hp : 0 < α * σ := mul_pos hα hσ
  have hs : 0 ≤ sinh (α * σ) := sinh_nonneg_iff.mpr hp.le
  have hpn : (α * σ) ^ n ≠ 0 := (rpow_pos_of_pos hp n).ne'
  rw [show sinh (α * σ) / σ / α = sinh (α * σ) / (α * σ) by field_simp,
    div_rpow hs hp.le]
  simp only [garofalo]
  field_simp

/-- High stress (spec `limits[1]`): the rate divided by `A 2^(−n) exp(nασ − Q/(RT))` tends
to 1 as `σ → ∞`. -/
theorem garofalo_high_stress {A α : ℝ} (hA : A ≠ 0) (hα : 0 < α) (n Q R T : ℝ) :
    Tendsto (fun σ => garofalo A α n Q R T σ /
      (A * (2 : ℝ) ^ (-n) * exp (n * α * σ - Q / (R * T)))) atTop (𝓝 1) := by
  have hu : Tendsto (fun σ : ℝ => α * σ) atTop atTop := tendsto_id.const_mul_atTop hα
  have h2 := (two_sinh_div_exp_tendsto.comp hu).rpow_const (p := n) (Or.inl one_ne_zero)
  rw [one_rpow] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  have hp : 0 < α * σ := mul_pos hα hσ
  have hs : 0 ≤ sinh (α * σ) := sinh_nonneg_iff.mpr hp.le
  have h2n : ((2 : ℝ) ^ (-n)) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have e1 : (exp (α * σ) / 2) ^ n = (2 : ℝ) ^ (-n) * exp (n * α * σ) := by
    rw [div_rpow (exp_pos _).le (by norm_num), ← exp_mul, rpow_neg (by norm_num),
      show α * σ * n = n * α * σ by ring]
    ring
  simp only [Function.comp_apply, garofalo]
  rw [show 2 * sinh (α * σ) / exp (α * σ) = sinh (α * σ) / (exp (α * σ) / 2) by field_simp,
    div_rpow hs (by positivity), e1, show -Q / (R * T) = -(Q / (R * T)) by ring,
    sub_eq_add_neg, exp_add]
  field_simp

/-! ## Neo-Hookean rubber -/

/-- Neo-Hookean uniaxial true stress `μ(λ² − 1/λ)`. -/
def neoHookean (μ lam : ℝ) : ℝ := μ * (lam ^ 2 - 1 / lam)

/-- No stress in the unstretched state `λ = 1`. -/
theorem neoHookean_one (μ : ℝ) : neoHookean μ 1 = 0 := by
  simp [neoHookean]

/-- Small strain (spec `limits[0]`): the slope at `λ = 1` is `3μ`, so to first order the
stress is `3μ(λ − 1)` (Hooke's law with Young's modulus `E = 3μ`). -/
theorem neoHookean_hasDerivAt_one (μ : ℝ) :
    HasDerivAt (fun lam => neoHookean μ lam) (3 * μ) 1 := by
  have h := ((hasDerivAt_pow 2 (1 : ℝ)).sub (hasDerivAt_inv (one_ne_zero (α := ℝ)))).const_mul μ
  simp only [neoHookean, one_div]
  convert h using 1
  norm_num
  ring

/-- Large stretch (spec `limits[1]`): stress/(μλ²) → 1 as `λ → ∞`. -/
theorem neoHookean_large_stretch {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (fun lam => neoHookean μ lam / (μ * lam ^ 2)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun lam : ℝ => (lam ^ 3)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).inv_tendsto_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  simp only [neoHookean]
  field_simp

/-! ## Hashin–Shtrikman bulk modulus -/

/-- The Hashin–Shtrikman bulk-modulus expression with reference shear modulus `G`:
`1/((1−f)/(K₁ + 4G/3) + f/(K₂ + 4G/3)) − 4G/3`. -/
def hsBulk (K1 K2 f G : ℝ) : ℝ :=
  1 / ((1 - f) / (K1 + 4 * G / 3) + f / (K2 + 4 * G / 3)) - 4 * G / 3

/-- Vanishing reference shear modulus (spec `limits[0]`): at `G = 0` the expression is the
Reuss (harmonic-mean) bound. -/
theorem hsBulk_zero_shear (K1 K2 f : ℝ) : hsBulk K1 K2 f 0 = 1 / ((1 - f) / K1 + f / K2) := by
  simp [hsBulk]

/-- At `f = 0` the expression is the modulus of phase 1. -/
theorem hsBulk_f_zero (K1 K2 G : ℝ) : hsBulk K1 K2 0 G = K1 := by
  simp [hsBulk]

/-- **A single rational form.** For positive moduli, `0 ≤ f ≤ 1` and `G ≥ 0`,
`K_HS = (K₁K₂ + (4G/3)((1−f)K₁ + fK₂))/((1−f)K₂ + fK₁ + 4G/3)`. -/
theorem hsBulk_eq {K1 K2 f G : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hG : 0 ≤ G) :
    hsBulk K1 K2 f G = (K1 * K2 + 4 * G / 3 * ((1 - f) * K1 + f * K2)) /
      ((1 - f) * K2 + f * K1 + 4 * G / 3) := by
  have ha : 0 < K1 + 4 * G / 3 := by positivity
  have hb : 0 < K2 + 4 * G / 3 := by positivity
  have hmix : 0 < (1 - f) * K2 + f * K1 := by
    rcases le_total K1 K2 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 hf1) (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg hf0 (sub_nonneg.2 h)]
  have hD : 0 < (1 - f) * K2 + f * K1 + 4 * G / 3 := by positivity
  have key : (1 - f) / (K1 + 4 * G / 3) + f / (K2 + 4 * G / 3) =
      ((1 - f) * K2 + f * K1 + 4 * G / 3) / ((K1 + 4 * G / 3) * (K2 + 4 * G / 3)) := by
    field_simp
    ring
  rw [hsBulk, key, one_div_div, eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne']
  ring

/-- Infinite reference shear modulus (spec `limits[1]`): as `G → ∞` the expression tends to
the Voigt (arithmetic-mean) bound `(1 − f) K₁ + f K₂`. -/
theorem hsBulk_tendsto_voigt {K1 K2 f : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) :
    Tendsto (hsBulk K1 K2 f) atTop (𝓝 ((1 - f) * K1 + f * K2)) := by
  have hg : Tendsto (fun G : ℝ => 4 * G / 3) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_div_const (by norm_num)
  have h1 : ∀ c : ℝ, Tendsto (fun G : ℝ => c / (4 * G / 3)) atTop (𝓝 0) :=
    fun c => tendsto_const_nhds.div_atTop hg
  have h := ((h1 (K1 * K2)).add_const ((1 - f) * K1 + f * K2)).div
    ((h1 ((1 - f) * K2 + f * K1)).add_const 1) (by norm_num)
  simp only [zero_add, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with G hG
  have hD : (1 - f) * K2 + f * K1 + 4 * G / 3 ≠ 0 := by
    have hmix : 0 ≤ (1 - f) * K2 + f * K1 :=
      add_nonneg (mul_nonneg (sub_nonneg.2 hf1) hK2.le) (mul_nonneg hf0 hK1.le)
    positivity
  rw [hsBulk_eq hK1 hK2 hf0 hf1 hG.le, Pi.div_apply]
  field_simp

/-! ## Williams–Landel–Ferry -/

/-- WLF shift factor `10^(−C₁(T − T_r)/(C₂ + T − T_r))`. -/
def wlf (C1 C2 Tr T : ℝ) : ℝ := (10 : ℝ) ^ (-C1 * (T - Tr) / (C2 + T - Tr))

/-- The shift factor is 1 at the reference temperature. -/
theorem wlf_reference (C1 C2 Tr : ℝ) : wlf C1 C2 Tr Tr = 1 := by
  simp [wlf]

/-- High temperature (spec `limits[1]`): the shift factor tends to `10^(−C₁)` as `T → ∞`. -/
theorem wlf_tendsto_atTop (C1 C2 Tr : ℝ) :
    Tendsto (wlf C1 C2 Tr) atTop (𝓝 ((10 : ℝ) ^ (-C1))) := by
  have hx : Tendsto (fun T : ℝ => T - Tr) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-Tr) tendsto_id
  have h1 : Tendsto (fun T : ℝ => C2 / (T - Tr)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx
  have h2 := (tendsto_const_nhds (x := -C1)).div (h1.add_const 1) (by norm_num)
  simp only [zero_add, div_one] at h2
  have h3 : Tendsto (fun T : ℝ => -C1 * (T - Tr) / (C2 + T - Tr)) atTop (𝓝 (-C1)) := by
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (Tr + |C2|)] with T hT
    have hx0 : 0 < T - Tr := by linarith [abs_nonneg C2]
    have hx1 : 0 < C2 + T - Tr := by linarith [neg_abs_le C2]
    have e : C2 / (T - Tr) + 1 = (C2 + T - Tr) / (T - Tr) := by
      rw [eq_div_iff hx0.ne', add_mul, div_mul_cancel₀ _ hx0.ne']
      ring
    rw [Pi.div_apply, e, div_div_eq_mul_div]
  exact (tendsto_const_nhds (x := (10 : ℝ))).rpow h3 (Or.inl (by norm_num))

end Stoodfast.Fields.Materials.CreepElasticity

#print axioms Stoodfast.Fields.Materials.CreepElasticity.nabarroHerring_low_stress
#print axioms Stoodfast.Fields.Materials.CreepElasticity.nabarroHerring_high_stress
#print axioms Stoodfast.Fields.Materials.CreepElasticity.garofalo_low_stress
#print axioms Stoodfast.Fields.Materials.CreepElasticity.garofalo_high_stress
#print axioms Stoodfast.Fields.Materials.CreepElasticity.neoHookean_hasDerivAt_one
#print axioms Stoodfast.Fields.Materials.CreepElasticity.neoHookean_large_stretch
#print axioms Stoodfast.Fields.Materials.CreepElasticity.hsBulk_eq
#print axioms Stoodfast.Fields.Materials.CreepElasticity.hsBulk_tendsto_voigt
#print axioms Stoodfast.Fields.Materials.CreepElasticity.wlf_tendsto_atTop
