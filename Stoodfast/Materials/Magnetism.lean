/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib
import Stoodfast.Units.Constants

/-!
# Materials · magnetism · the Stoner–Wohlfarth switching field

**The model.** A single-domain particle with uniaxial anisotropy `K` and saturation
magnetisation `M_s`, in a field `H` at angle `ψ` to the easy axis, has energy density
(E. C. Stoner and E. P. Wohlfarth, *Phil. Trans. R. Soc. A* 240, 599 (1948); B. D. Cullity
and C. D. Graham, *Introduction to Magnetic Materials*, 2nd ed. (2009), §9.6, to check)

  `E(θ) = K sin²θ − μ₀ M_s H cos(θ − ψ)`,

where `θ` is the angle of the magnetisation from the easy axis. The magnetisation switches
when the metastable minimum disappears, i.e. where `E'(θ) = E''(θ) = 0` (the astroid).
The spec's switching field is

  `H_sw = (2K/(μ₀ M_s)) / (cos^{2/3} ψ + sin^{2/3} ψ)^{3/2}`.

## Main definitions

* `energy`, `dEnergy`, `d2Energy`: the Stoner–Wohlfarth energy and its first two
  derivatives in `θ`.
* `switchingField`: the spec's switching field `H_sw`.
* `anisotropyField`: the anisotropy field `H_K = 2K/(μ₀ M_s)`.

## Main results

No `sorry`, no new axioms.

* `hasDerivAt_energy`, `hasDerivAt_dEnergy`: `E'` and `E''` as written are the derivatives.
* `astroid`: for `0 < ψ < π/2`, at `H = H_sw` there is an angle `θ` (explicitly
  `cos θ = −cos^{1/3}ψ / r`, `sin θ = sin^{1/3}ψ / r`, `r = √(cos^{2/3}ψ + sin^{2/3}ψ)`) at
  which `E'(θ) = 0` and `E''(θ) = 0`: the switching condition holds exactly at the spec's field.
* `switchingField_tendsto_easy`, `switchingField_tendsto_hard`: `H_sw → 2K/(μ₀ M_s)` as
  `ψ → 0⁺` (easy axis) and as `ψ → π/2⁻` (hard axis), the spec's first and third limits.
* `switchingField_correction`: `(H_sw − H_K)/(H_K ψ^{2/3}) → −3/2` as `ψ → 0⁺`
  (`H_K = 2K/(μ₀ M_s)`), the spec's leading correction `H_K (1 − 3ψ^{2/3}/2)`.
* `dim_switchingField`: `K/(μ₀ M_s)` has the dimension of a magnetic field (A m⁻¹).

## Assumptions

The Stoner–Wohlfarth energy (coherent rotation, uniaxial anisotropy,
no demagnetising or thermal effects), as a definition.

## Not proved

That `H_sw` is the *smallest* field at which the metastable minimum
disappears (only that the degenerate critical point exists at `H_sw`); any statement for
`ψ` outside `(0, π/2)`; thermal activation; real particles.
-/

noncomputable section

namespace Stoodfast.Materials.Magnetism

open Real Filter Topology Set

/-- Stoner–Wohlfarth energy density `E(θ) = K sin²θ − μ₀ M_s H cos(θ − ψ)`. -/
def energy (K μ0 Ms H ψ θ : ℝ) : ℝ := K * sin θ ^ 2 - μ0 * Ms * H * cos (θ - ψ)

/-- `E'(θ) = 2K sin θ cos θ + μ₀ M_s H sin(θ − ψ)`. -/
def dEnergy (K μ0 Ms H ψ θ : ℝ) : ℝ := 2 * K * sin θ * cos θ + μ0 * Ms * H * sin (θ - ψ)

/-- `E''(θ) = 2K (cos²θ − sin²θ) + μ₀ M_s H cos(θ − ψ)`. -/
def d2Energy (K μ0 Ms H ψ θ : ℝ) : ℝ :=
  2 * K * (cos θ ^ 2 - sin θ ^ 2) + μ0 * Ms * H * cos (θ - ψ)

/-- `E'(θ)` as written (`dEnergy`) is the derivative of the energy in `θ`. -/
theorem hasDerivAt_energy (K μ0 Ms H ψ θ : ℝ) :
    HasDerivAt (energy K μ0 Ms H ψ) (dEnergy K μ0 Ms H ψ θ) θ := by
  have h1 := ((hasDerivAt_sin θ).pow 2).const_mul K
  have h2 := (((hasDerivAt_id θ).sub_const ψ).cos).const_mul (μ0 * Ms * H)
  convert h1.sub h2 using 1
  · ext x; simp [energy]
  · simp [dEnergy]; ring

/-- `E''(θ)` as written (`d2Energy`) is the derivative of `dEnergy` in `θ`. -/
theorem hasDerivAt_dEnergy (K μ0 Ms H ψ θ : ℝ) :
    HasDerivAt (dEnergy K μ0 Ms H ψ) (d2Energy K μ0 Ms H ψ θ) θ := by
  have h1 := (((hasDerivAt_sin θ).const_mul (2 * K)).mul (hasDerivAt_cos θ))
  have h2 := (((hasDerivAt_id θ).sub_const ψ).sin).const_mul (μ0 * Ms * H)
  convert h1.add h2 using 1
  · ext x; simp [dEnergy]
  · simp [d2Energy]; ring

/-- The spec's switching field `H_sw = 2K/(μ₀ M_s)/(cos^{2/3}ψ + sin^{2/3}ψ)^{3/2}`. -/
def switchingField (K μ0 Ms ψ : ℝ) : ℝ :=
  2 * K / (μ0 * Ms) / (cos ψ ^ (2 / 3 : ℝ) + sin ψ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)

/-- `(c^{1/3})³ = c` for `c ≥ 0`. -/
lemma cube_rpow_third {c : ℝ} (hc : 0 ≤ c) : (c ^ (1 / 3 : ℝ)) ^ 3 = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

/-- `c^{2/3} = (c^{1/3})²` for `c ≥ 0`. -/
lemma rpow_two_thirds {c : ℝ} (hc : 0 ≤ c) : c ^ (2 / 3 : ℝ) = (c ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

/-- `D^{3/2} = (√D)³` for `D ≥ 0`. -/
lemma rpow_three_halves {D : ℝ} (hD : 0 ≤ D) : D ^ (3 / 2 : ℝ) = √D ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD]; norm_num

/-- **The astroid.** For `0 < ψ < π/2`, at the spec's field `H_sw` there is an angle where
`E'(θ) = E''(θ) = 0`: the metastable state loses stability exactly at `H_sw`. -/
theorem astroid {K μ0 Ms ψ : ℝ} (hK : 0 < K) (hμ : 0 < μ0) (hM : 0 < Ms)
    (hψ : ψ ∈ Ioo 0 (π / 2)) :
    ∃ θ, dEnergy K μ0 Ms (switchingField K μ0 Ms ψ) ψ θ = 0 ∧
      d2Energy K μ0 Ms (switchingField K μ0 Ms ψ) ψ θ = 0 := by
  obtain ⟨h0, h1⟩ := hψ
  have hc : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < sin ψ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  set a := cos ψ ^ (1 / 3 : ℝ) with ha
  set b := sin ψ ^ (1 / 3 : ℝ) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hs _
  have ha3 : a ^ 3 = cos ψ := cube_rpow_third hc.le
  have hb3 : b ^ 3 = sin ψ := cube_rpow_third hs.le
  set r := √(a ^ 2 + b ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hH : switchingField K μ0 Ms ψ = 2 * K / (μ0 * Ms) / r ^ 3 := by
    unfold switchingField
    rw [rpow_two_thirds hc.le, rpow_two_thirds hs.le, rpow_three_halves (by positivity)]
  have hμH : μ0 * Ms * switchingField K μ0 Ms ψ = 2 * K / r ^ 3 := by
    rw [hH]; field_simp
  have har : a / r ≤ 1 := by
    rw [div_le_one hr0]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  set θ := arccos (-(a / r)) with hθ
  have hcos : cos θ = -(a / r) := Real.cos_arccos (by linarith) (by
    have : 0 ≤ a / r := by positivity
    linarith)
  have hsin : sin θ = b / r := by
    rw [hθ, Real.sin_arccos, neg_sq,
      show 1 - (a / r) ^ 2 = (b / r) ^ 2 by field_simp; linarith,
      Real.sqrt_sq (by positivity)]
  refine ⟨θ, ?_, ?_⟩
  · unfold dEnergy
    rw [mul_assoc μ0, ← mul_assoc μ0 Ms, hμH, sin_sub, hcos, hsin, ← ha3, ← hb3]
    field_simp
    linear_combination (-(2 * K * a * b)) * hr2
  · unfold d2Energy
    rw [hμH, cos_sub, hcos, hsin, ← ha3, ← hb3]
    field_simp
    linear_combination (2 * K * (a ^ 2 - b ^ 2)) * hr2

/-- The anisotropy field `H_K = 2K/(μ₀ M_s)`. -/
def anisotropyField (K μ0 Ms : ℝ) : ℝ := 2 * K / (μ0 * Ms)

/-- `H_sw` is continuous in `ψ` at any `ψ₀` where `cos^{2/3}ψ₀ + sin^{2/3}ψ₀ > 0`. -/
lemma continuousAt_switching (K μ0 Ms ψ₀ : ℝ)
    (hD : 0 < cos ψ₀ ^ (2 / 3 : ℝ) + sin ψ₀ ^ (2 / 3 : ℝ)) :
    ContinuousAt (switchingField K μ0 Ms) ψ₀ := by
  unfold switchingField
  have hc : ContinuousAt (fun ψ => cos ψ ^ (2 / 3 : ℝ)) ψ₀ :=
    (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp continuous_cos.continuousAt
  have hs : ContinuousAt (fun ψ => sin ψ ^ (2 / 3 : ℝ)) ψ₀ :=
    (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp continuous_sin.continuousAt
  have hp : ContinuousAt (fun ψ => (cos ψ ^ (2 / 3 : ℝ) + sin ψ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) ψ₀ :=
    (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp (hc.add hs)
  refine continuousAt_const.div hp ?_
  exact (Real.rpow_pos_of_pos hD _).ne'

/-- Easy-axis limit (spec `limits[0]`): `H_sw → 2K/(μ₀ M_s)` as `ψ → 0⁺`. -/
theorem switchingField_tendsto_easy (K μ0 Ms : ℝ) :
    Tendsto (switchingField K μ0 Ms) (𝓝[>] 0) (𝓝 (anisotropyField K μ0 Ms)) := by
  have h := continuousAt_switching K μ0 Ms 0 (by norm_num)
  have hv : switchingField K μ0 Ms 0 = anisotropyField K μ0 Ms := by
    simp [switchingField, anisotropyField]
  rw [← hv]
  exact h.tendsto.mono_left nhdsWithin_le_nhds

/-- Hard-axis limit (spec `limits[2]`): `H_sw → 2K/(μ₀ M_s)` as `ψ → π/2⁻`. -/
theorem switchingField_tendsto_hard (K μ0 Ms : ℝ) :
    Tendsto (switchingField K μ0 Ms) (𝓝[<] (π / 2)) (𝓝 (anisotropyField K μ0 Ms)) := by
  have h := continuousAt_switching K μ0 Ms (π / 2) (by norm_num)
  have hv : switchingField K μ0 Ms (π / 2) = anisotropyField K μ0 Ms := by
    simp [switchingField, anisotropyField]
  rw [← hv]
  exact h.tendsto.mono_left nhdsWithin_le_nhds

/-- `(x^{−3/2} − 1)/(x − 1) → −3/2` as `x → 1`. -/
lemma slope_rpow_neg_three_halves :
    Tendsto (fun x : ℝ => (x ^ (-(3 / 2) : ℝ) - 1) / (x - 1)) (𝓝[≠] 1) (𝓝 (-(3 / 2))) := by
  have h := Real.hasDerivAt_rpow_const (x := 1) (p := -(3 / 2)) (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one] at h
  refine (hasDerivAt_iff_tendsto_slope.1 h).congr (fun x => ?_)
  rw [slope_def_field, Real.one_rpow]

/-- Spec `limits[1]` (leading correction near the easy axis):
`(H_sw − H_K)/(H_K ψ^{2/3}) → −3/2` as `ψ → 0⁺`, i.e. `H_sw ≈ H_K (1 − 3ψ^{2/3}/2)`. -/
theorem switchingField_correction {K μ0 Ms : ℝ} (hK : 0 < K) (hμ : 0 < μ0) (hM : 0 < Ms) :
    Tendsto (fun ψ => (switchingField K μ0 Ms ψ - anisotropyField K μ0 Ms) /
      (anisotropyField K μ0 Ms * ψ ^ (2 / 3 : ℝ))) (𝓝[>] 0) (𝓝 (-(3 / 2))) := by
  set D : ℝ → ℝ := fun ψ => cos ψ ^ (2 / 3 : ℝ) + sin ψ ^ (2 / 3 : ℝ) with hDdef
  have hHK : 0 < anisotropyField K μ0 Ms := by unfold anisotropyField; positivity
  have hev : ∀ᶠ ψ in 𝓝[>] (0 : ℝ), ψ ∈ Ioo 0 (π / 2) :=
    Ioo_mem_nhdsGT (by positivity)
  -- `D(ψ) → 1`, `D(ψ) ≠ 1`
  have hD1 : Tendsto D (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt D 0 :=
        ((Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp
          continuous_cos.continuousAt).add
        ((Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp
          continuous_sin.continuousAt)
      have : D 0 = 1 := by simp [hDdef]
      rw [← this]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with ψ ⟨h0, h1⟩
      have hs : 0 < sin ψ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
      have hc : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
      have hc1 : cos ψ ≤ 1 := cos_le_one ψ
      have : cos ψ ^ (2 : ℝ) ≤ cos ψ ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hc hc1 (by norm_num)
      have hs1 : sin ψ < 1 := by
        have := sin_sq_add_cos_sq ψ; nlinarith
      have : sin ψ ^ (2 : ℝ) < sin ψ ^ (2 / 3 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt hs hs1 (by norm_num)
      have hpy : sin ψ ^ (2 : ℝ) + cos ψ ^ (2 : ℝ) = 1 := by
        rw [Real.rpow_two, Real.rpow_two]; exact sin_sq_add_cos_sq ψ
      simp only [hDdef, mem_compl_iff, mem_singleton_iff]
      intro h; linarith
  -- `(D(ψ) − 1)/ψ^{2/3} → 1`
  have hlin : Tendsto (fun ψ => (D ψ - 1) / ψ ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have hsin : Tendsto (fun ψ => (sin ψ / ψ) ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      have := (Real.continuousAt_rpow_const 1 (2 / 3 : ℝ) (Or.inl one_ne_zero)).tendsto.comp
        (Real.tendsto_sin_div_nhdsNE_zero.mono_left
          (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx)))
      rw [Real.one_rpow] at this
      exact this
    have hcos : Tendsto (fun ψ => (cos ψ ^ (2 / 3 : ℝ) - 1) / ψ ^ (2 / 3 : ℝ)) (𝓝[>] 0)
        (𝓝 0) := by
      have hup : Tendsto (fun ψ : ℝ => ψ ^ (4 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (4 / 3 : ℝ) (Or.inr (by norm_num))).tendsto
        rw [Real.zero_rpow (by norm_num)] at this
        exact this.mono_left nhdsWithin_le_nhds
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hup
      filter_upwards [hev] with ψ ⟨h0, h1⟩
      have hc : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
      have hc1 : cos ψ ≤ 1 := cos_le_one ψ
      have hle1 : cos ψ ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hc.le hc1 (by norm_num)
      have hge : cos ψ ^ (2 : ℝ) ≤ cos ψ ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hc hc1 (by norm_num)
      rw [Real.rpow_two] at hge
      have hsψ : sin ψ ≤ ψ := sin_le h0.le
      have hs0 : 0 < sin ψ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
      have hss : 1 - cos ψ ^ 2 ≤ ψ ^ 2 := by
        have := sin_sq_add_cos_sq ψ; nlinarith
      have hp : 0 < ψ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos h0 _
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, abs_of_nonpos (by linarith),
        div_le_iff₀ hp]
      have : ψ ^ (4 / 3 : ℝ) * ψ ^ (2 / 3 : ℝ) = ψ ^ 2 := by
        rw [← Real.rpow_add h0]; norm_num
      linarith
    have := hcos.add hsin
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hev] with ψ ⟨h0, h1⟩
    have hs0 : 0 < sin ψ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    rw [Real.div_rpow hs0.le h0.le]
    simp only [hDdef]
    ring
  have := (slope_rpow_neg_three_halves.comp hD1).mul hlin
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [hev, hD1 self_mem_nhdsWithin] with ψ hψ hne
  have hne' : D ψ - 1 ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨h0, h1⟩ := hψ
  have hDpos : 0 < D ψ :=
    add_pos (Real.rpow_pos_of_pos (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩) _)
      (Real.rpow_pos_of_pos (sin_pos_of_pos_of_lt_pi h0 (by linarith)) _)
  have hp : 0 < ψ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos h0 _
  simp only [Function.comp_apply]
  have hsw : switchingField K μ0 Ms ψ = anisotropyField K μ0 Ms * D ψ ^ (-(3 / 2) : ℝ) := by
    rw [Real.rpow_neg hDpos.le, switchingField, anisotropyField]
    simp only [hDdef]
    rw [div_eq_mul_inv]
  rw [hsw]
  field_simp

open Dim in
/-- `K/(μ₀ M_s)`: an energy density over (`μ₀`, N A⁻², times a magnetisation, A m⁻¹) is a
magnetic field strength, A m⁻¹. -/
theorem dim_switchingField :
    pressure / ((force * I ^ (-2 : ℤ)) * (I * L⁻¹)) = I * L⁻¹ := by dim_eq

end Stoodfast.Materials.Magnetism

#print axioms Stoodfast.Materials.Magnetism.hasDerivAt_energy
#print axioms Stoodfast.Materials.Magnetism.hasDerivAt_dEnergy
#print axioms Stoodfast.Materials.Magnetism.astroid
#print axioms Stoodfast.Materials.Magnetism.switchingField_tendsto_easy
#print axioms Stoodfast.Materials.Magnetism.switchingField_tendsto_hard
#print axioms Stoodfast.Materials.Magnetism.switchingField_correction
#print axioms Stoodfast.Materials.Magnetism.dim_switchingField
