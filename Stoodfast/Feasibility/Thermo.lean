/-
Copyright (c) 2026 Stoodfast contributors. Released under the Apache 2.0 licence.

# Thermodynamics and electron transport: the (generalised) Einstein relation

**What the formula says.** For electrons in a semiconductor at temperature `T`, the
diffusion coefficient `D` and the mobility `μ` are tied together. In a non-degenerate
(dilute) semiconductor `D / μ = k_B T / e` (Einstein, 1905). In a degenerate one, with a
parabolic band, the Stoodfast spec `einstein-relation` states

  `D / μ = (k_B T / e) · 2 F_{1/2}(η) / F_{-1/2}(η)`,  with `n = N_c (2/√π) F_{1/2}(η)`,

where `F_j(η) = ∫₀^∞ x^j / (1 + exp(x − η)) dx` is the complete Fermi–Dirac integral in the
*unnormalised* convention used by Nullius (`nullius/exactlang.py`).

An independent AI reviewer marked this spec "wrong", arguing the factor 2 should not be
there. This file settles the question by proof: with the unnormalised convention,
`dF_{1/2}/dη = (1/2) F_{-1/2}` (theorem `fermi_hasDerivAt`), so the factor 2 is **correct**.
(The reviewer's form, without the 2, is right only for the *normalised* integrals
`F_j / Γ(j+1)`.)

**Definitions (with sources).**
* Drift–diffusion electron current density `J = e μ n E + e D dn/dx`, `E = −dφ/dx`
  (S. M. Sze and K. K. Ng, *Physics of Semiconductor Devices*, 3rd ed., Wiley 2007,
  Section 1.5.4, current-density equations).
* In thermal equilibrium the electron density is `n = N_c · 𝓕(η)` where the reduced Fermi
  level is `η = (E_F − E_C)/(k_B T)` and the band edge follows the electrostatic potential,
  `E_C(x) = E_C0 − e φ(x)`, so `η(x) = η₀ + e φ(x)/(k_B T)` (Sze & Ng, Sections 1.4.1–1.4.2).
  `𝓕 = exp` is the Boltzmann (non-degenerate) case; `𝓕 = (2/√π) F_{1/2}` the parabolic-band
  Fermi–Dirac case (Sze & Ng, Eq. 1.4.x for `n = N_C (2/√π) F_{1/2}(η)`; equation number to
  check).
* Thermal equilibrium means zero net current, `J = 0`.

**What is proved.**
1. `einstein_general` — for *any* differentiable statistics `𝓕`, zero current at a point where
   the field is non-zero forces `D/μ = (k_B T/e) · 𝓕(η)/𝓕'(η)`.
2. `einstein_boltzmann` — the classical Einstein relation `D/μ = k_B T/e`.
3. `fermi_hasDerivAt` — `d F_j/dη = j · F_{j−1}` for every `j > 0` (differentiation under the
   integral sign plus integration by parts on `(0, ∞)`; both from Mathlib).
4. `einstein_fermi_dirac` — the spec's degenerate formula, factor 2 included.
5. `dim_D_over_mu` — `k_B T / e` has the dimension of `D / μ` (a voltage).

**Limits.** The drift–diffusion law and the equilibrium density are *models* (definitions
here). Lean proves the relation follows from them exactly; it does not prove that a real
semiconductor obeys them.
-/
import Stoodfast.Units.Constants

noncomputable section

namespace Stoodfast.Feasibility.Thermo

open Real MeasureTheory Set Filter Topology

/-! ## 1. The general Einstein relation -/

/-- Drift–diffusion electron current density (Sze & Ng, §1.5.4):
`J = e μ n E + e D (dn/dx)` with field `E = −dφ/dx`. Arguments: charge `e`, mobility `μ`,
diffusion coefficient `D`, density `n`, potential gradient `dφ`, density gradient `dn`. -/
def current (e μ D n dφ dn : ℝ) : ℝ := e * μ * n * (-dφ) + e * D * dn

/-- **Generalised Einstein relation.** Let the equilibrium density be
`n(y) = N_c · 𝓕(η₀ + e φ(y)/(k T))`. If the current vanishes at `x` and the field there
is non-zero, then `D / μ = (k T / e) · 𝓕(η) / 𝓕'(η)`. -/
theorem einstein_general (e μ D kT Nc η₀ x dφ F' : ℝ) (φ 𝓕 : ℝ → ℝ)
    (he : e ≠ 0) (hμ : μ ≠ 0) (hkT : kT ≠ 0) (hNc : Nc ≠ 0) (hdφ : dφ ≠ 0) (hF' : F' ≠ 0)
    (hφ : HasDerivAt φ dφ x)
    (h𝓕 : HasDerivAt 𝓕 F' (η₀ + e * φ x / kT))
    (dn : ℝ) (hn : HasDerivAt (fun y => Nc * 𝓕 (η₀ + e * φ y / kT)) dn x)
    (hJ : current e μ D (Nc * 𝓕 (η₀ + e * φ x / kT)) dφ dn = 0) :
    D / μ = kT / e * (𝓕 (η₀ + e * φ x / kT) / F') := by
  -- chain rule: dn/dx = N_c 𝓕'(η) e φ'(x)/(kT)
  have hη : HasDerivAt (fun y => η₀ + e * φ y / kT) (e * dφ / kT) x :=
    ((hφ.const_mul e).div_const kT).const_add η₀
  have hchain : HasDerivAt (fun y => Nc * 𝓕 (η₀ + e * φ y / kT)) (Nc * (F' * (e * dφ / kT))) x :=
    (h𝓕.comp x hη).const_mul Nc
  have hdn : dn = Nc * (F' * (e * dφ / kT)) := hn.unique hchain
  subst hdn
  simp only [current] at hJ
  set Fv := 𝓕 (η₀ + e * φ x / kT) with hFv
  clear_value Fv
  field_simp
  field_simp at hJ
  have h2 : e * dφ * Nc * (D * e * F' - μ * kT * Fv) = 0 := by
    linear_combination hJ
  have h3 : D * e * F' - μ * kT * Fv = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exfalso; simp_all
    · exact h
  linear_combination h3

/-- **Classical Einstein relation** (Einstein, *Ann. Phys.* 17, 549 (1905)): with Boltzmann
statistics `𝓕 = exp`, `D / μ = k T / e`. -/
theorem einstein_boltzmann (e μ D kT Nc η₀ x dφ : ℝ) (φ : ℝ → ℝ)
    (he : e ≠ 0) (hμ : μ ≠ 0) (hkT : kT ≠ 0) (hNc : Nc ≠ 0) (hdφ : dφ ≠ 0)
    (hφ : HasDerivAt φ dφ x)
    (dn : ℝ) (hn : HasDerivAt (fun y => Nc * exp (η₀ + e * φ y / kT)) dn x)
    (hJ : current e μ D (Nc * exp (η₀ + e * φ x / kT)) dφ dn = 0) :
    D / μ = kT / e := by
  have := einstein_general e μ D kT Nc η₀ x dφ (exp (η₀ + e * φ x / kT)) φ exp he hμ hkT hNc
    hdφ (exp_pos _).ne' hφ (hasDerivAt_exp _) dn hn hJ
  rw [this, div_self (exp_pos _).ne', mul_one]

/-! ## 2. The Fermi–Dirac integral and its derivative -/

/-- Fermi–Dirac occupation `1 / (1 + exp(x − η))`. -/
def occ (η x : ℝ) : ℝ := 1 / (1 + exp (x - η))

/-- Complete Fermi–Dirac integral, unnormalised (Nullius convention):
`F_j(η) = ∫₀^∞ x^j / (1 + exp(x − η)) dx`. -/
def fermi (j η : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), x ^ j * occ η x

lemma occ_pos (η x : ℝ) : 0 < occ η x := by unfold occ; positivity

lemma occ_le_exp (η x : ℝ) : occ η x ≤ exp η * exp (-x) := by
  unfold occ
  rw [div_le_iff₀ (by have := exp_pos (x - η); linarith), ← exp_add]
  have : exp (η + -x) * exp (x - η) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  nlinarith [exp_pos (η + -x), exp_pos (x - η)]

lemma occ_le_one (η x : ℝ) : occ η x ≤ 1 := by
  unfold occ; rw [div_le_one (by positivity)]; linarith [exp_pos (x - η)]

/-- `occ` as a function of `η` has derivative `occ (1 − occ)`. -/
lemma occ_hasDerivAt_eta (η x : ℝ) :
    HasDerivAt (fun s => occ s x) (occ η x * (1 - occ η x)) η := by
  have h1 : HasDerivAt (fun s => 1 + exp (x - s)) (exp (x - η) * (0 - 1)) η :=
    ((hasDerivAt_const η x).sub (hasDerivAt_id' η)).exp.const_add 1
  have h2 := (hasDerivAt_const η (1:ℝ)).div h1 (by positivity)
  unfold occ
  convert h2 using 1
  field_simp
  ring

/-- `occ` as a function of `x` has derivative `−occ (1 − occ)`. -/
lemma occ_hasDerivAt_x (η x : ℝ) :
    HasDerivAt (fun y => occ η y) (-(occ η x * (1 - occ η x))) x := by
  have h1 : HasDerivAt (fun y => 1 + exp (y - η)) (exp (x - η) * (1 - 0)) x :=
    ((hasDerivAt_id' x).sub (hasDerivAt_const x η)).exp.const_add 1
  have h2 := (hasDerivAt_const x (1:ℝ)).div h1 (by positivity)
  unfold occ
  convert h2 using 1
  field_simp
  ring

lemma occ_continuous (η : ℝ) : Continuous (fun x => occ η x) := by
  unfold occ
  exact continuous_const.div (continuous_const.add (continuous_exp.comp
    (continuous_id.sub continuous_const))) (fun _ => ne_of_gt (add_pos one_pos (exp_pos _)))

/-- Integrability of `x^a · exp(−x)`-dominated integrands on `(0, ∞)` for `a > −1`. -/
lemma integrableOn_of_le_gamma {f : ℝ → ℝ} {a C : ℝ} (ha : -1 < a)
    (hf : ContinuousOn f (Ioi 0)) (hb : ∀ x ∈ Ioi (0:ℝ), |f x| ≤ C * (exp (-x) * x ^ a)) :
    IntegrableOn f (Ioi 0) := by
  have hg : IntegrableOn (fun x => C * (exp (-x) * x ^ a)) (Ioi 0) := by
    have h := (GammaIntegral_convergent (s := a + 1) (by linarith)).const_mul C
    simp only [add_sub_cancel_right] at h
    exact h
  refine hg.mono' (hf.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa [Real.norm_eq_abs] using hb x hx

/-- Integration by parts: `∫ x^j occ(1 − occ) = j ∫ x^(j−1) occ` for `j > 0`. -/
lemma ibp (j η : ℝ) (hj : 0 < j) :
    ∫ x in Ioi (0:ℝ), x ^ j * (occ η x * (1 - occ η x)) =
      j * fermi (j - 1) η := by
  have hu : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => x ^ j) (j * x ^ (j - 1)) x :=
    fun x hx => hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun y => -occ η y) (occ η x * (1 - occ η x)) x := by
    intro x _
    have h := (occ_hasDerivAt_x η x).neg
    simp only [neg_neg] at h
    exact h
  have hcontpow : ∀ b : ℝ, ContinuousOn (fun x : ℝ => x ^ b) (Ioi 0) := fun b =>
    fun x hx => (continuousAt_rpow_const x b (Or.inl (ne_of_gt hx))).continuousWithinAt
  have huv' : IntegrableOn ((fun x => x ^ j) * fun x => occ η x * (1 - occ η x)) (Ioi 0) := by
    refine integrableOn_of_le_gamma (a := j) (C := exp η) (by linarith) ?_ ?_
    · exact (hcontpow j).mul ((occ_continuous η).continuousOn.mul
        (continuousOn_const.sub (occ_continuous η).continuousOn))
    · intro x hx
      have hx0 : (0:ℝ) < x := hx
      have h1 := occ_le_exp η x
      have h2 := occ_le_one η x
      have h3 := occ_pos η x
      have hp : 0 < x ^ j := rpow_pos_of_pos hx0 j
      simp only [Pi.mul_apply]
      rw [abs_of_nonneg (mul_nonneg hp.le (mul_nonneg h3.le (by linarith)))]
      have : occ η x * (1 - occ η x) ≤ exp η * exp (-x) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hp.le]
  have hu'v : IntegrableOn ((fun x => j * x ^ (j - 1)) * fun y => -occ η y) (Ioi 0) := by
    refine integrableOn_of_le_gamma (a := j - 1) (C := j * exp η) (by linarith) ?_ ?_
    · exact (continuousOn_const.mul (hcontpow (j - 1))).mul (occ_continuous η).continuousOn.neg
    · intro x hx
      have hx0 : (0:ℝ) < x := hx
      have hp : 0 < x ^ (j - 1) := rpow_pos_of_pos hx0 _
      simp only [Pi.mul_apply, mul_neg, abs_neg]
      rw [abs_of_nonneg (by have := occ_pos η x; positivity)]
      have := mul_le_mul_of_nonneg_left (occ_le_exp η x) (by positivity : 0 ≤ j * x ^ (j - 1))
      nlinarith
  -- boundary term at 0⁺: x^j · (−occ) → 0
  have h0 : Tendsto ((fun x => x ^ j) * fun y => -occ η y) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ j * -occ η x) 0 :=
      (continuousAt_rpow_const 0 j (Or.inr hj.le)).mul (occ_continuous η).neg.continuousAt
    have hc' := hc.tendsto
    have h00 : (0:ℝ) ^ j * -occ η 0 = 0 := by simp [zero_rpow hj.ne']
    rw [h00] at hc'
    exact hc'.mono_left nhdsWithin_le_nhds
  -- boundary term at ∞: |x^j occ| ≤ e^η x^j e^{−x} → 0
  have hinf : Tendsto ((fun x => x ^ j) * fun y => -occ η y) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => exp η * (x ^ j * exp (-1 * x))) atTop (𝓝 (exp η * 0)) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero j 1 one_pos).const_mul _
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.mul_apply, mul_neg, norm_neg, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := occ_pos η x; positivity)]
    have := mul_le_mul_of_nonneg_left (occ_le_exp η x) (rpow_pos_of_pos hx j).le
    simp only [neg_mul, one_mul]
    nlinarith
  have := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h0 hinf
  rw [this]
  simp only [sub_zero, zero_sub, fermi]
  rw [← integral_neg, ← integral_const_mul]
  congr 1; funext x; ring

/-- **Derivative of the Fermi–Dirac integral.** For every `j > 0`,
`d F_j / dη = j · F_{j−1}` (unnormalised convention). In particular
`d F_{1/2}/dη = (1/2) F_{−1/2}`. -/
theorem fermi_hasDerivAt (j η₀ : ℝ) (hj : 0 < j) :
    HasDerivAt (fermi j) (j * fermi (j - 1) η₀) η₀ := by
  have hcontpow : ContinuousOn (fun x : ℝ => x ^ j) (Ioi 0) :=
    fun x hx => (continuousAt_rpow_const x j (Or.inl (ne_of_gt hx))).continuousWithinAt
  set μ : Measure ℝ := volume.restrict (Ioi 0)
  have hmeas : ∀ η, AEStronglyMeasurable (fun x => x ^ j * occ η x) μ := fun η =>
    (hcontpow.mul (occ_continuous η).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hint : Integrable (fun x => x ^ j * occ η₀ x) μ := by
    refine integrableOn_of_le_gamma (a := j) (C := exp η₀) (by linarith)
      (hcontpow.mul (occ_continuous η₀).continuousOn) ?_
    intro x hx
    have hp : 0 < x ^ j := rpow_pos_of_pos hx j
    rw [abs_of_nonneg (mul_nonneg hp.le (occ_pos η₀ x).le)]
    have := mul_le_mul_of_nonneg_left (occ_le_exp η₀ x) hp.le
    nlinarith
  have hbound_int : Integrable (fun x => exp (η₀ + 1) * (exp (-x) * x ^ j)) μ := by
    have h := (GammaIntegral_convergent (s := j + 1) (by linarith)).const_mul (exp (η₀ + 1))
    simp only [add_sub_cancel_right] at h
    exact h
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun η x => x ^ j * occ η x)
    (F' := fun η x => x ^ j * (occ η x * (1 - occ η x)))
    (x₀ := η₀) (s := Metric.ball η₀ 1)
    (bound := fun x => exp (η₀ + 1) * (exp (-x) * x ^ j))
    (Metric.ball_mem_nhds η₀ one_pos)
    (Filter.Eventually.of_forall hmeas) hint
    (((hcontpow.mul ((occ_continuous η₀).continuousOn.mul
      (continuousOn_const.sub (occ_continuous η₀).continuousOn)))).aestronglyMeasurable
      measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx η hη
      have hx0 : (0:ℝ) < x := hx
      have hp : 0 < x ^ j := rpow_pos_of_pos hx0 j
      have h1 := occ_le_exp η x
      have h2 := occ_le_one η x
      have h3 := occ_pos η x
      have hηle : η ≤ η₀ + 1 := by
        have := Metric.mem_ball.mp hη
        rw [Real.dist_eq] at this
        linarith [abs_lt.mp this]
      have hexp : exp η ≤ exp (η₀ + 1) := exp_le_exp.mpr hηle
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le (mul_nonneg h3.le (by linarith)))]
      have h4 : occ η x * (1 - occ η x) ≤ exp (η₀ + 1) * exp (-x) := by
        have := mul_le_mul_of_nonneg_right hexp (exp_pos (-x)).le
        nlinarith
      have := mul_le_mul_of_nonneg_left h4 hp.le
      nlinarith)
    hbound_int
    (by
      filter_upwards with x η _
      exact (occ_hasDerivAt_eta η x).const_mul (x ^ j))
  have h2 := key.2
  rw [show (∫ a, (fun η x => x ^ j * (occ η x * (1 - occ η x))) η₀ a ∂μ) =
      j * fermi (j - 1) η₀ from ibp j η₀ hj] at h2
  exact h2

/-- **The spec's degenerate Einstein relation, factor 2 included.** With the parabolic-band
density `n = N_c (2/√π) F_{1/2}(η)`, zero current gives
`D / μ = (k T / e) · 2 F_{1/2}(η) / F_{−1/2}(η)`. -/
theorem einstein_fermi_dirac (e μ D kT Nc η₀ x dφ : ℝ) (φ : ℝ → ℝ)
    (he : e ≠ 0) (hμ : μ ≠ 0) (hkT : kT ≠ 0) (hNc : Nc ≠ 0) (hdφ : dφ ≠ 0)
    (hφ : HasDerivAt φ dφ x)
    (hF : fermi (-1/2) (η₀ + e * φ x / kT) ≠ 0)
    (dn : ℝ)
    (hn : HasDerivAt (fun y => Nc * (2 / √π * fermi (1/2) (η₀ + e * φ y / kT))) dn x)
    (hJ : current e μ D (Nc * (2 / √π * fermi (1/2) (η₀ + e * φ x / kT))) dφ dn = 0) :
    D / μ = kT / e * (2 * fermi (1/2) (η₀ + e * φ x / kT) /
      fermi (-1/2) (η₀ + e * φ x / kT)) := by
  set η := η₀ + e * φ x / kT
  have hd : HasDerivAt (fun t => 2 / √π * fermi (1/2) t) (2 / √π * (1/2 * fermi (-1/2) η)) η := by
    have := (fermi_hasDerivAt (1/2) η (by norm_num)).const_mul (2 / √π)
    norm_num at this ⊢
    exact this
  have hpi : (2:ℝ) / √π ≠ 0 := by positivity
  have := einstein_general e μ D kT Nc η₀ x dφ (2 / √π * (1/2 * fermi (-1/2) η)) φ
    (fun t => 2 / √π * fermi (1/2) t) he hμ hkT hNc hdφ
    (mul_ne_zero hpi (mul_ne_zero (by norm_num) hF)) hφ hd dn hn hJ
  rw [this]
  generalize fermi (1/2) η = A at *
  generalize fermi (-1/2) η = B at *
  field_simp

/-! ## Units -/

open Dim

/-- `k_B T / e` (J K⁻¹ · K / C) has the dimension of `D / μ` (m² s⁻¹ / (m² V⁻¹ s⁻¹) = V). -/
theorem dim_D_over_mu : SI.dim_k * Θ / charge = diffusivity / mobility := by dim_eq
/-- The reduced Fermi level `e φ / (k_B T)` is dimensionless. -/
theorem dim_eta : charge * voltage / (SI.dim_k * Θ) = 1 := by dim_eq

end Stoodfast.Feasibility.Thermo

end

#print axioms Stoodfast.Feasibility.Thermo.einstein_general
#print axioms Stoodfast.Feasibility.Thermo.einstein_boltzmann
#print axioms Stoodfast.Feasibility.Thermo.fermi_hasDerivAt
#print axioms Stoodfast.Feasibility.Thermo.einstein_fermi_dirac
#print axioms Stoodfast.Feasibility.Thermo.dim_D_over_mu
