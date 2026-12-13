/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Chemistry.ButlerVolmer

/-!
# Fields · electrochemistry · electrode kinetics and current–potential waves

Formulas that are, underneath, the Butler–Volmer current `i = i₀ (e^{αₐ u} − e^{−α_c u})`,
`u = F η/(R T)` (already in `Stoodfast.Chemistry.ButlerVolmer`), or a logistic
(Nernst/Fermi-type) wave `1/(1 + e^{x})`. Each is stated exactly as in its library spec.

## Main results

* `bv_hasDerivAt`, `current_hasDerivAt`: the derivative of the Butler–Volmer current.
* `charge_transfer_slope`: at zero overpotential the slope `di/dη` is `1/R_ct` with
  `R_ct = R T/(n F i₀)`, `n = αₐ + α_c` (spec `linearized-charge-transfer-resistance`).
* `wagner_polarization_slope`: the Wagner number is `κ/(L · di/dη)` for Butler–Volmer
  kinetics at any overpotential; `wagner_linear`: its value at `η = 0`
  (spec `wagner-number-current-distribution`).
* `tafel_iff`: the Tafel equation is the exact inverse of the anodic branch
  `j = j₀ exp(α n F η/(R T))` (spec `tafel-equation`).
* `saveant_tendsto_plateau`, `saveant_tendsto_high_temperature`, `saveant_half_wave`:
  limits of the catalytic S-shaped wave (spec `saveant-catalytic-current`).
* `frumkin_no_diffuse_layer`, `frumkin_tendsto_high_temperature`, `frumkin_eq`: the Frumkin
  double-layer correction (spec `frumkin-double-layer-correction`).
* `thinLayer_at_formal`, `thinLayer_le_peak`: the thin-layer voltammetric wave is largest at
  the formal potential, where it equals `n² F² v V c/(4 R T)`
  (spec `thin-layer-cell-cv-peak-current`).
* `hebbWagner_hasDerivAt_zero`, `hebbWagner_tendsto_electron_saturation`: low-voltage ohmic
  slope and electron-branch saturation of the Hebb–Wagner current
  (spec `hebb-wagner-polarization-current`).
* `heyrovskyIlkovic_tendsto_plateau`, `heyrovskyIlkovic_half_wave`: the polarographic wave
  reaches `i_d` at negative potentials and `i_d/2` at the half-wave potential
  (spec `heyrovsky-ilkovic-half-wave`).

## Assumptions

`F`, `R` are real parameters. The Butler–Volmer law and the wave shapes are taken as
definitions (Bard and Faulkner, *Electrochemical Methods*, 2nd ed., Wiley 2001, chapters 3,
5, 11 and 12, to check).

## Not proved

The microscopic origin of any of the rate laws; the Tafel-regime limits of the Wagner number;
the hole branch of the Hebb–Wagner current; the anodic foot of the polarographic wave.
-/

noncomputable section

namespace Stoodfast.Fields.Electrochemistry.Kinetics

open Real Filter Topology
open Stoodfast.Chemistry.ButlerVolmer (bv)

/-- `a (x − x₀)/b → −∞` as `x → −∞`, for `a, b > 0`. -/
lemma tendsto_scaled_atBot {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ : ℝ) :
    Tendsto (fun x : ℝ => a * (x - x₀) / b) atBot atBot := by
  have e : (fun x : ℝ => a * (x - x₀) / b) = fun x => a / b * x + -(a / b * x₀) := by
    funext x; ring
  rw [e]
  exact tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot (div_pos ha hb))

/-- `c/(R T) → 0` as `T → ∞`, for `R > 0`. -/
lemma tendsto_const_div_mul_atTop (c : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun T : ℝ => c / (R * T)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hR)

/-! ## The Butler–Volmer slope: charge-transfer resistance and Wagner number -/

/-- Derivative of the dimensionless Butler–Volmer function. -/
theorem bv_hasDerivAt (αa αc u : ℝ) :
    HasDerivAt (bv αa αc) (αa * exp (αa * u) + αc * exp (-αc * u)) u := by
  have h1 := ((hasDerivAt_id u).const_mul αa).exp
  have h2 := ((hasDerivAt_id u).const_mul (-αc)).exp
  have h : HasDerivAt (fun u => exp (αa * u) - exp (-αc * u)) _ u := h1.sub h2
  exact h.congr_deriv (by simp only [id_eq, mul_one]; ring)

/-- Derivative of the Butler–Volmer current `i(η) = i₀ · bv(F η/(R T))` with respect to the
overpotential. -/
theorem current_hasDerivAt (i0 αa αc F R T η : ℝ) :
    HasDerivAt (fun η => i0 * bv αa αc (F * η / (R * T)))
      (i0 * F / (R * T) *
        (αa * exp (αa * (F * η / (R * T))) + αc * exp (-αc * (F * η / (R * T))))) η := by
  have hin : HasDerivAt (fun η : ℝ => F * η / (R * T)) (F * 1 / (R * T)) η :=
    ((hasDerivAt_id η).const_mul F).div_const (R * T)
  have h := ((bv_hasDerivAt αa αc (F * η / (R * T))).comp η hin).const_mul i0
  exact h.congr_deriv (by ring)

/-- Linearized charge-transfer resistance `R_ct = R T/(n F i₀)`. -/
def chargeTransferResistance (R T n F i0 : ℝ) : ℝ := R * T / (n * F * i0)

/-- **Charge-transfer resistance, derived.** For Butler–Volmer kinetics with
`αₐ + α_c = n`, the slope of the current at zero overpotential is `1/R_ct`. -/
theorem charge_transfer_slope {αa αc n : ℝ} (i0 F R T : ℝ) (hn : αa + αc = n) :
    HasDerivAt (fun η => i0 * bv αa αc (F * η / (R * T)))
      (1 / chargeTransferResistance R T n F i0) 0 := by
  refine (current_hasDerivAt i0 αa αc F R T 0).congr_deriv ?_
  unfold chargeTransferResistance
  rw [mul_zero, zero_div, mul_zero, mul_zero, exp_zero, mul_one, mul_one, hn, one_div_div]
  ring

/-- Wagner number for Butler–Volmer kinetics,
`κ R T/(L i₀ F (αₐ e^{αₐ F η/(R T)} + α_c e^{−α_c F η/(R T)}))`. -/
def wagner (κ R T L i0 F αa αc η : ℝ) : ℝ :=
  κ * R * T / (L * i0 * F *
    (αa * exp (αa * F * η / (R * T)) + αc * exp (-αc * F * η / (R * T))))

/-- **Wagner number, derived.** The Wagner number is the conductivity times the polarization
resistance `dη/di` over the length `L`: the Butler–Volmer slope `di/dη` equals
`κ/(L · Wa)`. -/
theorem wagner_polarization_slope {κ R T L i0 F αa αc : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hT : 0 < T) (hL : 0 < L) (hi : 0 < i0) (hF : 0 < F) (ha : 0 < αa) (hc : 0 < αc) (η : ℝ) :
    HasDerivAt (fun η => i0 * bv αa αc (F * η / (R * T)))
      (κ / (L * wagner κ R T L i0 F αa αc η)) η := by
  refine (current_hasDerivAt i0 αa αc F R T η).congr_deriv ?_
  unfold wagner
  have e1 : αa * (F * η / (R * T)) = αa * F * η / (R * T) := by ring
  have e2 : -αc * (F * η / (R * T)) = -αc * F * η / (R * T) := by ring
  rw [e1, e2]
  have hS : 0 < αa * exp (αa * F * η / (R * T)) + αc * exp (-αc * F * η / (R * T)) := by
    positivity
  field_simp

/-- Linear kinetics (spec `limits[0]`): at `η = 0` the Wagner number is
`κ R T/(L i₀ F (αₐ + α_c))`. -/
theorem wagner_linear (κ R T L i0 F αa αc : ℝ) :
    wagner κ R T L i0 F αa αc 0 = κ * R * T / (L * i0 * F * (αa + αc)) := by
  simp [wagner]

/-! ## Tafel equation -/

/-- Tafel overpotential `(R T/(α n F)) ln(j/j₀)`. -/
def tafel (R T α n F j j0 : ℝ) : ℝ := R * T / (α * n * F) * log (j / j0)

/-- **Tafel equation as an exact inverse.** For positive parameters, the anodic branch
`j = j₀ exp(α n F η/(R T))` holds if and only if `η` is the Tafel overpotential. -/
theorem tafel_iff {R T α n F j j0 η : ℝ} (hR : 0 < R) (hT : 0 < T) (hα : 0 < α) (hn : 0 < n)
    (hF : 0 < F) (hj : 0 < j) (hj0 : 0 < j0) :
    j = j0 * exp (α * n * F * η / (R * T)) ↔ η = tafel R T α n F j j0 := by
  unfold tafel
  constructor
  · intro h
    have e : j / j0 = exp (α * n * F * η / (R * T)) := by rw [h]; field_simp
    rw [e, log_exp]
    field_simp
  · intro h
    have e : α * n * F * η / (R * T) = log (j / j0) := by rw [h]; field_simp
    rw [e, exp_log (div_pos hj hj0)]
    field_simp

/-! ## Savéant's catalytic wave -/

/-- Catalytic (EC′) current `F A C_cat √(D k₂ C_sub)/(1 + exp(F (E − E⁰)/(R T)))`. -/
def saveant (F area Ccat D k2 Csub R T pot pot0 : ℝ) : ℝ :=
  F * area * Ccat * √(D * k2 * Csub) / (1 + exp (F * (pot - pot0) / (R * T)))

/-- Plateau (spec `limits[0]`): the current tends to `F A C_cat √(D k₂ C_sub)` as the
potential goes to `−∞`. -/
theorem saveant_tendsto_plateau {F R T : ℝ} (area Ccat D k2 Csub pot0 : ℝ) (hF : 0 < F)
    (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun pot => saveant F area Ccat D k2 Csub R T pot pot0) atBot
      (𝓝 (F * area * Ccat * √(D * k2 * Csub))) := by
  have h := tendsto_exp_atBot.comp (tendsto_scaled_atBot hF (mul_pos hR hT) pot0)
  have h' := (tendsto_const_nhds (x := F * area * Ccat * √(D * k2 * Csub))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add h) (by norm_num)
  simp only [add_zero, div_one] at h'
  exact h'

/-- High temperature (spec `limits[1]`): the wave flattens to half the plateau. -/
theorem saveant_tendsto_high_temperature {R : ℝ} (F area Ccat D k2 Csub pot pot0 : ℝ)
    (hR : 0 < R) :
    Tendsto (fun T => saveant F area Ccat D k2 Csub R T pot pot0) atTop
      (𝓝 (F * area * Ccat * √(D * k2 * Csub) / 2)) := by
  have h := (continuous_exp.tendsto 0).comp (tendsto_const_div_mul_atTop (F * (pot - pot0)) hR)
  have h' := (tendsto_const_nhds (x := F * area * Ccat * √(D * k2 * Csub))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add h) (by norm_num)
  have e : (1 : ℝ) + 1 = 2 := by norm_num
  rw [exp_zero, e] at h'
  exact h'

/-- At the formal potential the current is exactly half the plateau. -/
theorem saveant_half_wave (F area Ccat D k2 Csub R T pot0 : ℝ) :
    saveant F area Ccat D k2 Csub R T pot0 pot0 = F * area * Ccat * √(D * k2 * Csub) / 2 := by
  unfold saveant
  rw [sub_self, mul_zero, zero_div, exp_zero]
  norm_num

/-! ## Frumkin double-layer correction -/

/-- Apparent rate constant with the Frumkin correction,
`k⁰ exp(−α n F (η − φ₂)/(R T)) exp(−z F φ₂/(R T))`. -/
def frumkinRate (k0 α ne F R T z η φ2 : ℝ) : ℝ :=
  k0 * exp (-α * ne * F * (η - φ2) / (R * T)) * exp (-z * F * φ2 / (R * T))

/-- Vanishing diffuse-layer potential (spec `limits[0]`). -/
theorem frumkin_no_diffuse_layer (k0 α ne F R T z η : ℝ) :
    frumkinRate k0 α ne F R T z η 0 = k0 * exp (-α * ne * F * η / (R * T)) := by
  simp [frumkinRate]

/-- The usual Frumkin form: the uncorrected rate times `exp((α n − z) F φ₂/(R T))`. -/
theorem frumkin_eq (k0 α ne F R T z η φ2 : ℝ) :
    frumkinRate k0 α ne F R T z η φ2 =
      k0 * exp (-α * ne * F * η / (R * T)) * exp ((α * ne - z) * F * φ2 / (R * T)) := by
  unfold frumkinRate
  have e : -α * ne * F * (η - φ2) / (R * T) + -z * F * φ2 / (R * T) =
      -α * ne * F * η / (R * T) + (α * ne - z) * F * φ2 / (R * T) := by ring
  rw [mul_assoc k0, ← exp_add, mul_assoc k0, ← exp_add, e]

/-- High temperature (spec `limits[1]`): the apparent rate constant tends to `k⁰`. -/
theorem frumkin_tendsto_high_temperature {R : ℝ} (k0 α ne F z η φ2 : ℝ) (hR : 0 < R) :
    Tendsto (fun T => frumkinRate k0 α ne F R T z η φ2) atTop (𝓝 k0) := by
  have h1 := (continuous_exp.tendsto 0).comp
    (tendsto_const_div_mul_atTop (-α * ne * F * (η - φ2)) hR)
  have h2 := (continuous_exp.tendsto 0).comp (tendsto_const_div_mul_atTop (-z * F * φ2) hR)
  have h := ((tendsto_const_nhds (x := k0)).mul h1).mul h2
  simp only [exp_zero, mul_one] at h
  exact h

/-! ## Thin-layer cell voltammetry -/

/-- The reversible thin-layer wave `(n² F² v V c/(R T)) e^{x}/(1 + e^{x})²`,
`x = n F (E − E⁰′)/(R T)`. -/
def thinLayerCurrent (n F v V c R T E E0 : ℝ) : ℝ :=
  n ^ 2 * F ^ 2 * v * V * c / (R * T) * exp (n * F * (E - E0) / (R * T)) /
    (1 + exp (n * F * (E - E0) / (R * T))) ^ 2

/-- The spec's peak current `n² F² v V c/(4 R T)`. -/
def thinLayerPeak (n F v V c R T : ℝ) : ℝ := n ^ 2 * F ^ 2 * v * V * c / (4 * R * T)

/-- `e^{x}/(1 + e^{x})² ≤ 1/4`. -/
lemma exp_div_one_add_exp_sq_le (x : ℝ) : exp x / (1 + exp x) ^ 2 ≤ 1 / 4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - exp x)]

/-- At the formal potential the wave equals the spec's peak current (spec `limits[0]`). -/
theorem thinLayer_at_formal (n F v V c R T E0 : ℝ) :
    thinLayerCurrent n F v V c R T E0 E0 = thinLayerPeak n F v V c R T := by
  unfold thinLayerCurrent thinLayerPeak
  rw [sub_self, mul_zero, zero_div, exp_zero]
  ring

/-- **The peak really is the maximum.** At every potential the thin-layer wave is at most
`n² F² v V c/(4 R T)`. -/
theorem thinLayer_le_peak {v V c R T : ℝ} (n F E E0 : ℝ) (hv : 0 ≤ v) (hV : 0 ≤ V)
    (hc : 0 ≤ c) (hR : 0 < R) (hT : 0 < T) :
    thinLayerCurrent n F v V c R T E E0 ≤ thinLayerPeak n F v V c R T := by
  unfold thinLayerCurrent thinLayerPeak
  have h := exp_div_one_add_exp_sq_le (n * F * (E - E0) / (R * T))
  have hK : 0 ≤ n ^ 2 * F ^ 2 * v * V * c / (R * T) := by positivity
  calc n ^ 2 * F ^ 2 * v * V * c / (R * T) * exp (n * F * (E - E0) / (R * T)) /
        (1 + exp (n * F * (E - E0) / (R * T))) ^ 2
      = n ^ 2 * F ^ 2 * v * V * c / (R * T) * (exp (n * F * (E - E0) / (R * T)) /
        (1 + exp (n * F * (E - E0) / (R * T))) ^ 2) := by ring
    _ ≤ n ^ 2 * F ^ 2 * v * V * c / (R * T) * (1 / 4) := mul_le_mul_of_nonneg_left h hK
    _ = n ^ 2 * F ^ 2 * v * V * c / (4 * R * T) := by ring

/-! ## Hebb–Wagner polarization current -/

/-- Steady electronic leakage current of an ion-blocking (Hebb–Wagner) cell,
`(A R T/(L F)) (σ_n (1 − e^{−U F/(R T)}) + σ_p (e^{U F/(R T)} − 1))`. -/
def hebbWagner (area R T L F σn σp U : ℝ) : ℝ :=
  area * R * T / (L * F) *
    (σn * (1 - exp (-U * F / (R * T))) + σp * (exp (U * F / (R * T)) - 1))

/-- Low voltage (spec `limits[0]`): the current starts from zero with the ohmic slope
`A (σ_n + σ_p)/L`, so `I ≈ A (σ_n + σ_p) U/L`. -/
theorem hebbWagner_hasDerivAt_zero {R T F : ℝ} (area L σn σp : ℝ) (hR : R ≠ 0) (hT : T ≠ 0)
    (hF : F ≠ 0) :
    HasDerivAt (fun U => hebbWagner area R T L F σn σp U) (area * (σn + σp) / L) 0 := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const F).div_const (R * T)).exp
  have h2 := (((hasDerivAt_id (0 : ℝ)).neg.mul_const F).div_const (R * T)).exp
  have h := (((h2.const_sub 1).const_mul σn).add ((h1.sub_const 1).const_mul σp)).const_mul
    (area * R * T / (L * F))
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, id_eq, neg_zero, zero_mul, zero_div, exp_zero]
  field_simp

/-- The current vanishes at zero voltage. -/
theorem hebbWagner_zero (area R T L F σn σp : ℝ) : hebbWagner area R T L F σn σp 0 = 0 := by
  simp [hebbWagner]

/-- Electron saturation (spec `limits[2]`): with no hole conduction the current tends to
`(A R T/(L F)) σ_n` at high voltage. -/
theorem hebbWagner_tendsto_electron_saturation {R T F : ℝ} (area L σn : ℝ) (hR : 0 < R)
    (hT : 0 < T) (hF : 0 < F) :
    Tendsto (fun U => hebbWagner area R T L F σn 0 U) atTop
      (𝓝 (area * R * T / (L * F) * σn)) := by
  have hlin : Tendsto (fun U : ℝ => -U * F / (R * T)) atTop atBot := by
    have e : (fun U : ℝ => -U * F / (R * T)) = fun U => -(F / (R * T) * U) := by
      funext U; ring
    rw [e]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (div_pos hF (mul_pos hR hT)))
  have hexp := tendsto_exp_atBot.comp hlin
  have h := ((hexp.const_sub 1).const_mul σn).const_mul (area * R * T / (L * F))
  simp only [sub_zero, mul_one] at h
  have e : ∀ U : ℝ, hebbWagner area R T L F σn 0 U =
      area * R * T / (L * F) * (σn * (1 - exp (-U * F / (R * T)))) := by
    intro U
    unfold hebbWagner
    ring
  simp only [e]
  exact h

/-! ## Heyrovský–Ilkovič polarographic wave -/

/-- Reversible polarographic wave `i_d/(1 + √(D_O/D_R) exp(n F (E − E⁰)/(R T)))`. -/
def heyrovskyIlkovic (id DO DR n F R T E E0 : ℝ) : ℝ :=
  id / (1 + √(DO / DR) * exp (n * F * (E - E0) / (R * T)))

/-- Cathodic plateau (spec `limits[0]`): the current tends to the diffusion-limited `i_d`. -/
theorem heyrovskyIlkovic_tendsto_plateau {n F R T : ℝ} (id DO DR E0 : ℝ) (hn : 0 < n)
    (hF : 0 < F) (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun E => heyrovskyIlkovic id DO DR n F R T E E0) atBot (𝓝 id) := by
  have h := (tendsto_exp_atBot.comp
    (tendsto_scaled_atBot (mul_pos hn hF) (mul_pos hR hT) E0)).const_mul (√(DO / DR))
  have h' := (tendsto_const_nhds (x := id)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add h) (by norm_num)
  simp only [mul_zero, add_zero, div_one] at h'
  exact h'

/-- **Half-wave potential.** At `E = E⁰ − (R T/(n F)) ln √(D_O/D_R)` the current is exactly
half the limiting current. -/
theorem heyrovskyIlkovic_half_wave {DO DR n F R T : ℝ} (id E0 : ℝ) (hDO : 0 < DO)
    (hDR : 0 < DR) (hn : n ≠ 0) (hF : F ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) :
    heyrovskyIlkovic id DO DR n F R T (E0 - R * T / (n * F) * log √(DO / DR)) E0 = id / 2 := by
  unfold heyrovskyIlkovic
  have hs : 0 < √(DO / DR) := sqrt_pos.mpr (div_pos hDO hDR)
  have e : n * F * (E0 - R * T / (n * F) * log √(DO / DR) - E0) / (R * T) =
      -log √(DO / DR) := by
    field_simp
    ring
  rw [e, exp_neg, exp_log hs, mul_inv_cancel₀ hs.ne']
  norm_num

end Stoodfast.Fields.Electrochemistry.Kinetics

#print axioms Stoodfast.Fields.Electrochemistry.Kinetics.charge_transfer_slope
#print axioms Stoodfast.Fields.Electrochemistry.Kinetics.wagner_polarization_slope
#print axioms Stoodfast.Fields.Electrochemistry.Kinetics.tafel_iff
#print axioms Stoodfast.Fields.Electrochemistry.Kinetics.saveant_tendsto_plateau
#print axioms Stoodfast.Fields.Electrochemistry.Kinetics.frumkin_tendsto_high_temperature
#print axioms Stoodfast.Fields.Electrochemistry.Kinetics.thinLayer_le_peak
#print axioms Stoodfast.Fields.Electrochemistry.Kinetics.hebbWagner_hasDerivAt_zero
#print axioms Stoodfast.Fields.Electrochemistry.Kinetics.hebbWagner_tendsto_electron_saturation
#print axioms Stoodfast.Fields.Electrochemistry.Kinetics.heyrovskyIlkovic_half_wave
