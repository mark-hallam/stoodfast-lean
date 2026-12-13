/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Fields.Chemistry.Equilibria
import Stoodfast.Fields.Chemistry.Asymptotics

/-!
# Fields · biophysics · binding curves and survival probabilities

Oxygen-binding curves of a four-site protein (Adair, Monod–Wyman–Changeux), the Morrison
tight-binding inhibition curve, and the Poisson tumour-control probability, each tied to the
model it comes from.

## Main results

* `adair_of_stepwise`: stepwise binding equilibria `[Hb(O₂)ᵢ] = Kᵢ p [Hb(O₂)ᵢ₋₁]` give the
  Adair saturation; `adair_identical_sites`: with statistical constants it is the single
  hyperbola `k p/(1 + k p)`; `adair_low_pressure`: `Y/(K₁ p/4) → 1` as `p → 0`.
* `bindingPolynomial_hasDerivAt`, `mwc_eq_binding_polynomial`: the MWC saturation is
  `a Z'(a)/(4 Z(a))` for the binding polynomial `Z(a) = (1 + a)⁴ + L (1 + c a)⁴`, `a = p/K_R`;
  `mwc_relaxed`: at `L = 0` it is `p/(p + K_R)`; `mwc_tense`: as `L → ∞` it tends to
  `c p/(K_R + c p)`.
* `morrison_eq`, `morrison_massAction`, `morrison_mem`, `morrison_stoichiometric`: the
  Morrison activity is the free-enzyme fraction of the exact 1:1 binding quadratic.
* `tcp_lower`, `tcp_upper`: `1 − N s ≤ (1 − s)^N ≤ e^{−N s}` for the surviving fraction
  `s = e^{−n(αd + βd²)}`: the two limiting forms of the spec bracket the exact value.

## Assumptions

Adair: four sites, stepwise mass-action equilibria. MWC: concerted two-state tetramer with
binding polynomial `Z`. Morrison: 1:1 reversible inhibitor binding at equilibrium, activity
proportional to free enzyme. Tumour control: independent cell survival with the
linear-quadratic surviving fraction; `N ≥ 1`.

## Not proved

The statistical-mechanical origin of the binding polynomial; the high-pressure limits of the
Adair and MWC curves; the linear-quadratic survival model.
-/

noncomputable section

namespace Stoodfast.Fields.Biophysics.Binding

open Real Filter Topology Stoodfast.Fields.Chemistry.Equilibria
  Stoodfast.Fields.Chemistry.Asymptotics

/-! ## Adair equation -/

/-- Adair fractional saturation of a four-site molecule (the spec's exact form). -/
def adair (p K1 K2 K3 K4 : ℝ) : ℝ :=
  (K1 * p + 2 * K1 * K2 * p ^ 2 + 3 * K1 * K2 * K3 * p ^ 3 + 4 * K1 * K2 * K3 * K4 * p ^ 4) /
    (4 * (1 + K1 * p + K1 * K2 * p ^ 2 + K1 * K2 * K3 * p ^ 3 + K1 * K2 * K3 * K4 * p ^ 4))

/-- **Derivation from stepwise equilibria.** If the species with `i` ligands bound have
concentrations `c₀, …, c₄` with `cᵢ = Kᵢ p cᵢ₋₁`, the bound ligand per site,
`(c₁ + 2c₂ + 3c₃ + 4c₄)/(4 (c₀ + c₁ + c₂ + c₃ + c₄))`, is the Adair expression. -/
theorem adair_of_stepwise {p K1 K2 K3 K4 c0 c1 c2 c3 c4 : ℝ} (hc0 : c0 ≠ 0)
    (h1 : c1 = K1 * p * c0) (h2 : c2 = K2 * p * c1) (h3 : c3 = K3 * p * c2)
    (h4 : c4 = K4 * p * c3) :
    (c1 + 2 * c2 + 3 * c3 + 4 * c4) / (4 * (c0 + c1 + c2 + c3 + c4)) = adair p K1 K2 K3 K4 := by
  have hn : c1 + 2 * c2 + 3 * c3 + 4 * c4 = c0 * (K1 * p + 2 * K1 * K2 * p ^ 2 +
      3 * K1 * K2 * K3 * p ^ 3 + 4 * K1 * K2 * K3 * K4 * p ^ 4) := by
    rw [h4, h3, h2, h1]
    ring
  have hd : 4 * (c0 + c1 + c2 + c3 + c4) = c0 * (4 * (1 + K1 * p + K1 * K2 * p ^ 2 +
      K1 * K2 * K3 * p ^ 3 + K1 * K2 * K3 * K4 * p ^ 4)) := by
    rw [h4, h3, h2, h1]
    ring
  rw [hn, hd, mul_div_mul_left _ _ hc0]
  rfl

/-- **Four identical independent sites** (spec `limits[2]`): with the statistical constants
`K₁ = 4k`, `K₂ = 3k/2`, `K₃ = 2k/3`, `K₄ = k/4` the curve is the hyperbola `k p/(1 + k p)`. -/
theorem adair_identical_sites {k p : ℝ} (h : 1 + k * p ≠ 0) :
    adair p (4 * k) (3 * k / 2) (2 * k / 3) (k / 4) = k * p / (1 + k * p) := by
  unfold adair
  have hn : 4 * k * p + 2 * (4 * k) * (3 * k / 2) * p ^ 2 +
      3 * (4 * k) * (3 * k / 2) * (2 * k / 3) * p ^ 3 +
      4 * (4 * k) * (3 * k / 2) * (2 * k / 3) * (k / 4) * p ^ 4 =
      4 * (1 + k * p) ^ 3 * (k * p) := by ring
  have hd : 4 * (1 + 4 * k * p + 4 * k * (3 * k / 2) * p ^ 2 +
      4 * k * (3 * k / 2) * (2 * k / 3) * p ^ 3 +
      4 * k * (3 * k / 2) * (2 * k / 3) * (k / 4) * p ^ 4) =
      4 * (1 + k * p) ^ 3 * (1 + k * p) := by ring
  rw [hn, hd, mul_div_mul_left _ _ (mul_ne_zero four_ne_zero (pow_ne_zero 3 h))]

/-- **Low pressure** (spec `limits[0]`): `Y/(K₁ p/4) → 1` as `p → 0`. -/
theorem adair_low_pressure {K1 : ℝ} (K2 K3 K4 : ℝ) (hK1 : K1 ≠ 0) :
    Tendsto (fun p => adair p K1 K2 K3 K4 / (K1 * p / 4)) (𝓝[≠] 0) (𝓝 1) := by
  have hnum : ContinuousAt (fun p : ℝ => 1 + 2 * K2 * p + 3 * K2 * K3 * p ^ 2 +
      4 * K2 * K3 * K4 * p ^ 3) 0 := by fun_prop
  have hden : ContinuousAt (fun p : ℝ => 1 + K1 * p + K1 * K2 * p ^ 2 + K1 * K2 * K3 * p ^ 3 +
      K1 * K2 * K3 * K4 * p ^ 4) 0 := by fun_prop
  have hden0 : (1 + K1 * (0 : ℝ) + K1 * K2 * (0 : ℝ) ^ 2 + K1 * K2 * K3 * (0 : ℝ) ^ 3 +
      K1 * K2 * K3 * K4 * (0 : ℝ) ^ 4) ≠ 0 := by norm_num
  have hc : ContinuousAt (fun p : ℝ => (1 + 2 * K2 * p + 3 * K2 * K3 * p ^ 2 +
      4 * K2 * K3 * K4 * p ^ 3) / (1 + K1 * p + K1 * K2 * p ^ 2 + K1 * K2 * K3 * p ^ 3 +
      K1 * K2 * K3 * K4 * p ^ 4)) 0 := hnum.div hden hden0
  have ht : Tendsto (fun p : ℝ => (1 + 2 * K2 * p + 3 * K2 * K3 * p ^ 2 +
      4 * K2 * K3 * K4 * p ^ 3) / (1 + K1 * p + K1 * K2 * p ^ 2 + K1 * K2 * K3 * p ^ 3 +
      K1 * K2 * K3 * K4 * p ^ 4)) (𝓝 0) (𝓝 1) := by
    convert hc.tendsto using 2
    norm_num
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  have hev : ∀ᶠ p : ℝ in 𝓝[≠] 0, 1 + K1 * p + K1 * K2 * p ^ 2 + K1 * K2 * K3 * p ^ 3 +
      K1 * K2 * K3 * K4 * p ^ 4 ≠ 0 :=
    (hden.eventually_ne hden0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with p hp hp0
  have hp0' : p ≠ 0 := hp0
  unfold adair
  field_simp

/-! ## Monod–Wyman–Changeux -/

/-- MWC fractional saturation of a concerted tetramer (the spec's exact form). -/
def mwc (p KR L c : ℝ) : ℝ :=
  ((p / KR) * (1 + p / KR) ^ 3 + L * c * (p / KR) * (1 + c * p / KR) ^ 3) /
    ((1 + p / KR) ^ 4 + L * (1 + c * p / KR) ^ 4)

/-- Binding polynomial of the MWC tetramer in the reduced pressure `a = p/K_R`:
`Z(a) = (1 + a)⁴ + L (1 + c a)⁴` (relaxed plus tense states). -/
def bindingPolynomial (L c a : ℝ) : ℝ := (1 + a) ^ 4 + L * (1 + c * a) ^ 4

/-- `Z'(a) = 4 (1 + a)³ + 4 L c (1 + c a)³`. -/
theorem bindingPolynomial_hasDerivAt (L c a : ℝ) :
    HasDerivAt (bindingPolynomial L c) (4 * (1 + a) ^ 3 + 4 * L * c * (1 + c * a) ^ 3) a := by
  have h := (((hasDerivAt_id' a).const_add 1).pow 4).add
    (((((hasDerivAt_id' a).const_mul c).const_add 1).pow 4).const_mul L)
  refine h.congr_deriv ?_
  norm_num
  ring

/-- **Saturation from the binding polynomial.** The MWC saturation is the mean occupancy
`a Z'(a)/(4 Z(a))` at `a = p/K_R`. -/
theorem mwc_eq_binding_polynomial (p KR L c : ℝ) :
    mwc p KR L c = (p / KR) * (4 * (1 + p / KR) ^ 3 + 4 * L * c * (1 + c * (p / KR)) ^ 3) /
      (4 * bindingPolynomial L c (p / KR)) := by
  unfold mwc bindingPolynomial
  have h : (p / KR) * (4 * (1 + p / KR) ^ 3 + 4 * L * c * (1 + c * (p / KR)) ^ 3) =
      4 * ((p / KR) * (1 + p / KR) ^ 3 + L * c * (p / KR) * (1 + c * (p / KR)) ^ 3) := by ring
  rw [h, mul_div_mul_left _ _ four_ne_zero, mul_div_assoc c p KR]

/-- **No tense state** (spec `limits[0]`, exact at `L = 0`): `Y = p/(p + K_R)`. -/
theorem mwc_relaxed {p KR : ℝ} (c : ℝ) (hKR : 0 < KR) (hp : 0 ≤ p) :
    mwc p KR 0 c = p / (p + KR) := by
  unfold mwc
  have h1 : (0 : ℝ) < 1 + p / KR := by positivity
  rw [zero_mul, zero_mul, zero_mul, add_zero, zero_mul, add_zero]
  have h2 : (1 + p / KR) ^ 4 = (1 + p / KR) ^ 3 * (1 + p / KR) := by ring
  rw [h2, mul_comm (p / KR), mul_div_mul_left _ _ (pow_ne_zero 3 h1.ne')]
  field_simp
  ring

/-- **Tense state locked** (spec `limits[1]`): `Y → c p/(K_R + c p)` as `L → ∞`. -/
theorem mwc_tense {p KR c : ℝ} (hKR : 0 < KR) (hp : 0 ≤ p) (hc : 0 ≤ c) :
    Tendsto (fun L => mwc p KR L c) atTop (𝓝 (c * p / (KR + c * p))) := by
  have hD : (0 : ℝ) < (1 + c * p / KR) ^ 4 := by positivity
  have h1 := (tendsto_mul_div_mul_add_atTop hD ((1 + p / KR) ^ 4)).const_mul
    (c * (p / KR) * (1 + c * p / KR) ^ 3 / (1 + c * p / KR) ^ 4)
  have h2 := tendsto_const_div_mul_add_atTop hD ((1 + p / KR) ^ 4)
    ((p / KR) * (1 + p / KR) ^ 3)
  have h := h1.add h2
  have hval : c * (p / KR) * (1 + c * p / KR) ^ 3 / (1 + c * p / KR) ^ 4 * 1 + 0 =
      c * p / (KR + c * p) := by
    have h3 : (0 : ℝ) < 1 + c * p / KR := by positivity
    have h4 : (0 : ℝ) < KR + c * p := by positivity
    rw [mul_one, add_zero]
    field_simp
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with L hL
  unfold mwc
  have hpos : (0 : ℝ) < (1 + c * p / KR) ^ 4 * L + (1 + p / KR) ^ 4 := by positivity
  have hpos' : (0 : ℝ) < (1 + p / KR) ^ 4 + L * (1 + c * p / KR) ^ 4 := by positivity
  have hA : c * (p / KR) * (1 + c * p / KR) ^ 3 / (1 + c * p / KR) ^ 4 *
      ((1 + c * p / KR) ^ 4 * L / ((1 + c * p / KR) ^ 4 * L + (1 + p / KR) ^ 4)) =
      c * (p / KR) * (1 + c * p / KR) ^ 3 * L /
        ((1 + c * p / KR) ^ 4 * L + (1 + p / KR) ^ 4) := by
    field_simp
  rw [hA, ← add_div, div_eq_div_iff hpos.ne' hpos'.ne']
  ring

/-! ## Morrison tight-binding inhibition -/

/-- Morrison fractional activity (the spec's exact form),
`v/v₀ = 1 − 2 I_t/((E_t + I_t + K) + √((E_t + I_t + K)² − 4 E_t I_t))`. -/
def morrison (Et It K : ℝ) : ℝ :=
  1 - 2 * It / ((Et + It + K) + √((Et + It + K) ^ 2 - 4 * Et * It))

/-- **Activity is the free-enzyme fraction.** `v/v₀ = 1 − θ`, with `θ` the bound fraction of
enzyme from the exact 1:1 binding quadratic. -/
theorem morrison_eq {Et It K : ℝ} (hE : 0 < Et) (hI : 0 ≤ It) (hK : 0 ≤ K) :
    morrison Et It K = 1 - boundFraction Et It K := by
  unfold morrison boundFraction
  have hr := Real.sq_sqrt (disc_nonneg hE.le hI hK)
  have hr0 := Real.sqrt_nonneg ((Et + It + K) ^ 2 - 4 * Et * It)
  have hpos : 0 < Et + It + K + √((Et + It + K) ^ 2 - 4 * Et * It) := by linarith
  congr 1
  rw [div_eq_div_iff hpos.ne' (by positivity)]
  linear_combination hr

/-- **Mass action.** With free enzyme `e = (v/v₀) E_t`, complex `E_t − e` and free inhibitor
`I_t − (E_t − e)`, the closed form satisfies `[E][I] = K [EI]`. -/
theorem morrison_massAction {Et It K : ℝ} (hE : 0 < Et) (hI : 0 ≤ It) (hK : 0 ≤ K) :
    morrison Et It K * Et * (It - (Et - morrison Et It K * Et)) =
      K * (Et - morrison Et It K * Et) := by
  have h := boundFraction_massAction hE hI hK
  rw [morrison_eq hE hI hK]
  linear_combination h

/-- The fractional activity lies between 0 and 1. -/
theorem morrison_mem {Et It K : ℝ} (hE : 0 < Et) (hI : 0 ≤ It) (hK : 0 ≤ K) :
    0 ≤ morrison Et It K ∧ morrison Et It K ≤ 1 := by
  obtain ⟨h0, h1, -⟩ := boundFraction_bounds hE hI hK
  rw [morrison_eq hE hI hK]
  have hθ0 : 0 ≤ boundFraction Et It K := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have hθ1 : boundFraction Et It K ≤ 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **Stoichiometric titration** (spec `limits[1]`, exact at `K = 0` with `I_t ≤ E_t`):
`v/v₀ = 1 − I_t/E_t`. -/
theorem morrison_stoichiometric {Et It : ℝ} (hE : 0 < Et) (hI : 0 ≤ It) (hIE : It ≤ Et) :
    morrison Et It 0 = 1 - It / Et := by
  rw [morrison_eq hE hI le_rfl, boundFraction_tight hE hIE]

/-! ## Tumour control probability -/

/-- Poisson-model tumour control probability (the spec's exact form),
`TCP = (1 − e^{−n(αd + βd²)})^N`. -/
def tcp (N α β d n : ℝ) : ℝ := (1 - exp (-n * (α * d + β * d ^ 2))) ^ N

/-- **Lower bound** (the spec's high-dose form): `1 − N s ≤ TCP` with
`s = e^{−n(αd + βd²)}` the surviving fraction per cell. -/
theorem tcp_lower {N α β d n : ℝ} (hN : 1 ≤ N) (hE : 0 ≤ n * (α * d + β * d ^ 2)) :
    1 - N * exp (-n * (α * d + β * d ^ 2)) ≤ tcp N α β d n := by
  unfold tcp
  have hs : exp (-n * (α * d + β * d ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have h := one_add_mul_self_le_rpow_one_add (s := -exp (-n * (α * d + β * d ^ 2)))
    (by linarith) hN
  have e1 : 1 + N * -exp (-n * (α * d + β * d ^ 2)) =
      1 - N * exp (-n * (α * d + β * d ^ 2)) := by ring
  have e2 : 1 + -exp (-n * (α * d + β * d ^ 2)) = 1 - exp (-n * (α * d + β * d ^ 2)) := by ring
  rwa [e1, e2] at h

/-- **Upper bound** (the spec's Poisson form): `TCP ≤ e^{−N s}`. -/
theorem tcp_upper {N α β d n : ℝ} (hN : 0 ≤ N) (hE : 0 < n * (α * d + β * d ^ 2)) :
    tcp N α β d n ≤ exp (-N * exp (-n * (α * d + β * d ^ 2))) := by
  unfold tcp
  have hs : exp (-n * (α * d + β * d ^ 2)) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -n * (α * d + β * d ^ 2) < 0 by linarith)
    rwa [exp_zero] at h
  have hb : 0 < 1 - exp (-n * (α * d + β * d ^ 2)) := by linarith
  rw [Real.rpow_def_of_pos hb, Real.exp_le_exp]
  have hlog := Real.log_le_sub_one_of_pos hb
  nlinarith

end Stoodfast.Fields.Biophysics.Binding

#print axioms Stoodfast.Fields.Biophysics.Binding.adair_of_stepwise
#print axioms Stoodfast.Fields.Biophysics.Binding.adair_identical_sites
#print axioms Stoodfast.Fields.Biophysics.Binding.adair_low_pressure
#print axioms Stoodfast.Fields.Biophysics.Binding.mwc_eq_binding_polynomial
#print axioms Stoodfast.Fields.Biophysics.Binding.mwc_relaxed
#print axioms Stoodfast.Fields.Biophysics.Binding.mwc_tense
#print axioms Stoodfast.Fields.Biophysics.Binding.morrison_massAction
#print axioms Stoodfast.Fields.Biophysics.Binding.morrison_stoichiometric
#print axioms Stoodfast.Fields.Biophysics.Binding.tcp_lower
#print axioms Stoodfast.Fields.Biophysics.Binding.tcp_upper
