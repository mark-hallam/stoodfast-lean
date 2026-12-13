/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Fields.Chemistry.Asymptotics

/-!
# Fields · biophysics · steady profiles in tissue and the worm-like chain

The Krogh-cylinder oxygen profile and the steady Pennes bioheat profile are proved to solve
their boundary-value problems; the Kratky–Porod mean-square end-to-end distance is proved to
have its rod and coil limits.

## Main results

* `krogh_hasDerivAt`, `krogh_flux_hasDerivAt`, `krogh_equation`: the Krogh–Erlang profile
  satisfies `K (1/r) d/dr (r dP/dr) = M`; `krogh_wall`: `P(R_c) = P_c`;
  `kroghGradient_edge`: `dP/dr = 0` at `r = R_t`; `krogh_edge`: the value at `r = R_t`.
* `pennesProfile_hasDerivAt`, `pennesGradient_hasDerivAt`, `pennes_equation`: the Pennes
  profile satisfies `k T'' = w_b c_b (T − T_a) − q_m`; `pennes_skin`, `pennes_core`:
  `T(0) = T_s`, `T(L) = T_c`.
* `kratkyPorod_coil`: `⟨R²⟩/(2PL) → 1` as `L → ∞`; `kratkyPorod_rod`: `⟨R²⟩/L² → 1` as
  `L → 0`.

## Assumptions

Krogh: steady radial diffusion with zero-order consumption, fixed wall pressure, no flux at
the cylinder edge. Pennes: steady one-dimensional conduction with perfusion and uniform
metabolic heating between two fixed temperatures. Kratky–Porod: the worm-like-chain formula
is taken as the definition.

## Not proved

Uniqueness of the two boundary-value solutions; Michaelis–Menten consumption; the
worm-like-chain statistics behind the Kratky–Porod formula; the Pennes limiting forms.
-/

noncomputable section

namespace Stoodfast.Fields.Biophysics.Profiles

open Real Filter Topology Stoodfast.Fields.Chemistry.Asymptotics

/-! ## Krogh cylinder -/

/-- Krogh–Erlang oxygen partial pressure at radius `r` (the spec's exact form),
`P = P_c + M/(4K) (r² − R_c²) − M R_t²/(2K) ln(r/R_c)`. -/
def krogh (Pc M K Rc Rt r : ℝ) : ℝ :=
  Pc + M / (4 * K) * (r ^ 2 - Rc ^ 2) - M * Rt ^ 2 / (2 * K) * log (r / Rc)

/-- Radial gradient of the Krogh profile, `dP/dr = M r/(2K) − M R_t²/(2K r)`. -/
def kroghGradient (M K Rt r : ℝ) : ℝ := M * r / (2 * K) - M * Rt ^ 2 / (2 * K * r)

/-- The gradient of the Krogh profile. -/
theorem krogh_hasDerivAt (Pc M K Rt : ℝ) {Rc r : ℝ} (hRc : 0 < Rc) (hr : 0 < r) :
    HasDerivAt (krogh Pc M K Rc Rt) (kroghGradient M K Rt r) r := by
  have h := (((((hasDerivAt_id' r).pow 2).sub_const (Rc ^ 2)).const_mul (M / (4 * K))).const_add
    Pc).sub ((((hasDerivAt_id' r).div_const Rc).log (div_ne_zero hr.ne' hRc.ne')).const_mul
    (M * Rt ^ 2 / (2 * K)))
  refine h.congr_deriv ?_
  unfold kroghGradient
  norm_num
  field_simp
  ring

/-- The radial flux function `r dP/dr` has derivative `M r/K`. -/
theorem krogh_flux_hasDerivAt (M K Rt : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun ρ => ρ * kroghGradient M K Rt ρ) (M * r / K) r := by
  have h := (((hasDerivAt_id' r).pow 2).const_mul (M / (2 * K))).sub_const (M * Rt ^ 2 / (2 * K))
  have hev : (fun ρ : ℝ => ρ * kroghGradient M K Rt ρ) =ᶠ[𝓝 r]
      fun ρ => M / (2 * K) * ρ ^ 2 - M * Rt ^ 2 / (2 * K) := by
    filter_upwards [eventually_gt_nhds hr] with ρ hρ
    unfold kroghGradient
    field_simp
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  norm_num
  ring

/-- **The steady diffusion equation with zero-order consumption.**
`K · (1/r) · d/dr (r dP/dr) = M`. -/
theorem krogh_equation {M K r : ℝ} (hK : K ≠ 0) (hr : r ≠ 0) : K * (1 / r) * (M * r / K) = M := by
  field_simp

/-- At the capillary wall the profile takes the capillary value: `P(R_c) = P_c`. -/
theorem krogh_wall (Pc M K Rt : ℝ) {Rc : ℝ} (hRc : Rc ≠ 0) : krogh Pc M K Rc Rt Rc = Pc := by
  unfold krogh
  rw [div_self hRc, log_one]
  ring

/-- No flux at the edge of the tissue cylinder: `dP/dr = 0` at `r = R_t`. -/
theorem kroghGradient_edge (M K Rt : ℝ) : kroghGradient M K Rt Rt = 0 := by
  unfold kroghGradient
  by_cases hK : K = 0
  · simp [hK]
  · field_simp
    ring

/-- **The lethal corner.** At `r = R_t` the pressure is
`P_c − M R_t²/(4K) (2 ln(R_t/R_c) − 1) − M R_c²/(4K)`; the last term is what the spec's
thin-capillary form (`limits[1]`) drops. -/
theorem krogh_edge (Pc M K Rc Rt : ℝ) :
    krogh Pc M K Rc Rt Rt =
      Pc - M * Rt ^ 2 / (4 * K) * (2 * log (Rt / Rc) - 1) - M * Rc ^ 2 / (4 * K) := by
  unfold krogh
  ring

/-- **No consumption** (spec `limits[0]`, exact at `M = 0`): `P = P_c` everywhere. -/
theorem krogh_no_consumption (Pc K Rc Rt r : ℝ) : krogh Pc 0 K Rc Rt r = Pc := by
  unfold krogh
  simp

/-! ## Pennes bioheat equation -/

/-- Steady profile `T_a + q + (A sinh((L − x) m) + B sinh(x m))/sinh(L m)` with
`A = T_s − T_a − q`, `B = T_c − T_a − q`, for a general offset `q` and inverse length `m`. -/
def pennesProfile (Ta q m L Ts Tc x : ℝ) : ℝ :=
  Ta + q + ((Ts - Ta - q) * sinh ((L - x) * m) + (Tc - Ta - q) * sinh (x * m)) / sinh (L * m)

/-- Gradient of the steady profile. -/
def pennesGradient (Ta q m L Ts Tc x : ℝ) : ℝ :=
  ((Ts - Ta - q) * (-m * cosh ((L - x) * m)) + (Tc - Ta - q) * (m * cosh (x * m))) /
    sinh (L * m)

/-- Pennes tissue temperature (the spec's exact form): the steady profile with
`q = q_m/(w_b c_b)` and `m = √(w_b c_b/k)`. -/
def pennes (x L k wb cb qm Ta Ts Tc : ℝ) : ℝ :=
  Ta + qm / (wb * cb) + ((Ts - Ta - qm / (wb * cb)) * sinh ((L - x) * √(wb * cb / k)) +
    (Tc - Ta - qm / (wb * cb)) * sinh (x * √(wb * cb / k))) / sinh (L * √(wb * cb / k))

/-- The spec's expression is the steady profile at `q = q_m/(w_b c_b)`, `m = √(w_b c_b/k)`. -/
theorem pennes_eq (x L k wb cb qm Ta Ts Tc : ℝ) :
    pennes x L k wb cb qm Ta Ts Tc =
      pennesProfile Ta (qm / (wb * cb)) (√(wb * cb / k)) L Ts Tc x := rfl

/-- First derivative of the steady profile. -/
theorem pennesProfile_hasDerivAt (Ta q m L Ts Tc x : ℝ) :
    HasDerivAt (pennesProfile Ta q m L Ts Tc) (pennesGradient Ta q m L Ts Tc x) x := by
  have hA := ((((hasDerivAt_id' x).const_sub L).mul_const m).sinh).const_mul (Ts - Ta - q)
  have hB := (((hasDerivAt_id' x).mul_const m).sinh).const_mul (Tc - Ta - q)
  have h := ((hA.add hB).div_const (sinh (L * m))).const_add (Ta + q)
  refine h.congr_deriv ?_
  unfold pennesGradient
  ring

/-- Second derivative of the steady profile: `T'' = m² (T − T_a − q)`. -/
theorem pennesGradient_hasDerivAt (Ta q m L Ts Tc x : ℝ) :
    HasDerivAt (pennesGradient Ta q m L Ts Tc)
      (m ^ 2 * (pennesProfile Ta q m L Ts Tc x - Ta - q)) x := by
  have hA := (((((hasDerivAt_id' x).const_sub L).mul_const m).cosh).const_mul (-m)).const_mul
    (Ts - Ta - q)
  have hB := ((((hasDerivAt_id' x).mul_const m).cosh).const_mul m).const_mul (Tc - Ta - q)
  have h := (hA.add hB).div_const (sinh (L * m))
  refine h.congr_deriv ?_
  unfold pennesProfile
  ring

/-- **The steady Pennes equation.** With `q = q_m/(w_b c_b)` and `m = √(w_b c_b/k)`, the
second derivative `T'' = m² (T − T_a − q)` gives `k T'' = w_b c_b (T − T_a) − q_m`:
conduction balances perfusion exchange with arterial blood and metabolic heating. -/
theorem pennes_equation {k wb cb : ℝ} (qm Ta T : ℝ) (hk : 0 < k) (hw : 0 < wb * cb) :
    k * (√(wb * cb / k) ^ 2 * (T - Ta - qm / (wb * cb))) = wb * cb * (T - Ta) - qm := by
  rw [Real.sq_sqrt (by positivity)]
  generalize wb * cb = w at hw
  field_simp

/-- At the skin surface the profile takes the skin temperature: `T(0) = T_s`. -/
theorem pennes_skin (Ta q Ts Tc : ℝ) {m L : ℝ} (h : sinh (L * m) ≠ 0) :
    pennesProfile Ta q m L Ts Tc 0 = Ts := by
  unfold pennesProfile
  rw [sub_zero, zero_mul, sinh_zero, mul_zero, add_zero, mul_div_assoc, div_self h]
  ring

/-- At the core boundary the profile takes the core temperature: `T(L) = T_c`. -/
theorem pennes_core (Ta q Ts Tc : ℝ) {m L : ℝ} (h : sinh (L * m) ≠ 0) :
    pennesProfile Ta q m L Ts Tc L = Tc := by
  unfold pennesProfile
  rw [sub_self, zero_mul, sinh_zero, mul_zero, zero_add, mul_div_assoc, div_self h]
  ring

/-! ## Kratky–Porod worm-like chain -/

/-- Mean-square end-to-end distance of a worm-like chain (the spec's exact form),
`⟨R²⟩ = 2 P L (1 − (P/L)(1 − e^{−L/P}))`. -/
def kratkyPorod (L P : ℝ) : ℝ := 2 * P * L * (1 - (P / L) * (1 - exp (-L / P)))

/-- **Random coil** (spec `limits[1]`): `⟨R²⟩/(2 P L) → 1` as `L → ∞`. -/
theorem kratkyPorod_coil {P : ℝ} (hP : 0 < P) :
    Tendsto (fun L => kratkyPorod L P / (2 * P * L)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun L : ℝ => P / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun L : ℝ => exp (-(L / P))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hP)
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (h1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h2))
  have hval : (1 : ℝ) - 0 * (1 - 0) = 1 := by ring
  rw [hval] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  unfold kratkyPorod
  rw [neg_div, mul_div_cancel_left₀ _ (by positivity)]

/-- **Rigid rod** (spec `limits[0]`): `⟨R²⟩/L² → 1` as `L → 0`. -/
theorem kratkyPorod_rod {P : ℝ} (hP : 0 < P) :
    Tendsto (fun L => kratkyPorod L P / L ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  have hx : Tendsto (fun L : ℝ => L / P) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun L : ℝ => L / P) (𝓝 0) (𝓝 0) := by
        have := (continuous_id.div_const P).tendsto (0 : ℝ)
        simpa using this
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with L hL
      exact div_ne_zero hL hP.ne'
  have h := (tendsto_exp_neg_second_order.comp hx).const_mul 2
  have hval : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hL' : L ≠ 0 := hL
  unfold kratkyPorod
  simp only [Function.comp_apply]
  rw [neg_div]
  field_simp
  ring

end Stoodfast.Fields.Biophysics.Profiles

#print axioms Stoodfast.Fields.Biophysics.Profiles.krogh_hasDerivAt
#print axioms Stoodfast.Fields.Biophysics.Profiles.krogh_flux_hasDerivAt
#print axioms Stoodfast.Fields.Biophysics.Profiles.pennesProfile_hasDerivAt
#print axioms Stoodfast.Fields.Biophysics.Profiles.pennesGradient_hasDerivAt
#print axioms Stoodfast.Fields.Biophysics.Profiles.pennes_equation
#print axioms Stoodfast.Fields.Biophysics.Profiles.kratkyPorod_coil
#print axioms Stoodfast.Fields.Biophysics.Profiles.kratkyPorod_rod
