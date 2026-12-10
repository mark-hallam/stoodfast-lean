/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.PhononIntegrals

/-!
# Materials · Debye heat capacity (through the physics layer)

Debye (1912) replaced Einstein's single frequency by a continuum of sound-wave modes with
density of states `g(ω) = 9 N_A ω²/ω_D³` up to a cut-off `ω_D` (per mole: `3 N_A` modes in
all). Each mode is a canonical harmonic oscillator (`Oscillator.lean`). The molar energy is
`U(T) = ∫₀^{ω_D} g(ω) U_osc(ħω, T) dω` and

  `C_V = dU/dT = 9R (T/Θ)³ ∫₀^{Θ/T} t⁴ eᵗ/(eᵗ − 1)² dt`,  `Θ = ħω_D/k`, `R = N_A k`.

## Main results

No `sorry`, no new axioms.

* `integral_dos`: the density of states counts `3 N_A` modes.
* `hasDerivAt_molarEnergy`, `heatCapacity_eq`: differentiating under the integral sign
  (dominated convergence, justified: the one-mode heat capacity is at most `k`) and
  substituting `t = ħω/(kT)` gives the `materials/debye-heat-capacity` spec expression exactly.
* `dulong_petit`: `C_V → 3R` as `T → ∞` (spec limit 1).
* `debye_T3`: `C_V ÷ ((12π⁴/5) R (T/Θ)³) → 1` as `T → 0⁺` (spec limit 2), using
  `∫₀^∞ t⁴ eᵗ/(eᵗ−1)² dt = 4π⁴/15` (`PhononIntegrals.integral_kernel_four`, from Mathlib's
  `ζ(4) = π⁴/90`).

## Assumptions

As definitions: the Debye density of states `9 N_A ω²/ω_D³` on `[0, ω_D]` (cited
model: linear dispersion with one sound speed for all three branches, cut off so that there
are `3 N_A` modes); independent canonical oscillators; `C_V = dU/dT` at fixed volume.

## Not proved

The Debye density of states from a lattice model; that a real crystal follows
it (real phonon spectra are not Debye-like at high frequency).

## References

P. Debye, *Ann. Phys.* 39, 789 (1912); C. Kittel, *Introduction to Solid State
Physics*, 8th ed. (2005), ch. 5 (Debye model for density of states; Debye T³ law) — equation
numbers to check; N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (1976), ch. 23.
-/

noncomputable section

namespace Stoodfast.Materials.Debye

open Real Filter Topology Set MeasureTheory Interval Stoodfast.Physics.StatMech
  Stoodfast.Physics.StatMech.Oscillator Stoodfast.Physics.StatMech.PhononIntegrals

/-- Debye density of states per mole, `g(ω) = 9 N_A ω²/ω_D³` (used on `[0, ω_D]`). -/
def dos (NA ωD ω : ℝ) : ℝ := 9 * NA * ω ^ 2 / ωD ^ 3

/-- Molar energy of the Debye solid: `U(T) = ∫₀^{ω_D} g(ω) U_osc(ħω; β = 1/(kT)) dω`, with
`U_osc` the canonical mean energy of `Canonical.lean`. -/
def molarEnergy (NA k hbar ωD T : ℝ) : ℝ :=
  ∫ ω in (0 : ℝ)..ωD, dos NA ωD ω * meanEnergy (level (hbar * ω)) (1 / (k * T))

/-- Molar heat capacity at constant volume, `C_V = dU/dT`. -/
def heatCapacity (NA k hbar ωD T : ℝ) : ℝ := deriv (molarEnergy NA k hbar ωD) T

/-- The spec's expression `9R (T/Θ)³ ∫₀^{Θ/T} t⁴ eᵗ/(eᵗ−1)² dt`. -/
def debyeCv (R Theta T : ℝ) : ℝ :=
  9 * R * (T / Theta) ^ 3 * ∫ t in (0 : ℝ)..Theta / T, t ^ 4 * exp t / (exp t - 1) ^ 2

/-- The density of states counts `3 N_A` modes. -/
theorem integral_dos {NA ωD : ℝ} (hω : ωD ≠ 0) : ∫ ω in (0 : ℝ)..ωD, dos NA ωD ω = 3 * NA := by
  simp only [dos, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  ring

/-- Closed form of the integrand for `ω > 0`, `T > 0`. -/
def closedF (NA k hbar ωD T ω : ℝ) : ℝ :=
  dos NA ωD ω * (hbar * ω * (1 / 2 + 1 / (exp (1 / (k * T) * (hbar * ω)) - 1)))

/-- For `k, T, ħ, ω > 0` the integrand `g(ω) U_osc(ħω; 1/(kT))` equals its closed form
`closedF`. -/
lemma F_eq_closed {NA k hbar ωD T ω : ℝ} (hk : 0 < k) (hT : 0 < T) (hh : 0 < hbar)
    (hω : 0 < ω) :
    dos NA ωD ω * meanEnergy (level (hbar * ω)) (1 / (k * T)) = closedF NA k hbar ωD T ω := by
  rw [meanEnergy_eq (by positivity) (by positivity), closedF, planckOcc]

/-- `x/(eˣ − 1) ≤ 1` for `x > 0`. -/
lemma mul_planckOcc_le {x : ℝ} (hx : 0 < x) : x * (1 / (exp x - 1)) ≤ 1 := by
  have h := add_one_le_exp x
  have hpos : 0 < exp x - 1 := exp_sub_one_pos hx
  rw [mul_one_div, div_le_one hpos]; linarith

/-- Differentiation under the integral sign: `dU/dT = ∫₀^{ω_D} g(ω) k E(ħω/(kT)) dω`, with
`E(x) = x² eˣ/(eˣ − 1)²` the Einstein function `einsteinFn`. -/
theorem hasDerivAt_molarEnergy {NA k hbar ωD T : ℝ} (hNA : 0 ≤ NA) (hk : 0 < k) (hT : 0 < T)
    (hh : 0 < hbar) (hωD : 0 < ωD) :
    HasDerivAt (molarEnergy NA k hbar ωD)
      (∫ ω in (0 : ℝ)..ωD, dos NA ωD ω * (k * einsteinFn (hbar * ω / (k * T)))) T := by
  have hdos : ∀ ω, 0 ≤ dos NA ωD ω := fun ω => by unfold dos; positivity
  have hIoc : Ι (0 : ℝ) ωD = Ioc 0 ωD := uIoc_of_le hωD.le
  have hmeasC : ∀ T', Measurable (closedF NA k hbar ωD T') := fun T' => by
    unfold closedF dos; fun_prop
  -- the integrand agrees a.e. on `Ι 0 ω_D` with its closed form
  have hae : ∀ T', 0 < T' → (fun ω => dos NA ωD ω * meanEnergy (level (hbar * ω)) (1 / (k * T')))
      =ᵐ[volume.restrict (Ι 0 ωD)] closedF NA k hbar ωD T' := by
    intro T' hT'
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with ω hω
    rw [hIoc] at hω
    exact F_eq_closed hk hT' hh hω.1
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := ωD) (x₀ := T)
    (F := fun T' ω => dos NA ωD ω * meanEnergy (level (hbar * ω)) (1 / (k * T')))
    (F' := fun T' ω => dos NA ωD ω * (k * einsteinFn (hbar * ω / (k * T'))))
    (bound := fun ω => dos NA ωD ω * k) (s := Ioi (T / 2)) (Ioi_mem_nhds (by linarith))
    (by
      filter_upwards [Ioi_mem_nhds hT] with T' hT'
      exact ((hmeasC T').aestronglyMeasurable).congr (hae T' hT').symm)
    (by
      have hg : IntervalIntegrable (fun ω => dos NA ωD ω * (hbar * ω / 2 + k * T)) volume 0 ωD :=
        (by unfold dos; fun_prop :
          Continuous fun ω => dos NA ωD ω * (hbar * ω / 2 + k * T)).intervalIntegrable _ _
      refine hg.mono_fun' (((hmeasC T).aestronglyMeasurable).congr (hae T hT).symm) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with ω hω
      rw [hIoc] at hω
      rw [F_eq_closed hk hT hh hω.1, closedF, Real.norm_eq_abs]
      have hx : 0 < 1 / (k * T) * (hbar * ω) := by have := hω.1; positivity
      have h1 := mul_planckOcc_le hx
      have h2 : 0 < exp (1 / (k * T) * (hbar * ω)) - 1 := exp_sub_one_pos hx
      have hpos : 0 ≤ hbar * ω * (1 / 2 + 1 / (exp (1 / (k * T) * (hbar * ω)) - 1)) := by
        have := hω.1; positivity
      rw [abs_of_nonneg (mul_nonneg (hdos ω) hpos)]
      refine mul_le_mul_of_nonneg_left ?_ (hdos ω)
      have hkT : 0 < k * T := by positivity
      have : hbar * ω * (1 / (exp (1 / (k * T) * (hbar * ω)) - 1)) =
          k * T * (1 / (k * T) * (hbar * ω) * (1 / (exp (1 / (k * T) * (hbar * ω)) - 1))) := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 hkT.le])
    (by
      have : Measurable fun ω => dos NA ωD ω * (k * einsteinFn (hbar * ω / (k * T))) := by
        unfold dos einsteinFn; fun_prop
      exact this.aestronglyMeasurable)
    (by
      refine Eventually.of_forall fun ω _ T' _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hdos ω)
        (mul_nonneg hk.le (einsteinFn_nonneg _)))]
      refine mul_le_mul_of_nonneg_left ?_ (hdos ω)
      exact mul_le_of_le_one_right hk.le (einsteinFn_le_one _))
    ((by unfold dos; fun_prop : Continuous fun ω => dos NA ωD ω * k).intervalIntegrable _ _)
    (by
      refine Eventually.of_forall fun ω hω T' hT' => ?_
      rw [hIoc] at hω
      have hT'0 : 0 < T' := by have : T / 2 < T' := hT'; linarith
      exact (hasDerivAt_meanEnergy_T (by have := hω.1; positivity) hk hT'0).const_mul _)
  exact key.2

/-- **Debye heat capacity, derived** (`materials/debye-heat-capacity`, exact):
`C_V = 9R (T/Θ)³ ∫₀^{Θ/T} t⁴ eᵗ/(eᵗ−1)² dt` with `R = N_A k`, `Θ = ħω_D/k`. -/
theorem heatCapacity_eq {NA k hbar ωD T : ℝ} (hNA : 0 ≤ NA) (hk : 0 < k) (hT : 0 < T)
    (hh : 0 < hbar) (hωD : 0 < ωD) :
    heatCapacity NA k hbar ωD T = debyeCv (NA * k) (hbar * ωD / k) T := by
  rw [heatCapacity, (hasDerivAt_molarEnergy hNA hk hT hh hωD).deriv]
  set c := hbar / (k * T) with hc
  have hc0 : 0 < c := by positivity
  have hpt : ∀ ω, dos NA ωD ω * (k * einsteinFn (hbar * ω / (k * T))) =
      9 * NA * k / (ωD ^ 3 * c ^ 2) * kernel 4 (c * ω) := by
    intro ω
    have : hbar * ω / (k * T) = c * ω := by rw [hc]; ring
    rw [this, show (4 : ℕ) = 2 + 2 from rfl, kernel_eq, dos]
    field_simp
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hc0.ne',
    mul_zero, smul_eq_mul, debyeCv]
  have harg : c * ωD = hbar * ωD / k / T := by rw [hc]; field_simp
  rw [harg]
  simp only [kernel]
  have hω0 := hωD.ne'
  have hh0 := hh.ne'
  rw [hc]
  field_simp

/-- **Dulong–Petit**: `9R (T/Θ)³ ∫₀^{Θ/T} t⁴eᵗ/(eᵗ−1)² dt → 3R` as `T → ∞`. -/
theorem dulong_petit (R : ℝ) {Theta : ℝ} (hΘ : 0 < Theta) :
    Tendsto (fun T => debyeCv R Theta T) atTop (𝓝 (3 * R)) := by
  have hσ : Tendsto (fun T : ℝ => Theta / T) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with T hT using div_pos hΘ hT
  have h := ((tendsto_integral_kernel_zero 2).comp hσ).const_mul (3 * R)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp, debyeCv, kernel]
  have hT0 := hT.ne'
  have hΘ0 := hΘ.ne'
  push_cast
  field_simp
  ring

/-- **Debye T³ law**: `C_V ÷ ((12π⁴/5) R (T/Θ)³) → 1` as `T → 0⁺`. -/
theorem debye_T3 {R Theta : ℝ} (hR : R ≠ 0) (hΘ : 0 < Theta) :
    Tendsto (fun T => debyeCv R Theta T / (12 * π ^ 4 / 5 * R * (T / Theta) ^ 3)) (𝓝[>] 0)
      (𝓝 1) := by
  have hσ : Tendsto (fun T : ℝ => Theta / T) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop hΘ
    exact this.congr fun T => by rw [div_eq_mul_inv]
  have h := ((tendsto_integral_kernel_atTop 2).comp hσ).div_const (4 * π ^ 4 / 15)
  have h4 : ∫ t in Ioi (0 : ℝ), kernel (2 + 2) t = 4 * π ^ 4 / 15 := integral_kernel_four
  rw [h4, div_self (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hT
  simp only [Function.comp, debyeCv, kernel]
  have hΘ0 := hΘ.ne'
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

open Dim in
/-- `R (T/Θ)³ × (dimensionless integral)` has the dimension of `R`. -/
theorem dim_cv : molarEntropy * (Θ / Θ) ^ (3 : ℤ) = molarEntropy := by dim_eq

open Dim in
/-- `Θ = ħω_D/k` is a temperature. -/
theorem dim_Theta : SI.dim_h * frequency / SI.dim_k = Θ := by dim_eq

end Stoodfast.Materials.Debye

end

#print axioms Stoodfast.Materials.Debye.integral_dos
#print axioms Stoodfast.Materials.Debye.heatCapacity_eq
#print axioms Stoodfast.Materials.Debye.dulong_petit
#print axioms Stoodfast.Materials.Debye.debye_T3
