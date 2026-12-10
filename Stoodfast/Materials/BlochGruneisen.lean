/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.PhononIntegrals

/-!
# Materials · Bloch–Grüneisen resistivity: the two limits

The Bloch–Grüneisen formula for the phonon-limited resistivity of a metal is

  `ρ(T) = A (T/Θ)⁵ ∫₀^{Θ/T} t⁵ eᵗ/(eᵗ − 1)² dt`.

## Main results

No `sorry`, no new axioms.

* `high_temperature`: `ρ ÷ (A T/(4Θ)) → 1` as `T → ∞` (spec limit 1, linear in `T`), from
  `PhononIntegrals.tendsto_integral_kernel_zero`.
* `low_temperature`: `ρ ÷ (120 ζ(5) A (T/Θ)⁵) → 1` as `T → 0⁺` (spec limit 2, Bloch `T⁵`),
  from `∫₀^∞ t⁵ eᵗ/(eᵗ−1)² dt = 5! ζ(5)` (`PhononIntegrals.integral_kernel_five`, termwise
  integration of `eᵗ/(eᵗ−1)² = Σ n e^{−nt}`; `ζ` is Mathlib's `riemannZeta`).

## Assumptions

The formula itself, as the spec states it (with `A ≠ 0`, `Θ > 0`).

## Not proved

The derivation of the formula from the Boltzmann equation with electron–
phonon scattering (Bloch's variational argument and the Debye phonon model); that real
metals follow it.

## References

F. Bloch, *Z. Phys.* 59, 208 (1930); E. Grüneisen, *Ann. Phys.* 16, 530 (1933);
J. M. Ziman, *Electrons and Phonons* (1960), ch. 9 — equation numbers to check.
-/

noncomputable section

namespace Stoodfast.Materials.BlochGruneisen

open Real Filter Topology Set MeasureTheory Stoodfast.Physics.StatMech.PhononIntegrals

/-- The spec's expression `A (T/Θ)⁵ ∫₀^{Θ/T} t⁵ eᵗ/(eᵗ − 1)² dt`. -/
def resistivity (A Theta T : ℝ) : ℝ :=
  A * (T / Theta) ^ 5 * ∫ t in (0 : ℝ)..Theta / T, t ^ 5 * exp t / (exp t - 1) ^ 2

/-- **High temperature**: `ρ ÷ (A T/(4Θ)) → 1` as `T → ∞`. -/
theorem high_temperature {A Theta : ℝ} (hA : A ≠ 0) (hΘ : 0 < Theta) :
    Tendsto (fun T => resistivity A Theta T / (A * T / (4 * Theta))) atTop (𝓝 1) := by
  have hσ : Tendsto (fun T : ℝ => Theta / T) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with T hT using div_pos hΘ hT
  refine ((tendsto_integral_kernel_zero 3).comp hσ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp, resistivity, kernel]
  have hT0 := hT.ne'
  have hΘ0 := hΘ.ne'
  push_cast
  field_simp
  ring

/-- **Low temperature (Bloch `T⁵`)**: `ρ ÷ (120 ζ(5) A (T/Θ)⁵) → 1` as `T → 0⁺`. -/
theorem low_temperature {A Theta : ℝ} (hA : A ≠ 0) (hΘ : 0 < Theta) :
    Tendsto (fun T => resistivity A Theta T / (120 * (riemannZeta 5).re * A * (T / Theta) ^ 5))
      (𝓝[>] 0) (𝓝 1) := by
  have hσ : Tendsto (fun T : ℝ => Theta / T) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop hΘ
    exact this.congr fun T => by rw [div_eq_mul_inv]
  have h5 : ∫ t in Ioi (0 : ℝ), kernel (3 + 2) t = 120 * (riemannZeta 5).re :=
    integral_kernel_five
  have hz : 0 < 120 * (riemannZeta 5).re := by
    rw [← h5]
    -- the integral of a positive integrand is positive
    have hpos : 0 < ∫ t in Ioi (0 : ℝ), kernel (3 + 2) t := by
      rw [integral_kernel_Ioi 5 (by norm_num)]
      have hs := (Real.summable_one_div_nat_pow (p := 5)).2 (by norm_num)
      have : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ 5 :=
        hs.tsum_pos (fun n => by positivity) 1 (by norm_num)
      positivity
    exact hpos
  have h := ((tendsto_integral_kernel_atTop 3).comp hσ).div_const (120 * (riemannZeta 5).re)
  rw [h5, div_self hz.ne'] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hT
  simp only [Function.comp, resistivity, kernel]
  have hΘ0 := hΘ.ne'
  have hz0 := hz.ne'
  field_simp

end Stoodfast.Materials.BlochGruneisen

end

#print axioms Stoodfast.Materials.BlochGruneisen.high_temperature
#print axioms Stoodfast.Materials.BlochGruneisen.low_temperature
