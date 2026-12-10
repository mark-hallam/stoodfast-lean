/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · the relativistic Doppler shift

**Formula (cited definition).** A source of rest frequency `f₀` moving at speed `β c`, seen at
angle `θ` (in the observer's frame) to its velocity, is received at

  `f = f₀ √(1 − β²)/(1 − β cos θ)`

(A. Einstein, *Ann. Phys.* 17, 891 (1905), §7; confirmed by H. E. Ives and G. R. Stilwell,
*J. Opt. Soc. Am.* 28, 215 (1938)). It is NOT derived here from the Lorentz transformation.

## Main results

No `sorry`, no new axioms.
* `hasDerivAt_ratio_zero`: `d/dβ [√(1 − β²)/(1 − β cos θ)] = cos θ` at `β = 0`.
* `doppler_low_speed`: hence `(f/f₀ − 1)/β → cos θ` as `β → 0`, i.e. the spec's first-order
  law `f ≈ f₀(1 + β cos θ)`.
* `doppler_head_on`: at `θ = 0`, `f / (2 f₀/√(1 − β²)) = (1 + β)/2` exactly.
* `doppler_ultrarelativistic`: so the ratio tends to 1 as `β → 1⁻` (the spec's
  ultrarelativistic head-on limit).
* `doppler_transverse`: at `θ = π/2`, `f = f₀ √(1 − β²)` (pure time dilation).

## Not proved

The derivation; aberration; media other than vacuum.
-/

noncomputable section

namespace Stoodfast.Fields.Optics.Doppler

open Real Filter Topology

/-- `f = f₀ √(1 − β²)/(1 − β cos θ)`. -/
def shifted (f0 β θ : ℝ) : ℝ := f0 * √(1 - β ^ 2) / (1 - β * cos θ)

/-- The ratio `f/f₀ = √(1 − β²)/(1 − β cos θ)` has derivative `cos θ` in `β` at `β = 0`. -/
theorem hasDerivAt_ratio_zero (θ : ℝ) :
    HasDerivAt (fun β => √(1 - β ^ 2) / (1 - β * cos θ)) (cos θ) 0 := by
  have hn : HasDerivAt (fun β : ℝ => √(1 - β ^ 2)) 0 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).sqrt (by norm_num)
    simpa using h
  have hd : HasDerivAt (fun β : ℝ => 1 - β * cos θ) (-cos θ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (cos θ)).const_sub 1
  have := hn.div hd (by simp)
  convert this using 1
  simp

/-- Low speed (spec `limits[0]`): `(f/f₀ − 1)/β → cos θ` as `β → 0`. -/
theorem doppler_low_speed {f0 : ℝ} (hf : f0 ≠ 0) (θ : ℝ) :
    Tendsto (fun β => (shifted f0 β θ / f0 - 1) / β) (𝓝[≠] 0) (𝓝 (cos θ)) := by
  refine (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_ratio_zero θ)).congr (fun β => ?_)
  rw [slope_def_field]
  simp only [shifted, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_one, zero_mul, div_one]
  congr 1
  field_simp

/-- Head-on (`θ = 0`): `f / (2 f₀/√(1 − β²)) = (1 + β)/2` for `−1 < β < 1`. -/
theorem doppler_head_on {f0 β : ℝ} (hf : f0 ≠ 0) (h1 : β < 1) (h2 : -1 < β) :
    shifted f0 β 0 / (2 * f0 / √(1 - β ^ 2)) = (1 + β) / 2 := by
  have hpos : 0 < 1 - β ^ 2 := by nlinarith
  have hs : 0 < √(1 - β ^ 2) := Real.sqrt_pos.2 hpos
  have hb : 1 - β ≠ 0 := by linarith
  unfold shifted
  rw [cos_zero, mul_one]
  field_simp
  rw [Real.sq_sqrt hpos.le]
  ring

/-- Ultrarelativistic head-on limit (spec `limits[1]`): the ratio tends to 1 as `β → 1⁻`. -/
theorem doppler_ultrarelativistic {f0 : ℝ} (hf : f0 ≠ 0) :
    Tendsto (fun β => shifted f0 β 0 / (2 * f0 / √(1 - β ^ 2))) (𝓝[<] 1) (𝓝 1) := by
  have h : Tendsto (fun β : ℝ => (1 + β) / 2) (𝓝[<] 1) (𝓝 1) := by
    have : Tendsto (fun β : ℝ => (1 + β) / 2) (𝓝 1) (𝓝 ((1 + 1) / 2)) :=
      ((continuous_const.add continuous_id).div_const 2).tendsto 1
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with β hβ
  exact (doppler_head_on hf hβ.2 hβ.1).symm

/-- Transverse Doppler effect: at `θ = π/2`, `f = f₀ √(1 − β²)`. -/
theorem doppler_transverse (f0 β : ℝ) : shifted f0 β (π / 2) = f0 * √(1 - β ^ 2) := by
  simp [shifted]

end Stoodfast.Fields.Optics.Doppler

#print axioms Stoodfast.Fields.Optics.Doppler.doppler_low_speed
#print axioms Stoodfast.Fields.Optics.Doppler.doppler_head_on
#print axioms Stoodfast.Fields.Optics.Doppler.doppler_ultrarelativistic
#print axioms Stoodfast.Fields.Optics.Doppler.doppler_transverse
