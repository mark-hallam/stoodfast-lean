/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · fluids · normal depth in a part-full circular pipe (Manning's equation)

**The spec (parametric).** For a circular pipe of diameter `D` running part full, with the water
surface subtending the central angle `θ`, the flow area is `A = D²/8 (θ − sin θ)`, the hydraulic
radius is `R_h = D/4 (1 − sin θ/θ)`, and Manning's equation (SI form) gives the discharge

  `Q = (1/n) A R_h^{2/3} √S`,

at the normal depth `y = D/2 (1 − cos(θ/2))`. Manning's formula is an empirical resistance law
(R. Manning, 1891; V. T. Chow, *Open-Channel Hydraulics*, McGraw-Hill, 1959, §5-6, to check); it is
not derived here.

## Main results

* `depth_halfFull`: at `θ = π` the surface passes through the centre, `y = D/2` (exact).
* `depth_full`: at `θ = 2π`, `y = D` (exact).
* `depth_nearlyFull`: `y → D` as `θ → 2π`.
* `manning_shallow` (the substantive limit): as `θ → 0⁺`, the depth divided by the power law
  `D/16 · (48 · 24^{2/3} Q n /(√S D^{8/3}))^{6/13}` tends to `1` (so `y ∝ Q^{6/13}` for
  shallow flow). The proof uses `(θ − sin θ)/(θ³/6) → 1` and `(1 − cos t)/(t²/2) → 1`.

## Not proved

Manning's law itself; uniqueness of the normal depth on the rising branch.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.OpenChannel

open Real Set Filter Topology

/-- Spec `circular-pipe-normal-depth-manning`, input: Manning discharge at central angle `θ`. -/
def manningQ (n D S θ : ℝ) : ℝ :=
  1 / n * (D ^ 2 / 8 * (θ - sin θ)) * (D / 4 * (1 - sin θ / θ)) ^ (2 / 3 : ℝ) * sqrt S

/-- Spec target: the normal depth `y = D/2 (1 − cos(θ/2))`. -/
def depth (D θ : ℝ) : ℝ := D / 2 * (1 - cos (θ / 2))

/-- The shallow-flow power law `D/16 (48 · 24^{2/3} Q n /(√S D^{8/3}))^{6/13}`. -/
def shallowForm (n D S Q : ℝ) : ℝ :=
  D / 16 * (48 * 24 ^ (2 / 3 : ℝ) * Q * n / (sqrt S * D ^ (8 / 3 : ℝ))) ^ (6 / 13 : ℝ)

/-- At `θ = π` (half full) the normal depth is `D/2`. -/
theorem depth_halfFull (D : ℝ) : depth D π = D / 2 := by simp [depth]

/-- At `θ = 2π` (full) the normal depth is `D`. -/
theorem depth_full (D : ℝ) : depth D (2 * π) = D := by
  simp [depth]; ring

/-- The normal depth tends to `D` as `θ → 2π`. -/
theorem depth_nearlyFull (D : ℝ) : Tendsto (fun θ => depth D θ) (𝓝 (2 * π)) (𝓝 D) := by
  have : Continuous fun θ => depth D θ := by unfold depth; fun_prop
  simpa [depth_full] using this.tendsto (2 * π)

/-- `(θ − sin θ)/(θ³/6) → 1` as `θ → 0⁺`. -/
lemma sinRatio_tendsto : Tendsto (fun θ : ℝ => (θ - sin θ) / (θ ^ 3 / 6)) (𝓝[>] 0) (𝓝 1) := by
  have hb : Tendsto (fun θ : ℝ => 6 * θ ^ 2 / 100) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun θ : ℝ => 6 * θ ^ 2 / 100) (𝓝 0) (𝓝 (6 * 0 ^ 2 / 100)) :=
      (by fun_prop : Continuous fun θ : ℝ => 6 * θ ^ 2 / 100).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero_norm' _ hb
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
  have h0 : 0 < θ := hθ.1
  have habs : |θ| ≤ 1 := by rw [abs_of_pos h0]; exact hθ.2.le
  have hsb := sin_bound habs
  rw [abs_of_pos h0] at hsb
  rw [norm_norm, Real.norm_eq_abs]
  have : (θ - sin θ) / (θ ^ 3 / 6) - 1 = -(sin θ - (θ - θ ^ 3 / 6)) * 6 / θ ^ 3 := by
    field_simp; ring
  rw [this, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < θ ^ 3),
    abs_of_pos (by norm_num : (0:ℝ) < 6), div_le_iff₀ (by positivity)]
  calc |sin θ - (θ - θ ^ 3 / 6)| * 6 ≤ θ ^ 5 / 100 * 6 := by gcongr
    _ = 6 * θ ^ 2 / 100 * θ ^ 3 := by ring

/-- `(1 − cos(θ/2))/(θ²/8) → 1` as `θ → 0⁺`. -/
lemma cosRatio_tendsto : Tendsto (fun θ : ℝ => (1 - cos (θ / 2)) / (θ ^ 2 / 8)) (𝓝[>] 0)
    (𝓝 1) := by
  have hb : Tendsto (fun θ : ℝ => 5 * θ ^ 2 / 192) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun θ : ℝ => 5 * θ ^ 2 / 192) (𝓝 0) (𝓝 (5 * 0 ^ 2 / 192)) :=
      (by fun_prop : Continuous fun θ : ℝ => 5 * θ ^ 2 / 192).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero_norm' _ hb
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
  have h0 : 0 < θ := hθ.1
  have habs : |θ / 2| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith [hθ.2]
  have hcb := cos_bound habs
  rw [abs_of_pos (by positivity : (0:ℝ) < θ / 2)] at hcb
  rw [norm_norm, Real.norm_eq_abs]
  have : (1 - cos (θ / 2)) / (θ ^ 2 / 8) - 1 =
      -(cos (θ / 2) - (1 - (θ / 2) ^ 2 / 2)) * 8 / θ ^ 2 := by
    field_simp; ring
  rw [this, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < θ ^ 2),
    abs_of_pos (by norm_num : (0:ℝ) < 8), div_le_iff₀ (by positivity)]
  calc |cos (θ / 2) - (1 - (θ / 2) ^ 2 / 2)| * 8 ≤ (θ / 2) ^ 4 * (5 / 96) * 8 := by gcongr
    _ = 5 * θ ^ 2 / 192 * θ ^ 2 := by ring

/-- **Shallow-flow limit.** For `n, D, S > 0`,
`y / (D/16 (48 · 24^{2/3} Q n/(√S D^{8/3}))^{6/13}) → 1` as `θ → 0⁺`, where `Q` and `y`
are the spec's parametric pair. -/
theorem manning_shallow {n D S : ℝ} (hn : 0 < n) (hD : 0 < D) (hS : 0 < S) :
    Tendsto (fun θ => depth D θ / shallowForm n D S (manningQ n D S θ)) (𝓝[>] 0) (𝓝 1) := by
  set a : ℝ → ℝ := fun θ => (θ - sin θ) / (θ ^ 3 / 6)
  set c : ℝ → ℝ := fun θ => (1 - cos (θ / 2)) / (θ ^ 2 / 8)
  -- the limit `c / a^{10/13} → 1`
  have ha := sinRatio_tendsto
  have hc := cosRatio_tendsto
  have hpow : Tendsto (fun θ => a θ ^ (10 / 13 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have := ha.rpow_const (p := (10 / 13 : ℝ)) (Or.inl one_ne_zero)
    simpa using this
  have hlim := hc.div hpow one_ne_zero
  rw [div_one] at hlim
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
  have h0 : 0 < θ := hθ.1
  have hsin : sin θ < θ := sin_lt h0
  have hapos : 0 < a θ := by simp only [a]; apply div_pos <;> [linarith; positivity]
  -- rewrite `Q` and the power law
  have hQn : manningQ n D S θ * n / sqrt S =
      D ^ 2 / 8 * (θ ^ 3 / 6 * a θ) * (D / 4 * (θ ^ 2 / 6 * a θ)) ^ (2 / 3 : ℝ) := by
    have e1 : θ - sin θ = θ ^ 3 / 6 * a θ := by simp only [a]; field_simp
    have e2 : 1 - sin θ / θ = θ ^ 2 / 6 * a θ := by simp only [a]; field_simp
    unfold manningQ
    rw [e1, e2]
    have : 0 < sqrt S := sqrt_pos.2 hS
    field_simp
  have hX : 48 * 24 ^ (2 / 3 : ℝ) * manningQ n D S θ * n / (sqrt S * D ^ (8 / 3 : ℝ)) =
      (θ ^ 2) ^ (13 / 6 : ℝ) * a θ ^ (5 / 3 : ℝ) := by
    have hsplit : 48 * 24 ^ (2 / 3 : ℝ) * manningQ n D S θ * n / (sqrt S * D ^ (8 / 3 : ℝ)) =
        48 * 24 ^ (2 / 3 : ℝ) * (manningQ n D S θ * n / sqrt S) / D ^ (8 / 3 : ℝ) := by
      have : 0 < sqrt S := sqrt_pos.2 hS
      field_simp
    rw [hsplit, hQn]
    have hD83 : D ^ (8 / 3 : ℝ) = D ^ 2 * D ^ (2 / 3 : ℝ) := by
      rw [show (8 / 3 : ℝ) = 2 + 2 / 3 by norm_num, rpow_add hD, rpow_two]
    have hmul : (D / 4 * (θ ^ 2 / 6 * a θ)) ^ (2 / 3 : ℝ) =
        D ^ (2 / 3 : ℝ) * (θ ^ 2) ^ (2 / 3 : ℝ) * a θ ^ (2 / 3 : ℝ) / 24 ^ (2 / 3 : ℝ) := by
      rw [show D / 4 * (θ ^ 2 / 6 * a θ) = D * θ ^ 2 * a θ / 24 by ring,
        div_rpow (by positivity) (by norm_num), mul_rpow (by positivity) hapos.le,
        mul_rpow hD.le (by positivity)]
    have hθ3 : θ ^ 3 = (θ ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul h0.le]; norm_num
    have h13 : (θ ^ 2) ^ (13 / 6 : ℝ) = (θ ^ 2) ^ (3 / 2 : ℝ) * (θ ^ 2) ^ (2 / 3 : ℝ) := by
      rw [← rpow_add (by positivity)]; norm_num
    have ha53 : a θ ^ (5 / 3 : ℝ) = a θ * a θ ^ (2 / 3 : ℝ) := by
      rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, rpow_add hapos, rpow_one]
    rw [hmul, hD83, h13, ha53, hθ3]
    have : 0 < (24:ℝ) ^ (2 / 3 : ℝ) := by positivity
    have : 0 < D ^ (2 / 3 : ℝ) := by positivity
    field_simp
    ring
  have hF : shallowForm n D S (manningQ n D S θ) = D / 16 * θ ^ 2 * a θ ^ (10 / 13 : ℝ) := by
    unfold shallowForm
    rw [hX, mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
      ← rpow_mul hapos.le]
    norm_num
    ring
  rw [hF]
  simp only [depth, Pi.div_apply]
  have : 0 < a θ ^ (10 / 13 : ℝ) := by positivity
  field_simp
  ring

end Stoodfast.Fields.Fluids.OpenChannel

end

#print axioms Stoodfast.Fields.Fluids.OpenChannel.depth_halfFull
#print axioms Stoodfast.Fields.Fluids.OpenChannel.depth_nearlyFull
#print axioms Stoodfast.Fields.Fluids.OpenChannel.manning_shallow
