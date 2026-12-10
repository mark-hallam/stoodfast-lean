/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · fluids · lift coefficient of a Joukowski aerofoil: thin-aerofoil limits

**The spec.** For the Joukowski aerofoil with thickness parameter `ε` and camber parameter `δ`
(circle-centre offsets in units of `b`) at angle of attack `α`, the lift coefficient based on the
chord is

  `C_L = 8π √((1 + ε)² + δ²) sin(α + arctan(δ/(1 + ε))) / N(ε, δ)`,
  `N = √((2 + (1 + 2ε)(1 + 1/q))² + 4δ²(1 − 1/q)²)`, `q = (1 + 2ε)² + 4δ²`.

(Kutta–Joukowski lift with the Kutta condition; the chord comes from the Joukowski map;
L. M. Milne-Thomson, *Theoretical Aerodynamics*, 4th ed., 1958, ch. 7; J. D. Anderson,
*Fundamentals of Aerodynamics*, 5th ed., 2011, §4.7, to check.) The conformal-mapping derivation
is NOT formalised; only the stated thin-aerofoil limits are proved.

## Main results

* `joukowski_symmetric`: for the symmetric aerofoil (`δ = 0`), `C_L / (2π α) → 1` as
  `(α, ε) → (0, 0⁺)` with `α ≠ 0` (thin symmetric aerofoil at small angle).
* `joukowski_cambered`: for the circular-arc aerofoil (`ε = 0`),
  `(C_L − 2π(α + δ)) / (|α| + |δ|) → 0` as `(α, δ) → (0, 0)`, i.e.
  `C_L = 2π(α + δ) + o(|α| + |δ|)` (thin cambered arc at small angle).
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.Airfoil

open Real Set Filter Topology

/-- Spec `joukowski-airfoil-lift`. -/
def liftCoeff (α ε δ : ℝ) : ℝ :=
  8 * π * sqrt ((1 + ε) ^ 2 + δ ^ 2) * sin (α + arctan (δ / (1 + ε))) /
    sqrt ((2 + (1 + 2 * ε) * (1 + 1 / ((1 + 2 * ε) ^ 2 + 4 * δ ^ 2))) ^ 2 +
      4 * δ ^ 2 * (1 - 1 / ((1 + 2 * ε) ^ 2 + 4 * δ ^ 2)) ^ 2)

/-- `sin α / α → 1` as `α → 0`. -/
lemma sin_div_tendsto : Tendsto (fun α : ℝ => sin α / α) (𝓝[≠] 0) (𝓝 1) := by
  have := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_sin 0)
  rw [cos_zero] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [slope, div_eq_inv_mul]

/-- **Thin symmetric aerofoil.** `C_L(α, ε, 0) / (2π α) → 1` as `α → 0` (`α ≠ 0`) and `ε → 0⁺`. -/
theorem joukowski_symmetric :
    Tendsto (fun p : ℝ × ℝ => liftCoeff p.1 p.2 0 / (2 * π * p.1)) (𝓝[≠] 0 ×ˢ 𝓝[≥] 0) (𝓝 1) := by
  set K : ℝ → ℝ := fun ε => 4 * (1 + ε) / (2 + (1 + 2 * ε) * (1 + 1 / (1 + 2 * ε) ^ 2))
  have hK : ContinuousAt K 0 := by
    have hd : (2 + (1 + 2 * (0:ℝ)) * (1 + 1 / (1 + 2 * 0) ^ 2)) ≠ 0 := by norm_num
    have hin : ContinuousAt (fun ε : ℝ => 1 / (1 + 2 * ε) ^ 2) 0 :=
      ContinuousAt.div (f := fun _ => (1:ℝ)) (g := fun ε : ℝ => (1 + 2 * ε) ^ 2)
        continuousAt_const (by fun_prop) (by norm_num)
    exact ContinuousAt.div (f := fun ε : ℝ => 4 * (1 + ε))
      (g := fun ε : ℝ => 2 + (1 + 2 * ε) * (1 + 1 / (1 + 2 * ε) ^ 2)) (by fun_prop)
      (continuousAt_const.add ((by fun_prop : ContinuousAt (fun ε : ℝ => 1 + 2 * ε) 0).mul
        (continuousAt_const.add hin))) hd
  have hK0 : K 0 = 1 := by simp only [K]; norm_num
  have h1 : Tendsto (fun p : ℝ × ℝ => K p.2) (𝓝[≠] 0 ×ˢ 𝓝[≥] 0) (𝓝 1) := by
    rw [← hK0]
    exact (hK.tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds))
  have h2 : Tendsto (fun p : ℝ × ℝ => sin p.1 / p.1) (𝓝[≠] 0 ×ˢ 𝓝[≥] 0) (𝓝 1) :=
    sin_div_tendsto.comp tendsto_fst
  have h := h1.mul h2
  rw [mul_one] at h
  apply h.congr'
  have hev : {x : ℝ | x ≠ 0} ×ˢ Ici (0:ℝ) ∈ 𝓝[≠] (0:ℝ) ×ˢ 𝓝[≥] (0:ℝ) :=
    prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin
  filter_upwards [hev] with p hp
  obtain ⟨α, ε⟩ := p
  obtain ⟨hα, hε⟩ := hp
  have hα : α ≠ 0 := hα
  have hε : (0:ℝ) ≤ ε := hε
  simp only [K, liftCoeff]
  have h12 : 0 < 1 + 2 * ε := by linarith
  have h1e : 0 < 1 + ε := by linarith
  rw [show (0:ℝ) / (1 + ε) = 0 by simp, arctan_zero, add_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
    zero_mul]
  rw [sqrt_sq h1e.le, sqrt_sq (by positivity)]
  field_simp
  ring

/-- `(f u − u)/u → 0` as `u → 0` (the value at `u = 0` is `0` by Lean's convention), for `f`
with `f 0 = 0` and `f'(0) = 1`. -/
lemma tendsto_sub_self_div {f : ℝ → ℝ} (hf : HasDerivAt f 1 0) (h0 : f 0 = 0) :
    Tendsto (fun u => (f u - u) / u) (𝓝 0) (𝓝 0) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hf
  have hne : Tendsto (fun u => (f u - u) / u) (𝓝[≠] 0) (𝓝 0) := by
    have := hs.sub_const 1
    rw [sub_self] at this
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : u ≠ 0 := hu
    simp [slope, h0]
    field_simp
  refine Tendsto.mono_left ?_ (le_of_eq (nhdsNE_sup_pure (0:ℝ)).symm)
  apply hne.sup
  rw [tendsto_pure_left]
  intro s hs
  simpa using mem_of_mem_nhds hs

/-- **Thin cambered circular arc.** At `ε = 0`, `C_L = 2π(α + δ) + o(|α| + |δ|)`:
`(C_L(α, 0, δ) − 2π(α + δ)) / (|α| + |δ|) → 0` as `(α, δ) → (0, 0)`. -/
theorem joukowski_cambered :
    Tendsto (fun p : ℝ × ℝ => (liftCoeff p.1 0 p.2 - 2 * π * (p.1 + p.2)) / (|p.1| + |p.2|))
      (𝓝 (0, 0)) (𝓝 0) := by
  -- `C_L = K(δ) sin(α + arctan δ)`
  set Dn : ℝ → ℝ := fun δ => sqrt ((2 + (1 + 1 / (1 + 4 * δ ^ 2))) ^ 2 +
    4 * δ ^ 2 * (1 - 1 / (1 + 4 * δ ^ 2)) ^ 2)
  set K : ℝ → ℝ := fun δ => 8 * π * sqrt (1 + δ ^ 2) / Dn δ
  have hq : ∀ δ : ℝ, 0 < 1 + 4 * δ ^ 2 := fun δ => by positivity
  have hDc : Continuous Dn := by
    have : Continuous fun δ : ℝ => 1 / (1 + 4 * δ ^ 2) :=
      Continuous.div (f := fun _ => (1:ℝ)) (g := fun δ : ℝ => 1 + 4 * δ ^ 2) continuous_const
        (by fun_prop) (fun δ => (hq δ).ne')
    simp only [Dn]
    fun_prop
  have hD0 : Dn 0 = 4 := by
    simp only [Dn]; norm_num
  have hKc : ContinuousAt K 0 :=
    ContinuousAt.div (f := fun δ : ℝ => 8 * π * sqrt (1 + δ ^ 2)) (g := Dn) (by fun_prop)
      hDc.continuousAt (by rw [hD0]; norm_num)
  have hK0 : K 0 = 2 * π := by simp only [K, hD0]; norm_num; ring
  have hL : ∀ α δ, liftCoeff α 0 δ = K δ * sin (α + arctan δ) := by
    intro α δ
    simp only [liftCoeff, K, Dn]
    norm_num
    ring
  -- the error terms
  set h : ℝ → ℝ := fun u => (sin u - u) / u
  set g : ℝ → ℝ := fun u => (arctan u - u) / u
  have hh : Tendsto h (𝓝 0) (𝓝 0) := tendsto_sub_self_div (by simpa using hasDerivAt_sin 0) sin_zero
  have hg : Tendsto g (𝓝 0) (𝓝 0) :=
    tendsto_sub_self_div (by simpa using hasDerivAt_arctan 0) arctan_zero
  have hu : Tendsto (fun p : ℝ × ℝ => p.1 + arctan p.2) (𝓝 (0, 0)) (𝓝 0) := by
    have : Continuous fun p : ℝ × ℝ => p.1 + arctan p.2 := by fun_prop
    simpa using this.tendsto (0, 0)
  have hδ : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (0, 0)) (𝓝 0) := by
    simpa using (continuous_snd.tendsto ((0:ℝ), (0:ℝ)))
  have hB : Tendsto (fun p : ℝ × ℝ => |K p.2 - 2 * π| + 2 * π * |h (p.1 + arctan p.2)| +
      2 * π * |g p.2|) (𝓝 (0, 0)) (𝓝 0) := by
    have t1 : Tendsto (fun p : ℝ × ℝ => |K p.2 - 2 * π|) (𝓝 (0, 0)) (𝓝 0) := by
      have := ((hKc.tendsto.comp hδ).sub_const (2 * π)).abs
      simpa [hK0] using this
    have t2 := ((hh.comp hu).abs).const_mul (2 * π)
    have t3 := ((hg.comp hδ).abs).const_mul (2 * π)
    simpa using (t1.add t2).add t3
  apply squeeze_zero_norm _ hB
  intro p
  obtain ⟨α, δ⟩ := p
  simp only
  set u := α + arctan δ
  set r := |α| + |δ|
  have hr0 : 0 ≤ r := by positivity
  have hur : |u| ≤ r := by
    calc |u| ≤ |α| + |arctan δ| := abs_add_le _ _
      _ ≤ r := by have := abs_arctan_le_abs (x := δ); linarith
  have hsin : |sin u| ≤ r := (abs_sin_le_abs).trans hur
  have eh : sin u - u = h u * u := by
    simp only [h]
    rcases eq_or_ne u 0 with hu0 | hu0
    · rw [hu0]; simp
    · field_simp
  have eg : arctan δ - δ = g δ * δ := by
    simp only [g]
    rcases eq_or_ne δ 0 with hd0 | hd0
    · rw [hd0]; simp
    · field_simp
  have hsplit : liftCoeff α 0 δ - 2 * π * (α + δ) =
      (K δ - 2 * π) * sin u + 2 * π * (h u * u) + 2 * π * (g δ * δ) := by
    rw [hL, ← eh, ← eg]; simp only [u]; ring
  rw [hsplit, Real.norm_eq_abs]
  rcases eq_or_lt_of_le hr0 with hr | hr
  · rw [← hr, div_zero, abs_zero]; positivity
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have hδr : |δ| ≤ r := by simp only [r]; linarith [abs_nonneg α]
  calc |(K δ - 2 * π) * sin u + 2 * π * (h u * u) + 2 * π * (g δ * δ)|
      ≤ |K δ - 2 * π| * |sin u| + 2 * π * (|h u| * |u|) + 2 * π * (|g δ| * |δ|) := by
        have hπ : (0:ℝ) ≤ 2 * π := by positivity
        calc _ ≤ |(K δ - 2 * π) * sin u| + |2 * π * (h u * u)| + |2 * π * (g δ * δ)| :=
              abs_add_three _ _ _
          _ = _ := by simp only [abs_mul, abs_two, abs_of_pos pi_pos]
    _ ≤ |K δ - 2 * π| * r + 2 * π * (|h u| * r) + 2 * π * (|g δ| * r) := by
        gcongr
    _ = (|K δ - 2 * π| + 2 * π * |h u| + 2 * π * |g δ|) * r := by ring

end Stoodfast.Fields.Fluids.Airfoil

end

#print axioms Stoodfast.Fields.Fluids.Airfoil.joukowski_symmetric
#print axioms Stoodfast.Fields.Fluids.Airfoil.joukowski_cambered
