/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Chemistry layer · the BET multilayer adsorption isotherm

**Model** (Brunauer, Emmett and Teller). Let `θᵢ` be the fraction of the surface covered by
exactly `i` adsorbed layers, `x = P/P₀`. Balancing adsorption onto and evaporation from each
layer gives

* first layer: `θ₁ = c x θ₀` (adsorption energy `E₁`, so `c ≈ exp((E₁ − E_L)/(RT))`);
* higher layers behave like the bulk liquid: `θᵢ₊₁ = x θᵢ` for `i ≥ 1`;
* the fractions add up to one, `Σ θᵢ = 1`; the amount adsorbed is `n = n_m Σ i θᵢ`.

Summing the two geometric series (`Σ xⁱ = 1/(1 − x)`, `Σ i xⁱ = x/(1 − x)²`) gives

  `n = n_m c x / ((1 − x)(1 − x + c x))`.

Source: S. Brunauer, P. H. Emmett and E. Teller, *J. Am. Chem. Soc.* 60 (1938) 309–319,
eqs. (A)–(B) (equation labels to check); Atkins' *Physical Chemistry*, 11th ed., Topic 19C
(to check).

## Main results

* `bet_layers`: the layer balances force `θᵢ = c xⁱ θ₀` for `i ≥ 1` (induction).
* `spec_bet_derived`: the spec's isotherm follows from the layer balances and the two
  geometric series (a genuine derivation, `kind = derived`).
* `spec_bet_henry`: low pressure, `n / (n_m c P/P₀) → 1` as `P → 0⁺` (Henry's law).
* `spec_bet_strong_binding`: `n → n_m/(1 − P/P₀)` as `c → ∞`.

## Assumptions

The BET layer balances (no lateral interactions, identical sites, layers above the first
liquid-like, infinitely many layers), and `0 ≤ x < 1`.

## Not proved

The layer balances from statistical mechanics, the finite-layer (n-layer) BET.
-/

noncomputable section

namespace Stoodfast.Chemistry.BET

open Real Filter Topology

/-- **The BET layer balances force a geometric profile**: `θᵢ = c xⁱ θ₀` for `i ≥ 1`. -/
theorem bet_layers {c x : ℝ} {θ : ℕ → ℝ} (h1 : θ 1 = c * x * θ 0)
    (hrec : ∀ i, 1 ≤ i → θ (i + 1) = x * θ i) (i : ℕ) (hi : 1 ≤ i) :
    θ i = c * x ^ i * θ 0 := by
  induction i with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simpa using h1
    · rw [hrec n h, ih h]; ring

/-- The profile written for all `i` (the extra `θ₀ (1 − c)` sits at `i = 0`). -/
theorem bet_profile {c x : ℝ} {θ : ℕ → ℝ} (h1 : θ 1 = c * x * θ 0)
    (hrec : ∀ i, 1 ≤ i → θ (i + 1) = x * θ i) :
    θ = fun i => c * θ 0 * x ^ i + (if i = 0 then (1 - c) * θ 0 else 0) := by
  funext i
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp; ring
  · rw [bet_layers h1 hrec i h]; simp [show i ≠ 0 by omega]; ring

/-- **BET isotherm, derived.** From the layer balances and `Σ θᵢ = 1`, the amount adsorbed
`n_m Σ i θᵢ` is `n_m c x/((1 − x)(1 − x + c x))`, written with `x = P/P₀`. -/
theorem spec_bet_derived {c P P0 n_m : ℝ} {θ : ℕ → ℝ} (hc : 0 < c) (hP : 0 ≤ P)
    (hPP : P < P0) (h1 : θ 1 = c * (P / P0) * θ 0)
    (hrec : ∀ i, 1 ≤ i → θ (i + 1) = (P / P0) * θ i) (hnorm : HasSum θ 1) :
    n_m * ∑' i : ℕ, (i : ℝ) * θ i =
      n_m * c * (P / P0) / ((1 - P / P0) * (1 - P / P0 + c * P / P0)) := by
  have hP0 : 0 < P0 := by linarith
  set x := P / P0 with hxdef
  have hx0 : 0 ≤ x := div_nonneg hP hP0.le
  have hx1 : x < 1 := (div_lt_one hP0).mpr hPP
  have hprof := bet_profile h1 hrec
  have hgeo := hasSum_geometric_of_lt_one hx0 hx1
  have hsum' : HasSum (fun i : ℕ => c * θ 0 * x ^ i + (if i = 0 then (1 - c) * θ 0 else 0))
      (c * θ 0 * (1 - x)⁻¹ + (1 - c) * θ 0) :=
    (hgeo.mul_left (c * θ 0)).add (hasSum_ite_eq 0 _)
  have hsum : HasSum θ (c * θ 0 * (1 - x)⁻¹ + (1 - c) * θ 0) := by
    convert hsum' using 1
  have hθ0eq := hsum.unique hnorm
  have h1x : 0 < 1 - x := by linarith
  have hD : 0 < 1 - x + c * x := by nlinarith
  have hθ0 : θ 0 = (1 - x) / (1 - x + c * x) := by
    field_simp at hθ0eq
    rw [eq_div_iff hD.ne']
    linear_combination hθ0eq
  have hnx : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  have hmom : HasSum (fun i : ℕ => (i : ℝ) * θ i) (c * θ 0 * (x / (1 - x) ^ 2)) := by
    have := (hasSum_coe_mul_geometric_of_norm_lt_one hnx).mul_left (c * θ 0)
    convert this using 1
    funext i
    rw [congrFun hprof i]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp
    · simp [show i ≠ 0 by omega]; ring
  rw [hmom.tsum_eq, hθ0, show c * P / P0 = c * x by rw [hxdef]; ring]
  field_simp

/-- **Low pressure (Henry's law)**: `n/(n_m c P/P₀) → 1` as `P → 0⁺`. -/
theorem spec_bet_henry {c P0 n_m : ℝ} (hc : 0 < c) (hP0 : 0 < P0) (hn : 0 < n_m) :
    Tendsto (fun P => n_m * c * (P / P0) / ((1 - P / P0) * (1 - P / P0 + c * P / P0)) /
      (n_m * c * P / P0)) (𝓝[>] 0) (𝓝 1) := by
  have hf : Continuous (fun P : ℝ => (1 - P / P0) * (1 - P / P0 + c * P / P0)) := by fun_prop
  have hne : (fun P : ℝ => (1 - P / P0) * (1 - P / P0 + c * P / P0)) 0 ≠ 0 := by simp
  have h : ContinuousAt (fun P : ℝ => 1 / ((1 - P / P0) * (1 - P / P0 + c * P / P0))) 0 :=
    continuousAt_const.div hf.continuousAt hne
  have h' := h.tendsto
  have hv : (1:ℝ) / ((1 - 0 / P0) * (1 - 0 / P0 + c * 0 / P0)) = 1 := by simp
  rw [hv] at h'
  refine (h'.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with P hP
  have hP' : P ≠ 0 := ne_of_gt hP
  field_simp

/-- **Very strong first-layer binding**: `n → n_m/(1 − P/P₀)` as `c → ∞` (`0 < P < P₀`). -/
theorem spec_bet_strong_binding {P P0 n_m : ℝ} (hP : 0 < P) (hPP : P < P0) :
    Tendsto (fun c => n_m * c * (P / P0) / ((1 - P / P0) * (1 - P / P0 + c * P / P0))) atTop
      (𝓝 (n_m / (1 - P / P0))) := by
  have hP0 : 0 < P0 := by linarith
  set x := P / P0 with hxdef
  have hx0 : 0 < x := div_pos hP hP0
  have hx1 : x < 1 := (div_lt_one hP0).mpr hPP
  have h1x : 0 < 1 - x := by linarith
  have hg : Tendsto (fun c : ℝ => n_m * x / ((1 - x) * ((1 - x) * c⁻¹ + x))) atTop
      (𝓝 (n_m * x / ((1 - x) * ((1 - x) * 0 + x)))) := by
    apply tendsto_const_nhds.div
    · exact tendsto_const_nhds.mul ((tendsto_inv_atTop_zero.const_mul _).add_const _)
    · simp only [mul_zero, zero_add]; positivity
  have hv : n_m * x / ((1 - x) * ((1 - x) * 0 + x)) = n_m / (1 - x) := by
    rw [mul_zero, zero_add]; field_simp
  rw [hv] at hg
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  rw [show c * P / P0 = c * x by rw [hxdef]; ring]
  field_simp

end Stoodfast.Chemistry.BET

end

#print axioms Stoodfast.Chemistry.BET.bet_layers
#print axioms Stoodfast.Chemistry.BET.spec_bet_derived
#print axioms Stoodfast.Chemistry.BET.spec_bet_henry
#print axioms Stoodfast.Chemistry.BET.spec_bet_strong_binding
