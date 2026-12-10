/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Mechanics.TwoBody

/-!
# Astrophysics specs about orbits: Hohmann transfer and the binary mass function

## Main results

Spec `hohmann-transfer-delta-v` (derived):
* `circular_speed`: circular speeds `√(GM/r)` follow from the radial balance
  `m r ω² = G M m/r²`.
* `hohmann_apsis_speeds`: the transfer-orbit speeds at the apsides follow from conservation
  of angular momentum (`r₁ v_p = r₂ v_a`) and energy.
* `hohmann_delta_v`: together they give the spec's total
  `sqrt(G*M/r1)*(sqrt(2*r2/(r1 + r2)) - 1) + sqrt(G*M/r2)*(1 - sqrt(2*r1/(r1 + r2)))`.
* `hohmann_far`: limit `→ (√2 − 1)√(GM/r₁)` as `r₂ → ∞`.

Spec `binary-mass-function-companion` (derived + well-posedness + limits):
* `mass_function_circular`: for two stars on circular orbits (`TwoBody.lean`) seen at
  inclination `i`, `P K₁³/(2πG)` equals `(M₂ sin i)³/(M₁ + M₂)²`.
* `massfn_existsUnique`: the equation `x³/(c (1 + x)²) = 1` has exactly one positive root.
* `massfn_heavy`, `massfn_light`: the heavy- and light-companion limits.

## Assumptions

Newtonian gravity; circular orbits for the speeds and the mass function; the
transfer orbit is a Kepler orbit with apsides `r₁`, `r₂` (velocity perpendicular to the
radius there), so the two conservation laws apply.

## Not proved

The near-equal-orbits limit of the Hohmann spec; eccentric binaries.
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics

open Real Set Filter Topology Stoodfast.Physics.Mechanics

/-! ## `hohmann-transfer-delta-v` -/

/-- **Circular speed.** A test mass `m` on a circle of radius `r` with angular speed `ω`,
held by the attraction `G M m/r²` of a fixed centre (radial balance `m r ω² = G M m/r²`,
`circular_twoBody_iff` with the centre infinitely heavy), has speed `r|ω| = √(G M/r)`. -/
theorem circular_speed {G M m r ω : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hbal : m * r * ω ^ 2 = G * M * m / r ^ 2) : r * |ω| = √(G * M / r) := by
  have h : (r * |ω|) ^ 2 = G * M / r := by
    rw [mul_pow, sq_abs]
    have : r * ω ^ 2 = G * M / r ^ 2 := by
      have := hbal; field_simp at this ⊢; nlinarith [this]
    field_simp at this ⊢; nlinarith [this]
  rw [← h, sqrt_sq (by positivity)]

-- the statement is kept stable; an unused hypothesis stays in the signature
set_option linter.unusedVariables false in
/-- **Apsis speeds of the transfer orbit.** If the speeds `v_p` (at `r₁`) and `v_a` (at `r₂`)
of an orbit whose apsides are `r₁ < r₂` satisfy conservation of angular momentum
`r₁ v_p = r₂ v_a` and of energy `v_p²/2 − GM/r₁ = v_a²/2 − GM/r₂`, then
`v_p = √(GM/r₁) √(2r₂/(r₁ + r₂))` and `v_a = √(GM/r₂) √(2r₁/(r₁ + r₂))`. -/
theorem hohmann_apsis_speeds {G M r1 r2 vp va : ℝ} (hGM : 0 < G * M) (h1 : 0 < r1)
    (h12 : r1 < r2) (hvp : 0 < vp) (hva : 0 < va)
    (hL : r1 * vp = r2 * va) (hE : vp ^ 2 / 2 - G * M / r1 = va ^ 2 / 2 - G * M / r2) :
    vp = √(G * M / r1) * √(2 * r2 / (r1 + r2)) ∧
      va = √(G * M / r2) * √(2 * r1 / (r1 + r2)) := by
  have h2 : 0 < r2 := by linarith
  have hva' : va = r1 * vp / r2 := by field_simp; linarith
  rw [hva'] at hE
  have hvp2 : vp ^ 2 = G * M / r1 * (2 * r2 / (r1 + r2)) := by
    field_simp at hE ⊢
    have hd : r2 - r1 ≠ 0 := by linarith
    have : (vp ^ 2 * r1 * (r1 + r2) - 2 * G * M * r2) * (r2 - r1) = 0 := by nlinarith [hE]
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hd
  constructor
  · rw [← sqrt_mul (by positivity), ← hvp2, sqrt_sq hvp.le]
  · rw [← sqrt_mul (by positivity), hva']
    rw [← sqrt_sq (by positivity : 0 ≤ r1 * vp / r2)]
    congr 1
    rw [div_pow, mul_pow, hvp2]
    field_simp

/-- The spec's total `Δv`. -/
def hohmannDV (G M r1 r2 : ℝ) : ℝ :=
  √(G * M / r1) * (√(2 * r2 / (r1 + r2)) - 1) + √(G * M / r2) * (1 - √(2 * r1 / (r1 + r2)))

/-- **Spec `hohmann-transfer-delta-v`, derived.** The first burn raises the speed from the
circular `v₁ = r₁|ω₁|` to `v_p`, the second from `v_a` to the circular `v₂ = r₂|ω₂|`; the
total is the spec's expression. -/
theorem hohmann_delta_v {G M m r1 r2 ω1 ω2 vp va : ℝ} (hG : 0 < G) (hM : 0 < M) (hm : 0 < m)
    (h1 : 0 < r1) (h12 : r1 < r2)
    (hb1 : m * r1 * ω1 ^ 2 = G * M * m / r1 ^ 2) (hb2 : m * r2 * ω2 ^ 2 = G * M * m / r2 ^ 2)
    (hvp : 0 < vp) (hva : 0 < va)
    (hL : r1 * vp = r2 * va) (hE : vp ^ 2 / 2 - G * M / r1 = va ^ 2 / 2 - G * M / r2) :
    (vp - r1 * |ω1|) + (r2 * |ω2| - va) = hohmannDV G M r1 r2 := by
  obtain ⟨ep, ea⟩ := hohmann_apsis_speeds (mul_pos hG hM) h1 h12 hvp hva hL hE
  rw [circular_speed hm h1 hb1, circular_speed hm (by linarith) hb2, ep, ea]
  unfold hohmannDV; ring

-- the statement is kept stable; an unused hypothesis stays in the signature
set_option linter.unusedVariables false in
/-- **Limit "very distant final orbit".** `Δv → (√2 − 1)√(GM/r₁)` as `r₂ → ∞`. -/
theorem hohmann_far {G M r1 : ℝ} (hG : 0 < G) (hM : 0 < M) (h1 : 0 < r1) :
    Tendsto (fun r2 => hohmannDV G M r1 r2) atTop (𝓝 ((√2 - 1) * √(G * M / r1))) := by
  have hq : Tendsto (fun r2 : ℝ => 2 * r2 / (r1 + r2)) atTop (𝓝 2) := by
    have : Tendsto (fun r2 : ℝ => 2 / (r1 * r2⁻¹ + 1)) atTop (𝓝 (2 / (r1 * 0 + 1))) :=
      tendsto_const_nhds.div ((tendsto_inv_atTop_zero.const_mul r1).add_const 1) (by simp)
    simp only [mul_zero, zero_add, div_one] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0] with r2 hr2
    field_simp
  have hq2 : Tendsto (fun r2 : ℝ => 2 * r1 / (r1 + r2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hs : Tendsto (fun r2 : ℝ => √(G * M / r2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r2 : ℝ => G * M / r2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have := (continuous_sqrt.tendsto 0).comp h0
    rw [sqrt_zero] at this
    exact this
  have := ((tendsto_const_nhds (x := √(G * M / r1))).mul
    (((continuous_sqrt.tendsto 2).comp hq).sub_const 1)).add
    (hs.mul ((tendsto_const_nhds (x := (1:ℝ))).sub ((continuous_sqrt.tendsto 0).comp hq2)))
  simp only [sqrt_zero, sub_zero, zero_mul, add_zero] at this
  rw [show (√2 - 1) * √(G * M / r1) = √(G * M / r1) * (√2 - 1) by ring]
  exact this

/-! ## `binary-mass-function-companion` -/

/-- **The mass function of a circular binary, derived.** If stars `M₁`, `M₂` move on circles
of radii `r₁`, `r₂` with angular speed `ω` under Newtonian gravity (`TwoBodyLaw`), and the
orbit is seen at inclination `i`, then with the period `P = 2π/|ω|` and the line-of-sight
speed amplitude `K₁ = r₁ |ω| sin i` of star 1,
`P K₁³/(2πG) = (M₂ sin i)³/(M₁ + M₂)²` (A. H. Batten, *Binary and Multiple Systems of Stars*
(1973), ch. 2, to check; R. W. Hilditch, *An Introduction to Close Binary Stars* (2001),
§2.3, to check). -/
theorem mass_function_circular {G M1 M2 r1 r2 ω i : ℝ} (hG : 0 < G) (hM1 : 0 < M1)
    (hM2 : 0 < M2) (h1 : 0 < r1) (h2 : 0 < r2) (hω : ω ≠ 0)
    (h : TwoBodyLaw M1 M2 (G * M1 * M2)
      (fun t => r1 * cos (ω * t)) (fun t => r1 * sin (ω * t))
      (fun t => -r2 * cos (ω * t)) (fun t => -r2 * sin (ω * t))
      (fun t => -(r1 * ω) * sin (ω * t)) (fun t => r1 * ω * cos (ω * t))
      (fun t => -(-r2 * ω) * sin (ω * t)) (fun t => -r2 * ω * cos (ω * t))
      (fun t => -(r1 * ω * ω) * cos (ω * t)) (fun t => -(r1 * ω) * ω * sin (ω * t))
      (fun t => -(-r2 * ω * ω) * cos (ω * t)) (fun t => -(-r2 * ω) * ω * sin (ω * t))) :
    (2 * π / |ω|) * (r1 * |ω| * sin i) ^ 3 / (2 * π * G) = (M2 * sin i) ^ 3 / (M1 + M2) ^ 2 := by
  obtain ⟨hc, hω2⟩ := (circular_twoBody_iff_kepler hM1 hM2 (by positivity) h1 h2).1 h
  have hs : M1 + M2 ≠ 0 := by positivity
  have ha : r1 + r2 ≠ 0 := by positivity
  have hr1 : r1 = M2 * (r1 + r2) / (M1 + M2) := by field_simp; linear_combination hc
  have habs : |ω| ≠ 0 := abs_ne_zero.2 hω
  have hω2' : |ω| ^ 2 = G * (M1 + M2) / (r1 + r2) ^ 3 := by
    rw [sq_abs, hω2]; unfold reducedMass; field_simp
  have hπ := pi_pos.ne'
  have e : (2 * π / |ω|) * (r1 * |ω| * sin i) ^ 3 / (2 * π * G) =
      r1 ^ 3 * |ω| ^ 2 * sin i ^ 3 / G := by
    field_simp
  rw [e, hω2']
  set a := r1 + r2
  rw [hr1]
  field_simp

/-- `φ(x) = x³/(1 + x)²` is strictly increasing on `[0, ∞)`. -/
theorem massfn_strictMonoOn : StrictMonoOn (fun x : ℝ => x ^ 3 / (1 + x) ^ 2) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  -- x³(1+y)² < y³(1+x)²  ⇔ (y − x)·(positive) > 0
  have : y ^ 3 * (1 + x) ^ 2 - x ^ 3 * (1 + y) ^ 2 =
      (y - x) * ((x ^ 2 + x * y + y ^ 2) + 2 * x * y * (x + y) + x ^ 2 * y ^ 2) := by ring
  have hpos : 0 < (x ^ 2 + x * y + y ^ 2) + 2 * x * y * (x + y) + x ^ 2 * y ^ 2 := by
    have : 0 < y := by linarith
    positivity
  nlinarith [mul_pos (sub_pos.2 hxy) hpos]

/-- **Spec `binary-mass-function-companion`, well-posedness.** For every `c > 0` the equation
`x^3/(c*(1+x)^2) - 1 = 0` has exactly one positive root. -/
theorem massfn_existsUnique {c : ℝ} (hc : 0 < c) :
    ∃! x, 0 < x ∧ x ^ 3 / (c * (1 + x) ^ 2) - 1 = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 / (1 + x) ^ 2) (Icc 0 (c + 2)) := by
    exact ContinuousOn.div (f := fun x : ℝ => x ^ 3) (g := fun x : ℝ => (1 + x) ^ 2)
      (by fun_prop) (by fun_prop) (fun x hx => by have : 0 ≤ x := hx.1; positivity)
  -- at x = c + 2, φ ≥ c
  have hhi : c ≤ (c + 2) ^ 3 / (1 + (c + 2)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg c, mul_pos hc hc]
  have hmem : c ∈ Icc ((fun x : ℝ => x ^ 3 / (1 + x) ^ 2) 0)
      ((fun x : ℝ => x ^ 3 / (1 + x) ^ 2) (c + 2)) := by
    refine ⟨?_, hhi⟩
    change (0:ℝ) ^ 3 / (1 + 0) ^ 2 ≤ c
    norm_num; exact hc.le
  obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc (by linarith) hcont hmem
  simp only at hxv
  have hx0 : 0 < x := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h] at hxv; norm_num at hxv; linarith
    · exact h
  have key : ∀ y, 0 < y → (y ^ 3 / (c * (1 + y) ^ 2) - 1 = 0 ↔ y ^ 3 / (1 + y) ^ 2 = c) := by
    intro y hy
    have : (1 + y) ^ 2 ≠ 0 := by positivity
    constructor
    · intro h; field_simp at h ⊢; linarith
    · intro h; rw [← h]; field_simp; ring
  refine ⟨x, ⟨hx0, (key x hx0).2 hxv⟩, fun y ⟨hy, hyv⟩ => ?_⟩
  exact massfn_strictMonoOn.injOn (mem_Ici.2 hy.le) (mem_Ici.2 hx0.le)
    (((key y hy).1 hyv).trans hxv.symm)

/-- **Spec `binary-mass-function-companion`, limit "heavy companion".** If `x > 0` solves
`x³ = c (1 + x)²` then `x − c − 2 → 0` as `x → ∞` (equivalently as `c → ∞`); with
`M₂ = M₁ x` and `c = f_M/(M₁ sin³ i)` this is `M₂ − (f_M/sin³ i + 2 M₁) → 0`. -/
theorem massfn_heavy :
    Tendsto (fun x : ℝ => x - x ^ 3 / (1 + x) ^ 2 - 2) atTop (𝓝 0) := by
  -- x − x³/(1+x)² − 2 = −(3x + 2)/(1 + x)²
  have h : Tendsto (fun x : ℝ => -(3 * x⁻¹ + 2 * x⁻¹ ^ 2) / (x⁻¹ + 1) ^ 2) atTop
      (𝓝 (-(3 * 0 + 2 * 0 ^ 2) / (0 + 1) ^ 2)) := by
    apply Tendsto.div _ _ (by norm_num)
    · exact ((tendsto_inv_atTop_zero.const_mul 3).add
        ((tendsto_inv_atTop_zero.pow 2).const_mul 2)).neg
    · exact (tendsto_inv_atTop_zero.add_const 1).pow 2
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    neg_zero, zero_add, one_pow, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  field_simp
  ring

/-- **Spec `binary-mass-function-companion`, limit "light companion".** If `x > 0` solves
`x³ = c (1 + x)²` then `x/c^(1/3) → 1` as `c → 0⁺` (so `M₂ sin i → (f_M M₁²)^(1/3)`). -/
theorem massfn_light {x : ℝ → ℝ} (hx : ∀ c, 0 < c → 0 < x c)
    (hroot : ∀ c, 0 < c → x c ^ 3 = c * (1 + x c) ^ 2) :
    Tendsto (fun c => x c / c ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  -- x³ ≤ c(1+x)²; first x → 0
  have hsmall : ∀ c, 0 < c → c < 1 → x c ≤ 4 * c ^ (1 / 3 : ℝ) := by
    intro c hc hc1
    have hxc := hx c hc
    have hr := hroot c hc
    -- if x ≥ 1 then x³ ≤ c (2x)² = 4 c x², so x ≤ 4c < 4 c^(1/3); if x < 1, x³ ≤ 4c
    have hcr : c ≤ c ^ (1 / 3 : ℝ) := by
      have := rpow_le_rpow_of_exponent_ge hc hc1.le (show (1 / 3 : ℝ) ≤ 1 by norm_num)
      simpa using this
    rcases le_or_gt 1 (x c) with h | h
    · have hsq : (1 + x c) ^ 2 ≤ 4 * x c ^ 2 := by nlinarith
      have : x c ^ 3 ≤ 4 * c * x c ^ 2 := by
        rw [hr]; nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
      have : x c ≤ 4 * c := by
        have hx2 : 0 < x c ^ 2 := by positivity
        nlinarith
      linarith
    · have hsq : (1 + x c) ^ 2 ≤ 4 := by nlinarith
      have h3 : x c ^ 3 ≤ 4 * c := by
        rw [hr]; nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
      have : x c ≤ (4 * c) ^ (1 / 3 : ℝ) := by
        rw [← rpow_natCast (x c) 3] at h3
        have := rpow_le_rpow (by positivity) h3 (show (0:ℝ) ≤ 1 / 3 by norm_num)
        rwa [← rpow_mul hxc.le, show ((3:ℕ):ℝ) * (1 / 3) = 1 by norm_num, rpow_one] at this
      calc x c ≤ (4 * c) ^ (1 / 3 : ℝ) := this
        _ = 4 ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := mul_rpow (by norm_num) hc.le
        _ ≤ 4 * c ^ (1 / 3 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num)
            (show (1 / 3 : ℝ) ≤ 1 by norm_num)
          simpa using this
  have hc13 : Tendsto (fun c : ℝ => c ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_rpow_const (show (0:ℝ) ≤ 1 / 3 by norm_num)).tendsto 0)
    rw [zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hx0 : Tendsto x (𝓝[>] 0) (𝓝 0) := by
    have h4 := hc13.const_mul 4
    rw [mul_zero] at h4
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    · filter_upwards [self_mem_nhdsWithin] with c hc; exact (hx c hc).le
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with c hc hc1
      exact hsmall c hc hc1
  -- x / c^(1/3) = (1 + x)^(2/3)
  have hlim : Tendsto (fun c => (1 + x c) ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have := ((continuous_rpow_const (show (0:ℝ) ≤ 2 / 3 by norm_num)).tendsto (1 + 0)).comp
      (hx0.const_add 1)
    rw [add_zero, one_rpow] at this
    exact this
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : (0:ℝ) < c := hc
  have hxc := hx c hc'
  have hr := hroot c hc'
  -- take cube roots of x³ = c (1+x)²
  have e1 : x c = (x c ^ 3) ^ (1 / 3 : ℝ) := by
    rw [← rpow_natCast (x c) 3, ← rpow_mul hxc.le]; norm_num
  have e2 : (x c ^ 3) ^ (1 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * (1 + x c) ^ (2 / 3 : ℝ) := by
    rw [hr, mul_rpow hc'.le (by positivity), ← rpow_natCast (1 + x c) 2, ← rpow_mul
      (by positivity)]
    norm_num
  have h3 := e1.trans e2
  have : 0 < c ^ (1 / 3 : ℝ) := rpow_pos_of_pos hc' _
  change (1 + x c) ^ (2 / 3 : ℝ) = x c / c ^ (1 / 3 : ℝ)
  rw [eq_div_iff this.ne', mul_comm]
  exact h3.symm

end Stoodfast.Fields.Astrophysics

end

#print axioms Stoodfast.Fields.Astrophysics.circular_speed
#print axioms Stoodfast.Fields.Astrophysics.hohmann_delta_v
#print axioms Stoodfast.Fields.Astrophysics.hohmann_far
#print axioms Stoodfast.Fields.Astrophysics.mass_function_circular
#print axioms Stoodfast.Fields.Astrophysics.massfn_existsUnique
#print axioms Stoodfast.Fields.Astrophysics.massfn_heavy
#print axioms Stoodfast.Fields.Astrophysics.massfn_light
