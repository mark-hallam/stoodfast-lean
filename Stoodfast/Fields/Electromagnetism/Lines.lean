/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Electromagnetism.Electrostatics

/-!
# Fields · electromagnetism · two-wire line, finite solenoid, toroid

Three static-field specs, as far as symmetric electrostatics/magnetostatics carries them.

1. **Two-wire line capacitance** `C/ℓ = π ε₀ ε_r / arcosh(D/(2a))`. *Derived* by the method of
   images: two opposite line charges `±λ` at `x = ±b`, `b = √((D/2)² − a²)`, have the
   superposed line-charge potential (root `Stoodfast.Physics.EM.lineField`; potential of one
   line `−λ/(2π ε) ln r`)
   `φ = λ/(4π ε) ln(((x + b)² + y²)/((x − b)² + y²))`, which is constant on each wire surface
   (circles of radius `a` about `(±D/2, 0)`): `±λ/(2π ε) arcosh(D/(2a))`. Hence
   `C/ℓ = λ/(φ₊ − φ₋) = π ε / arcosh(D/(2a))`.
   Limits: wide spacing `C / (π ε/ln(D/a)) → 1` as `D → ∞`; nearly touching
   `C / (π ε/√((D − 2a)/a)) → 1` as `D → 2a⁺`.
2. **Finite solenoid, field on the axis** `B = μ₀ n I/2 · ((z + L/2)/√((z + L/2)² + a²) −
   (z − L/2)/√((z − L/2)² + a²))`. *Derived* by superposing the on-axis fields of circular
   loops, `μ₀ I a²/(2 (a² + z²)^{3/2})` (Biot–Savart result, a cited definition; Griffiths,
   *Introduction to Electrodynamics*, 4th ed., Example 5.6), over the winding with current
   `n I` per unit length. Limits: centre of a long solenoid `B(0) → μ₀ n I` and its end
   `B(L/2) → μ₀ n I/2` as `L → ∞`.
3. **Toroid of circular cross-section** `L = μ N² (R − √(R² − a²))`. Limit only (thin section):
   `L / (μ N² a²/(2R)) → 1` as `a → 0⁺`. NOT derived (the flux integral over the disc is not
   formalised).

The far-field (dipole) limit of the solenoid is proved in `SolenoidFar.lean`.

## Main results

* `linePotential_hasDerivAt`: the one-line potential `−λ/(2π ε) ln r` has the root's line field
  as `−dφ/dr`.
* `linePair_onWires`: the two wire surfaces are equipotentials at `±λ/(2π ε) arcosh(D/(2a))`.
* `twoWire_derived`: `λ/(φ₊ − φ₋) = π ε₀ ε_r / arcosh(D/(2a))`.
* `twoWire_wide`: `C / (π ε/ln(D/a)) → 1` as `D → ∞`.
* `twoWire_touching`: `C / (π ε/√((D − 2a)/a)) → 1` as `D → 2a⁺`.
* `solenoid_derived`: the superposition of loop fields equals the spec on-axis field.
* `solenoid_centre`: `B(0) → μ₀ n I` as `L → ∞`.
* `solenoid_end`: `B(L/2) → μ₀ n I/2` as `L → ∞`.
* `toroid_thin`: `L / (μ N² a²/(2R)) → 1` as `a → 0⁺`.

## Not proved

Biot–Savart itself; fringing and proximity effects beyond the ideal geometries.
-/

noncomputable section

namespace Stoodfast.Fields.EM.Lines

open Real Set Filter Topology intervalIntegral

/-! ## 1. Two-wire line -/

/-- The potential `−λ/(2π ε) ln r` of one line charge has `−dφ/dr` equal to the root's Gauss-law
field `Stoodfast.Physics.EM.lineField` (so the superposition below is built from the root). -/
theorem linePotential_hasDerivAt (lam : ℝ) {ε r : ℝ} (hε : ε ≠ 0) (hr : 0 < r) :
    HasDerivAt (fun r => -(lam / (2 * π * ε)) * log r)
      (-(Stoodfast.Physics.EM.lineField lam ε r)) r := by
  have := (hasDerivAt_log hr.ne').const_mul (-(lam / (2 * π * ε)))
  refine this.congr_deriv ?_
  unfold Stoodfast.Physics.EM.lineField
  field_simp

/-- Potential of line charges `+λ` at `(b, 0)` and `−λ` at `(−b, 0)` in a medium of permittivity
`ε`: the superposition of two line-charge potentials `∓λ/(2π ε) ln r`
(Griffiths, §2.3 and problem on two line charges; Jackson §1.13; to check). -/
def linePairPotential (lam ε b x y : ℝ) : ℝ :=
  lam / (4 * π * ε) * log (((x + b) ^ 2 + y ^ 2) / ((x - b) ^ 2 + y ^ 2))

/-- Spec `two-wire-line-capacitance`: `π ε₀ ε_r / arcosh(D/(2a))`. -/
def twoWireCapacitance (ε₀ εr D a : ℝ) : ℝ := π * ε₀ * εr / arcosh (D / (2 * a))

/-- For `a > 0`, `arcosh(D/(2a)) = ln((D/2 + √((D/2)² − a²))/a)`. -/
lemma arcosh_eq_log_half {D a : ℝ} (ha : 0 < a) :
    arcosh (D / (2 * a)) = log ((D / 2 + sqrt ((D / 2) ^ 2 - a ^ 2)) / a) := by
  unfold arcosh
  congr 1
  have hs : sqrt ((D / (2 * a)) ^ 2 - 1) = sqrt ((D / 2) ^ 2 - a ^ 2) / a := by
    rw [show (D / (2 * a)) ^ 2 - 1 = ((D / 2) ^ 2 - a ^ 2) / a ^ 2 by field_simp,
      sqrt_div' _ (by positivity), sqrt_sq ha.le]
  rw [hs]; field_simp

/-- **The wire surfaces are equipotentials.** On the right wire, `(x − D/2)² + y² = a²`, the
potential is `λ/(2π ε) arcosh(D/(2a))`; on the left wire it is the negative. -/
theorem linePair_onWires {lam ε D a : ℝ} (hε : 0 < ε) (ha : 0 < a) (hD : 2 * a < D) :
    (∀ x y, (x - D / 2) ^ 2 + y ^ 2 = a ^ 2 →
      linePairPotential lam ε (sqrt ((D / 2) ^ 2 - a ^ 2)) x y =
        lam / (2 * π * ε) * arcosh (D / (2 * a))) ∧
    (∀ x y, (x + D / 2) ^ 2 + y ^ 2 = a ^ 2 →
      linePairPotential lam ε (sqrt ((D / 2) ^ 2 - a ^ 2)) x y =
        -(lam / (2 * π * ε) * arcosh (D / (2 * a)))) := by
  set b := sqrt ((D / 2) ^ 2 - a ^ 2) with hb
  have hpos : 0 < (D / 2) ^ 2 - a ^ 2 := by nlinarith
  have hb2 : b ^ 2 = (D / 2) ^ 2 - a ^ 2 := sq_sqrt hpos.le
  have hb0 : 0 < b := sqrt_pos.2 hpos
  have hbD : b < D / 2 := by nlinarith
  have hq : (D / 2 + b) / a > 0 := div_pos (by linarith) ha
  have hsq : (D + 2 * b) / (D - 2 * b) = ((D / 2 + b) / a) ^ 2 := by
    have : D - 2 * b ≠ 0 := by linarith
    field_simp
    nlinarith [hb2]
  rw [arcosh_eq_log_half ha, ← hb]
  constructor
  · intro x y hxy
    have hx : 0 < x := by nlinarith [sq_nonneg y]
    have e1 : (x + b) ^ 2 + y ^ 2 = (D + 2 * b) * x := by nlinarith [hb2]
    have e2 : (x - b) ^ 2 + y ^ 2 = (D - 2 * b) * x := by nlinarith [hb2]
    unfold linePairPotential
    rw [e1, e2, mul_div_mul_right _ _ hx.ne', hsq, log_pow]
    field_simp
    ring
  · intro x y hxy
    have hx : x < 0 := by nlinarith [sq_nonneg y]
    have e1 : (x + b) ^ 2 + y ^ 2 = (D - 2 * b) * (-x) := by nlinarith [hb2]
    have e2 : (x - b) ^ 2 + y ^ 2 = (D + 2 * b) * (-x) := by nlinarith [hb2]
    unfold linePairPotential
    rw [e1, e2, mul_div_mul_right _ _ (by linarith : -x ≠ 0)]
    rw [show (D - 2 * b) / (D + 2 * b) = ((D + 2 * b) / (D - 2 * b))⁻¹ by rw [inv_div],
      log_inv, hsq, log_pow]
    field_simp
    ring

/-- **Derived (two-wire capacitance).** With `ε = ε₀ ε_r`, charge `λ` per unit length on one wire
and `−λ` on the other, `λ / (φ₊ − φ₋) = π ε₀ ε_r / arcosh(D/(2a))`. -/
theorem twoWire_derived {lam ε₀ εr D a : ℝ} (hlam : lam ≠ 0) (hε₀ : 0 < ε₀) (hεr : 0 < εr)
    (ha : 0 < a) (hD : 2 * a < D) :
    lam / (linePairPotential lam (ε₀ * εr) (sqrt ((D / 2) ^ 2 - a ^ 2)) (D / 2 + a) 0 -
      linePairPotential lam (ε₀ * εr) (sqrt ((D / 2) ^ 2 - a ^ 2)) (-(D / 2) - a) 0) =
      twoWireCapacitance ε₀ εr D a := by
  obtain ⟨hR, hL⟩ := linePair_onWires (lam := lam) (mul_pos hε₀ hεr) ha hD
  rw [hR _ _ (by ring), hL _ _ (by ring)]
  have hX : 1 < D / (2 * a) := by rw [one_lt_div (by positivity)]; exact hD
  have hac : 0 < arcosh (D / (2 * a)) := arcosh_pos hX
  unfold twoWireCapacitance
  field_simp
  ring

/-- `arcosh X − ln(2X) → 0` as `X → ∞`. -/
lemma arcosh_sub_log_tendsto : Tendsto (fun X => arcosh X - log (2 * X)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun X : ℝ => (X ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hs : Tendsto (fun X : ℝ => (1 + sqrt (1 - (X ^ 2)⁻¹)) / 2) atTop
      (𝓝 ((1 + sqrt (1 - 0)) / 2)) :=
    ((tendsto_const_nhds.add ((tendsto_const_nhds.sub hinv).sqrt)).div_const 2)
  simp only [sub_zero, sqrt_one] at hs
  norm_num at hs
  have hl := ((continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hs)
  rw [log_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 1] with X hX
  have hX0 : 0 < X := by linarith
  simp only [Function.comp, arcosh]
  rw [← log_div (by positivity) (by positivity)]
  congr 1
  have : sqrt (1 - (X ^ 2)⁻¹) = sqrt (X ^ 2 - 1) / X := by
    rw [show 1 - (X ^ 2)⁻¹ = (X ^ 2 - 1) / X ^ 2 by field_simp, sqrt_div' _ (by positivity),
      sqrt_sq hX0.le]
  rw [this]; field_simp

/-- **Wide-spacing limit.** `C / (π ε₀ ε_r / ln(D/a)) → 1` as `D → ∞`. -/
theorem twoWire_wide {ε₀ εr a : ℝ} (hε₀ : 0 < ε₀) (hεr : 0 < εr) (ha : 0 < a) :
    Tendsto (fun D => twoWireCapacitance ε₀ εr D a / (π * ε₀ * εr / log (D / a))) atTop
      (𝓝 1) := by
  have hX : Tendsto (fun D : ℝ => D / (2 * a)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have hd := arcosh_sub_log_tendsto.comp hX
  have hlog : Tendsto (fun D : ℝ => log (D / a)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const ha)
  have hq := hd.div_atTop hlog
  have h1 := ((tendsto_const_nhds (x := (1:ℝ))).add hq).inv₀ (by norm_num)
  rw [add_zero, inv_one] at h1
  apply h1.congr'
  filter_upwards [eventually_gt_atTop (2 * a)] with D hD
  have hD0 : 0 < D := by linarith
  have hla : 0 < log (D / a) := log_pos (by rw [one_lt_div ha]; linarith)
  have hX : 1 < D / (2 * a) := by rw [one_lt_div (by positivity)]; exact hD
  have hac : 0 < arcosh (D / (2 * a)) := arcosh_pos hX
  have e : log (2 * (D / (2 * a))) = log (D / a) := by congr 1; field_simp
  simp only [Function.comp, e, twoWireCapacitance]
  field_simp
  rw [show log (D / a) + (arcosh (D / (2 * a)) - log (D / a)) = arcosh (D / (2 * a)) by ring]
  exact div_self hac.ne'

/-- `sinh s / s → 1` as `s → 0`, `s ≠ 0`. -/
lemma sinh_div_tendsto : Tendsto (fun s => sinh s / s) (𝓝[≠] 0) (𝓝 1) := by
  have := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_sinh 0)
  rw [cosh_zero] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [slope, div_eq_inv_mul]

/-- **Nearly-touching limit.** `C / (π ε₀ ε_r / √((D − 2a)/a)) → 1` as `D → 2a⁺`. -/
theorem twoWire_touching {ε₀ εr a : ℝ} (hε₀ : 0 < ε₀) (hεr : 0 < εr) (ha : 0 < a) :
    Tendsto (fun D => twoWireCapacitance ε₀ εr D a / (π * ε₀ * εr / sqrt ((D - 2 * a) / a)))
      (𝓝[>] (2 * a)) (𝓝 1) := by
  -- `t = arcosh(D/2a) → 0⁺`
  have hX : Tendsto (fun D : ℝ => D / (2 * a)) (𝓝[>] (2 * a)) (𝓝[Ici 1] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun D : ℝ => D / (2 * a)) (𝓝 (2 * a)) (𝓝 (2 * a / (2 * a))) :=
        tendsto_id.div_const _
      rw [div_self (by positivity)] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with D hD
      exact (one_le_div (by positivity : (0:ℝ) < 2 * a)).2 (le_of_lt (show 2 * a < D from hD))
  have ht : Tendsto (fun D : ℝ => arcosh (D / (2 * a))) (𝓝[>] (2 * a)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (continuousOn_arcosh.continuousWithinAt (x := 1)
        (Set.mem_Ici.2 le_rfl)).tendsto.comp hX
      rw [arcosh_zero] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with D hD
      exact (arcosh_pos ((one_lt_div (by positivity : (0:ℝ) < 2 * a)).2 hD)).ne'
  have hhalf : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun t : ℝ => t / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
      rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_ne_zero ht two_ne_zero
  have hs := (sinh_div_tendsto.comp (hhalf.comp ht))
  have h1 := hs
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin] with D hD
  have hD : 2 * a < D := hD
  have hXg : 1 < D / (2 * a) := (one_lt_div (by positivity)).2 hD
  set t := arcosh (D / (2 * a)) with htdef
  have ht0 : 0 < t := arcosh_pos hXg
  have hc : cosh t = D / (2 * a) := cosh_arcosh hXg.le
  -- `(D − 2a)/a = 2 (cosh t − 1) = (2 sinh(t/2))²`
  have hsh : (D - 2 * a) / a = (2 * sinh (t / 2)) ^ 2 := by
    have h2 : cosh t = 1 + 2 * sinh (t / 2) ^ 2 := by
      have := cosh_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      rw [this, cosh_sq']; ring
    have : (D - 2 * a) / a = 2 * (cosh t - 1) := by rw [hc]; field_simp
    rw [this, h2]; ring
  have hsp : 0 < sinh (t / 2) := sinh_pos_iff.2 (by linarith)
  simp only [Function.comp, twoWireCapacitance]
  rw [← htdef, hsh, sqrt_sq (by positivity)]
  field_simp

/-! ## 2. Finite solenoid on its axis -/

/-- On-axis field of a circular loop of radius `a` carrying current `I`, at axial distance `z`:
`μ₀ I a² / (2 (a² + z²)^{3/2})`, written with `(a² + z²) √(a² + z²)` for `(a² + z²)^{3/2}`
(Griffiths, *Introduction to Electrodynamics*, 4th ed., Example 5.6). -/
def loopAxialField (μ₀ I a z : ℝ) : ℝ :=
  μ₀ * I * a ^ 2 / (2 * ((z ^ 2 + a ^ 2) * sqrt (z ^ 2 + a ^ 2)))

/-- The field on the axis of a solenoid of length `L`, radius `a`, `n` turns per length:
superposition of loops with current `n I ds` at positions `s ∈ [−L/2, L/2]`. -/
def solenoidField (μ₀ n I L a z : ℝ) : ℝ :=
  ∫ s in (-(L / 2))..(L / 2), loopAxialField μ₀ (n * I) a (z - s)

/-- Spec `finite-solenoid-axial-field`. -/
def solenoidAxial (μ₀ n I L a z : ℝ) : ℝ :=
  μ₀ * n * I / 2 * ((z + L / 2) / sqrt ((z + L / 2) ^ 2 + a ^ 2) -
    (z - L / 2) / sqrt ((z - L / 2) ^ 2 + a ^ 2))

/-- **Derived.** For `a > 0` the superposition integral equals the spec expression. -/
theorem solenoid_derived (μ₀ n I L : ℝ) {a : ℝ} (ha : 0 < a) (z : ℝ) :
    solenoidField μ₀ n I L a z = solenoidAxial μ₀ n I L a z := by
  set k := μ₀ * (n * I) / 2
  set G : ℝ → ℝ := fun s => -(k * ((z - s) / sqrt ((z - s) ^ 2 + a ^ 2)))
  have hpos : ∀ s : ℝ, 0 < (z - s) ^ 2 + a ^ 2 := fun s => by positivity
  have hG : ∀ s ∈ uIcc (-(L / 2)) (L / 2),
      HasDerivAt G (loopAxialField μ₀ (n * I) a (z - s)) s := by
    intro s _
    have hw : HasDerivAt (fun s : ℝ => z - s) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub z
    have hq : HasDerivAt (fun s : ℝ => (z - s) ^ 2 + a ^ 2) (2 * (z - s) * (-1)) s := by
      have := (hw.pow 2).add_const (a ^ 2)
      convert this using 1; simp
    have hr := hq.sqrt (hpos s).ne'
    have := ((hw.div hr (sqrt_pos.2 (hpos s)).ne').const_mul k).neg
    refine this.congr_deriv ?_
    have hS : sqrt ((z - s) ^ 2 + a ^ 2) ^ 2 = (z - s) ^ 2 + a ^ 2 := sq_sqrt (hpos s).le
    have hS0 : 0 < sqrt ((z - s) ^ 2 + a ^ 2) := sqrt_pos.2 (hpos s)
    unfold loopAxialField
    simp only [k]
    field_simp
    rw [hS]
    ring
  have hint : IntervalIntegrable (fun s => loopAxialField μ₀ (n * I) a (z - s)) MeasureTheory.volume
      (-(L / 2)) (L / 2) := by
    apply Continuous.intervalIntegrable
    have hd : ∀ s, 2 * (((z - s) ^ 2 + a ^ 2) * sqrt ((z - s) ^ 2 + a ^ 2)) ≠ 0 := fun s => by
      have h1 := hpos s
      have h2 := sqrt_pos.2 h1
      positivity
    exact Continuous.div (f := fun _ : ℝ => μ₀ * (n * I) * a ^ 2)
      (g := fun s : ℝ => 2 * (((z - s) ^ 2 + a ^ 2) * sqrt ((z - s) ^ 2 + a ^ 2)))
      continuous_const (by fun_prop) hd
  unfold solenoidField
  rw [integral_eq_sub_of_hasDerivAt hG hint]
  simp only [G, solenoidAxial, k]
  rw [show z - -(L / 2) = z + L / 2 by ring]
  ring

/-- `w / √(w² + a²) → 1` as `w → ∞`. -/
lemma tendsto_div_sqrt (a : ℝ) : Tendsto (fun w => w / sqrt (w ^ 2 + a ^ 2)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun w : ℝ => (w ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h : Tendsto (fun w : ℝ => (sqrt (1 + a ^ 2 * (w ^ 2)⁻¹))⁻¹) atTop
      (𝓝 (sqrt (1 + a ^ 2 * 0))⁻¹) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).sqrt).inv₀ (by simp)
  simp only [mul_zero, add_zero, sqrt_one, inv_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with w hw
  rw [show 1 + a ^ 2 * (w ^ 2)⁻¹ = (w ^ 2 + a ^ 2) / w ^ 2 by field_simp,
    sqrt_div' _ (by positivity), sqrt_sq hw.le, inv_div]

/-- **Long solenoid, centre.** `B(0) → μ₀ n I` as `L → ∞`. -/
theorem solenoid_centre (μ₀ n I a : ℝ) :
    Tendsto (fun L => solenoidAxial μ₀ n I L a 0) atTop (𝓝 (μ₀ * n * I)) := by
  have h := (tendsto_div_sqrt a).comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have := ((h.const_mul 2).const_mul (μ₀ * n * I / 2))
  rw [show μ₀ * n * I / 2 * (2 * 1) = μ₀ * n * I by ring] at this
  apply this.congr'
  filter_upwards with L
  simp only [Function.comp, id, solenoidAxial, zero_add, zero_sub]
  rw [show (-(L / 2)) ^ 2 = (L / 2) ^ 2 by ring]
  ring

/-- **Long solenoid, end.** `B(L/2) → μ₀ n I/2` as `L → ∞`. -/
theorem solenoid_end (μ₀ n I a : ℝ) :
    Tendsto (fun L => solenoidAxial μ₀ n I L a (L / 2)) atTop (𝓝 (μ₀ * n * I / 2)) := by
  have := ((tendsto_div_sqrt a).const_mul (μ₀ * n * I / 2))
  rw [mul_one] at this
  apply this.congr'
  filter_upwards with L
  simp only [solenoidAxial, sub_self, zero_div, sub_zero]
  rw [show L / 2 + L / 2 = L by ring]

/-! ## 3. Toroid of circular cross-section -/

/-- Spec `toroid-circular-section-inductance`: `μ N² (R − √(R² − a²))`. -/
def toroidInductance (μ N R a : ℝ) : ℝ := μ * N ^ 2 * (R - sqrt (R ^ 2 - a ^ 2))

/-- **Thin-section limit.** `L / (μ N² a²/(2R)) → 1` as `a → 0⁺`. -/
theorem toroid_thin {μ N R : ℝ} (hμ : μ ≠ 0) (hN : N ≠ 0) (hR : 0 < R) :
    Tendsto (fun a => toroidInductance μ N R a / (μ * N ^ 2 * a ^ 2 / (2 * R))) (𝓝[>] 0)
      (𝓝 1) := by
  have hc : ContinuousAt (fun a : ℝ => 2 * R / (R + sqrt (R ^ 2 - a ^ 2))) 0 := by
    have hden : (R + sqrt (R ^ 2 - (0:ℝ) ^ 2)) ≠ 0 := by
      rw [show R ^ 2 - (0:ℝ) ^ 2 = R ^ 2 by ring, sqrt_sq hR.le]; linarith
    exact ContinuousAt.div (f := fun _ : ℝ => 2 * R) (g := fun a : ℝ => R + sqrt (R ^ 2 - a ^ 2))
      continuousAt_const (by fun_prop) hden
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [show R ^ 2 - (0:ℝ) ^ 2 = R ^ 2 by ring, sqrt_sq hR.le,
    show 2 * R / (R + R) = 1 by field_simp; ring] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with a ha
  have ha0 : 0 < a := ha.1
  have hs : 0 ≤ R ^ 2 - a ^ 2 := by nlinarith [ha.2]
  have hS2 : sqrt (R ^ 2 - a ^ 2) ^ 2 = R ^ 2 - a ^ 2 := sq_sqrt hs
  have hS0 : 0 ≤ sqrt (R ^ 2 - a ^ 2) := sqrt_nonneg _
  have hden : 0 < R + sqrt (R ^ 2 - a ^ 2) := by linarith
  unfold toroidInductance
  rw [eq_div_iff (by positivity)]
  field_simp
  nlinarith [hS2]

end Stoodfast.Fields.EM.Lines

end

#print axioms Stoodfast.Fields.EM.Lines.linePotential_hasDerivAt
#print axioms Stoodfast.Fields.EM.Lines.linePair_onWires
#print axioms Stoodfast.Fields.EM.Lines.twoWire_derived
#print axioms Stoodfast.Fields.EM.Lines.twoWire_wide
#print axioms Stoodfast.Fields.EM.Lines.twoWire_touching
#print axioms Stoodfast.Fields.EM.Lines.solenoid_derived
#print axioms Stoodfast.Fields.EM.Lines.solenoid_centre
#print axioms Stoodfast.Fields.EM.Lines.solenoid_end
#print axioms Stoodfast.Fields.EM.Lines.toroid_thin
