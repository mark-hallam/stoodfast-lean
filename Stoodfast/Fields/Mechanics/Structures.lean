/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Mechanics specs from elasticity of structures: Lamé cylinder, secant formula, rotating
# disk, Belleville spring, Saint-Venant torsion of a rectangle

## Main results

Spec `lame-thick-walled-cylinder` (derived):
* `lame_equilibrium`: the Lamé stresses `σ_r = A − B/r²`, `σ_θ = A + B/r²` satisfy radial
  equilibrium `dσ_r/dr + (σ_r − σ_θ)/r = 0`.
* `lame_bore_hoop`: the boundary conditions `σ_r(a) = −p`, `σ_r(a + t) = 0` fix `A`, `B`
  uniquely, and then `σ_θ(a) = p*((a + t)**2 + a**2)/((a + t)**2 - a**2)`.
* `lame_thin`: thin wall, `σ/(p a/t) → 1` as `t → 0⁺`.
* `lame_thick`: thick wall, `σ → p` as `t → ∞`.

Spec `secant-formula-eccentric-column` (derived):
* `secant_deflection_solves`: the deflection `y = e (cos(k(x − L/2))/cos(kL/2) − 1)`,
  `k² = P/(E I)`, solves the beam-column equation `E I y'' + P (y + e) = 0` with
  `y(0) = y(L) = 0`.
* `secant_stress`: the peak moment `P (e + y(L/2)) = P e / cos(kL/2)` and `σ = P/A + M c/I`
  with `I = A r²` give the spec's `P/A*(1 + e*c/r**2/cos(L/(2*r)*sqrt(P/(E_m*A))))`.
* `secant_small_load`: `σ/(P/A (1 + e c/r²)) → 1` as `P → 0⁺`.
* `secant_no_eccentricity`: `σ → P/A` as `e → 0`.

Spec `rotating-disk-stress` (limits):
* `disk_thin_ring`: the spec's hoop stress tends to the thin-ring value `ρ ω² b² s²` as
  `(α, s) → (1, 1)`.
* `disk_pinhole`: it tends to the solid-disk field as `α → 0`.

Spec `belleville-spring-load` (limits):
* `belleville_small`: the ratio of the spec's load to its small-deflection (linear-rate) form
  tends to 1 as `δ → 0`.

Spec `saint-venant-rectangular-torsion` (limits):
* `sv_thin_strip`: the torsion constant divided by `a b³/3` tends to 1 as `a → ∞`
  (thin strip).

## Assumptions

Linear elasticity results quoted by the specs: the Lamé stress family, the
pin-ended beam-column equation with end moment `P e`, the rotating-disk and Almen–László and
Saint-Venant series formulas.

## Not proved

The plane-elasticity derivations of the rotating-disk, Belleville and
Saint-Venant formulas; the thin-strip end correction with `ζ(5)`.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology

/-! ## `lame-thick-walled-cylinder` -/

/-- **Radial equilibrium of the Lamé field.** For `σ_r = A − B/r²`, `σ_θ = A + B/r²`,
`dσ_r/dr + (σ_r − σ_θ)/r = 0` at every `r > 0` (G. Lamé, *Leçons sur la théorie
mathématique de l'élasticité des corps solides* (1852); S. P. Timoshenko and J. N. Goodier,
*Theory of Elasticity*, 3rd ed., §28, to check). -/
theorem lame_equilibrium (A B : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => A - B / r ^ 2) (2 * B / r ^ 3) r ∧
      2 * B / r ^ 3 + ((A - B / r ^ 2) - (A + B / r ^ 2)) / r = 0 := by
  constructor
  · have h := (hasDerivAt_const r A).sub ((hasDerivAt_const r B).div (hasDerivAt_pow 2 r)
      (pow_ne_zero 2 hr.ne'))
    refine h.congr_deriv ?_
    field_simp; ring
  · field_simp; ring

/-- **Spec `lame-thick-walled-cylinder`, derived.** With bore `a > 0`, wall `t > 0`, the
boundary conditions `σ_r(a) = −p`, `σ_r(a + t) = 0` hold iff
`A = p a²/((a + t)² − a²)`, `B = p a² (a + t)²/((a + t)² − a²)`, and then the bore hoop stress is
`p((a + t)² + a²)/((a + t)² − a²)`. -/
theorem lame_bore_hoop {p a t A B : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h1 : A - B / a ^ 2 = -p) (h2 : A - B / (a + t) ^ 2 = 0) :
    A = p * a ^ 2 / ((a + t) ^ 2 - a ^ 2) ∧ B = p * a ^ 2 * (a + t) ^ 2 / ((a + t) ^ 2 - a ^ 2) ∧
      A + B / a ^ 2 = p * ((a + t) ^ 2 + a ^ 2) / ((a + t) ^ 2 - a ^ 2) := by
  have hd : 0 < (a + t) ^ 2 - a ^ 2 := by nlinarith
  have hb : 0 < a + t := by linarith
  have hB : B = A * (a + t) ^ 2 := by field_simp at h2; linarith
  rw [hB] at h1
  have hA : A = p * a ^ 2 / ((a + t) ^ 2 - a ^ 2) := by
    rw [eq_div_iff hd.ne']; field_simp at h1; linarith
  refine ⟨hA, by rw [hB, hA]; ring, ?_⟩
  rw [hB, hA]; field_simp; ring

/-- The spec's bore hoop stress. -/
def lameHoop (p a t : ℝ) : ℝ := p * ((a + t) ^ 2 + a ^ 2) / ((a + t) ^ 2 - a ^ 2)

/-- **Limit "thin wall".** `σ/(p a/t) → 1` as `t → 0⁺` (`a, p > 0`). -/
theorem lame_thin {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    Tendsto (fun t => lameHoop p a t / (p * a / t)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => ((a + t) ^ 2 + a ^ 2) / (a * (2 * a + t))) (𝓝 0)
      (𝓝 (((a + 0) ^ 2 + a ^ 2) / (a * (2 * a + 0)))) := by
    apply ContinuousAt.tendsto
    exact ContinuousAt.div (f := fun t : ℝ => (a + t) ^ 2 + a ^ 2)
      (g := fun t : ℝ => a * (2 * a + t)) (by fun_prop) (by fun_prop)
      (by simp only [add_zero]; positivity)
  rw [show ((a + 0) ^ 2 + a ^ 2) / (a * (2 * a + 0)) = 1 by field_simp; ring] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0:ℝ) < t := ht
  unfold lameHoop
  have : (a + t) ^ 2 - a ^ 2 = t * (2 * a + t) := by ring
  rw [this]
  field_simp

/-- **Limit "very thick wall".** `σ → p` as `t → ∞`. -/
theorem lame_thick {p a : ℝ} (ha : 0 < a) : Tendsto (fun t => lameHoop p a t) atTop (𝓝 p) := by
  -- σ = p (1 + 2a²/((a+t)² − a²)) and the denominator → ∞
  have hden : Tendsto (fun t : ℝ => (a + t) ^ 2 - a ^ 2) atTop atTop := by
    have : Tendsto (fun t : ℝ => t * (2 * a + t)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_left _ _ tendsto_id)
    apply this.congr; intro t; ring
  have := (tendsto_const_nhds (x := 2 * a ^ 2)).div_atTop hden |>.const_add 1 |>.const_mul p
  rw [add_zero, mul_one] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  unfold lameHoop
  have : (a + t) ^ 2 - a ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-! ## `secant-formula-eccentric-column` -/

/-- **The beam-column deflection solves its equation.** With `k² = P/(E I)` and
`cos(kL/2) ≠ 0`, `y(x) = e (cos(k(x − L/2))/cos(kL/2) − 1)` satisfies
`E I y''(x) + P (y(x) + e) = 0` and `y(0) = y(L) = 0` (S. P. Timoshenko and J. M. Gere,
*Theory of Elastic Stability*, 2nd ed., §1.9, to check). -/
theorem secant_deflection_solves {E I P e L k : ℝ} (hEI : E * I ≠ 0) (hk : k ^ 2 = P / (E * I))
    (hc : cos (k * L / 2) ≠ 0) (x : ℝ) :
    let y := fun x => e * (cos (k * (x - L / 2)) / cos (k * L / 2) - 1)
    HasDerivAt y (-(e * k) * sin (k * (x - L / 2)) / cos (k * L / 2)) x ∧
    HasDerivAt (fun x => -(e * k) * sin (k * (x - L / 2)) / cos (k * L / 2))
      (-(e * k ^ 2) * cos (k * (x - L / 2)) / cos (k * L / 2)) x ∧
    E * I * (-(e * k ^ 2) * cos (k * (x - L / 2)) / cos (k * L / 2)) + P * (y x + e) = 0 ∧
    y 0 = 0 ∧ y L = 0 := by
  intro y
  have hlin : HasDerivAt (fun x => k * (x - L / 2)) k x := by
    simpa using ((hasDerivAt_id x).sub_const (L / 2)).const_mul k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := ((((hasDerivAt_cos _).comp x hlin).div_const (cos (k * L / 2))).sub_const 1).const_mul
      e
    refine h.congr_deriv ?_
    field_simp
  · have h := (((hasDerivAt_sin _).comp x hlin).const_mul (-(e * k))).div_const (cos (k * L / 2))
    refine h.congr_deriv ?_
    ring
  · simp only [y]
    have hE : E ≠ 0 := left_ne_zero_of_mul hEI
    have hI : I ≠ 0 := right_ne_zero_of_mul hEI
    rw [hk]; field_simp; ring
  · simp only [y]
    rw [show k * (0 - L / 2) = -(k * L / 2) by ring, cos_neg, div_self hc]; ring
  · simp only [y]
    rw [show k * (L - L / 2) = k * L / 2 by ring, div_self hc]; ring

/-- The spec's peak stress. -/
def secantStress (P A e c r L Em : ℝ) : ℝ :=
  P / A * (1 + e * c / r ^ 2 / cos (L / (2 * r) * √(P / (Em * A))))

-- the statement is kept stable; an unused hypothesis stays in the signature
set_option linter.unusedVariables false in
/-- **Spec `secant-formula-eccentric-column`, derived.** With `I = A r²`,
`k = √(P/(E A r²))`, the peak moment `P (e + y(L/2)) = P e/cos(kL/2)` at mid-height gives the
extreme-fibre stress `P/A + M c/I`, which is the spec's expression. -/
theorem secant_stress {P A e c r L Em : ℝ} (hA : 0 < A) (hr : 0 < r) (hP : 0 ≤ P) (hE : 0 < Em)
    (hc : cos (√(P / (Em * (A * r ^ 2))) * L / 2) ≠ 0) :
    let k := √(P / (Em * (A * r ^ 2)))
    let y := fun x => e * (cos (k * (x - L / 2)) / cos (k * L / 2) - 1)
    P / A + P * (e + y (L / 2)) * c / (A * r ^ 2) = secantStress P A e c r L Em := by
  intro k y
  have hk : k * L / 2 = L / (2 * r) * √(P / (Em * A)) := by
    simp only [k]
    rw [show P / (Em * (A * r ^ 2)) = P / (Em * A) / r ^ 2 by field_simp,
      sqrt_div' _ (by positivity), sqrt_sq hr.le]
    field_simp
  simp only [y]
  rw [show k * (L / 2 - L / 2) = 0 by ring, cos_zero]
  unfold secantStress
  rw [← hk]
  field_simp
  ring

-- the statement is kept stable; an unused hypothesis stays in the signature
set_option linter.unusedVariables false in
/-- **Limit "small load".** `σ/(P/A (1 + e c/r²)) → 1` as `P → 0⁺` (`e c ≥ 0`). -/
theorem secant_small_load {A e c r L Em : ℝ} (hA : 0 < A) (hr : 0 < r) (hE : 0 < Em)
    (hec : 0 ≤ e * c) :
    Tendsto (fun P => secantStress P A e c r L Em / (P / A * (1 + e * c / r ^ 2))) (𝓝[>] 0)
      (𝓝 1) := by
  have hpos : 0 < 1 + e * c / r ^ 2 := by have := div_nonneg hec (sq_nonneg r); linarith
  have h : Tendsto (fun P : ℝ => (1 + e * c / r ^ 2 / cos (L / (2 * r) * √(P / (Em * A)))) /
      (1 + e * c / r ^ 2)) (𝓝 0)
      (𝓝 ((1 + e * c / r ^ 2 / cos (L / (2 * r) * √(0 / (Em * A)))) / (1 + e * c / r ^ 2))) := by
    apply ContinuousAt.tendsto
    apply ContinuousAt.div _ continuousAt_const hpos.ne'
    apply continuousAt_const.add
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    simp
  rw [show (1 + e * c / r ^ 2 / cos (L / (2 * r) * √(0 / (Em * A)))) / (1 + e * c / r ^ 2) = 1 by
    simp only [zero_div, sqrt_zero, mul_zero, cos_zero, div_one]; field_simp] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with P hP
  have hP' : (0:ℝ) < P := hP
  unfold secantStress
  field_simp

/-- **Limit "vanishing eccentricity".** `σ → P/A` as `e → 0`. -/
theorem secant_no_eccentricity (P A c r L Em : ℝ) :
    Tendsto (fun e => secantStress P A e c r L Em) (𝓝 0) (𝓝 (P / A)) := by
  have : Tendsto (fun e => secantStress P A e c r L Em) (𝓝 0)
      (𝓝 (secantStress P A 0 c r L Em)) := by
    apply Continuous.tendsto
    unfold secantStress
    fun_prop
  simpa [secantStress] using this

/-! ## `rotating-disk-stress` -/

/-- The spec's hoop stress of a rotating annular disk
`(3+nu)/8*rho*omega**2*b**2*(1 + alpha**2 + alpha**2/s**2 - (1+3*nu)/(3+nu)*s**2)`
(Timoshenko & Goodier, *Theory of Elasticity*, §32, to check). -/
def diskHoop (ρ ω b α s ν : ℝ) : ℝ :=
  (3 + ν) / 8 * ρ * ω ^ 2 * b ^ 2 * (1 + α ^ 2 + α ^ 2 / s ^ 2 - (1 + 3 * ν) / (3 + ν) * s ^ 2)

/-- **Limit "thin ring".** As the bore ratio `α` and the position `s` both tend to 1, the hoop
stress minus `ρ ω² b² s²` tends to 0 (`ν ≠ −3`). -/
theorem disk_thin_ring {ρ ω b ν : ℝ} (hν : 3 + ν ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => diskHoop ρ ω b p.1 p.2 ν - ρ * ω ^ 2 * b ^ 2 * p.2 ^ 2)
      (𝓝 (1, 1)) (𝓝 0) := by
  -- near (1, 1), α²/s² is continuous too: use it directly
  have hc2 : ContinuousAt (fun p : ℝ × ℝ => diskHoop ρ ω b p.1 p.2 ν -
      ρ * ω ^ 2 * b ^ 2 * p.2 ^ 2) (1, 1) := by
    unfold diskHoop
    fun_prop (disch := norm_num)
  have h2 := hc2.tendsto
  have hv2 : diskHoop ρ ω b (1, 1).1 (1, 1).2 ν - ρ * ω ^ 2 * b ^ 2 * (1, 1).2 ^ 2 = 0 := by
    unfold diskHoop; simp only; field_simp; ring
  rwa [hv2] at h2

/-- **Limit "pinhole bore".** As `α → 0` at a fixed position `s ≠ 0`, the hoop stress tends to
the solid-disk field `(3+nu)/8*rho*omega**2*b**2*(1 - (1+3*nu)/(3+nu)*s**2)`. -/
theorem disk_pinhole (ρ ω b s ν : ℝ) :
    Tendsto (fun α => diskHoop ρ ω b α s ν) (𝓝 0)
      (𝓝 ((3 + ν) / 8 * ρ * ω ^ 2 * b ^ 2 * (1 - (1 + 3 * ν) / (3 + ν) * s ^ 2))) := by
  have : Tendsto (fun α => diskHoop ρ ω b α s ν) (𝓝 0) (𝓝 (diskHoop ρ ω b 0 s ν)) := by
    apply Continuous.tendsto; unfold diskHoop; fun_prop
  simpa [diskHoop] using this

/-! ## `belleville-spring-load` -/

/-- The spec's Almen–László load (J. O. Almen and A. László, Trans. ASME 58, 305 (1936)). -/
def bellevilleLoad (Ey δ h t D d ν : ℝ) : ℝ :=
  4 * Ey * δ * ((h - δ) * (h - δ / 2) * t + t ^ 3) * π * ((D / d) / (D / d - 1)) ^ 2 *
    ((D / d + 1) / (D / d - 1) - 2 / log (D / d)) / ((1 - ν ^ 2) * D ^ 2)

/-- **Spec `belleville-spring-load`, limit "small deflection".** The load divided by the
linear-rate form (`(h - δ)(h - δ/2)` replaced by `h²`) tends to 1 as `δ → 0`, `δ ≠ 0`, provided
the common factor `C` of both is non-zero. -/
theorem belleville_small {Ey h t D d ν : ℝ} (ht : 0 < t)
    (hC : 4 * Ey * π * ((D / d) / (D / d - 1)) ^ 2 * ((D / d + 1) / (D / d - 1) - 2 / log (D / d)) /
      ((1 - ν ^ 2) * D ^ 2) ≠ 0) :
    Tendsto (fun δ => bellevilleLoad Ey δ h t D d ν /
      (4 * Ey * δ * (h ^ 2 * t + t ^ 3) * π * ((D / d) / (D / d - 1)) ^ 2 *
        ((D / d + 1) / (D / d - 1) - 2 / log (D / d)) / ((1 - ν ^ 2) * D ^ 2))) (𝓝[≠] 0) (𝓝 1) := by
  set C := 4 * Ey * π * ((D / d) / (D / d - 1)) ^ 2 *
      ((D / d + 1) / (D / d - 1) - 2 / log (D / d)) / ((1 - ν ^ 2) * D ^ 2) with hCdef
  have hq : 0 < h ^ 2 * t + t ^ 3 := by positivity
  have h1 : Tendsto (fun δ : ℝ => ((h - δ) * (h - δ / 2) * t + t ^ 3) / (h ^ 2 * t + t ^ 3)) (𝓝 0)
      (𝓝 (((h - 0) * (h - 0 / 2) * t + t ^ 3) / (h ^ 2 * t + t ^ 3))) := by
    apply Continuous.tendsto; fun_prop
  rw [show ((h - 0) * (h - 0 / 2) * t + t ^ 3) / (h ^ 2 * t + t ^ 3) = 1 by
    field_simp; ring] at h1
  apply (h1.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : δ ≠ 0 := hδ
  have e1 : bellevilleLoad Ey δ h t D d ν = C * δ * ((h - δ) * (h - δ / 2) * t + t ^ 3) := by
    unfold bellevilleLoad; rw [hCdef]; ring
  have e2 : 4 * Ey * δ * (h ^ 2 * t + t ^ 3) * π * ((D / d) / (D / d - 1)) ^ 2 *
      ((D / d + 1) / (D / d - 1) - 2 / log (D / d)) / ((1 - ν ^ 2) * D ^ 2) =
      C * δ * (h ^ 2 * t + t ^ 3) := by rw [hCdef]; ring
  rw [e1, e2]
  field_simp

/-! ## `saint-venant-rectangular-torsion` -/

/-- The Saint-Venant series term. -/
def svTerm (a b : ℝ) (n : ℕ) : ℝ := tanh ((2 * n + 1) * π * a / (2 * b)) / (2 * n + 1) ^ 5

/-- For `a ≥ 0` and `b > 0`, every term of the Saint-Venant series is non-negative. -/
theorem svTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (n : ℕ) : 0 ≤ svTerm a b n := by
  unfold svTerm
  apply div_nonneg _ (by positivity)
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.2 (by positivity)) (cosh_pos _).le

/-- The `n`-th Saint-Venant term is at most `1/(n + 1)⁵`. -/
theorem svTerm_le {a b : ℝ} (n : ℕ) : svTerm a b n ≤ 1 / ((n:ℝ) + 1) ^ 5 := by
  unfold svTerm
  have ht : tanh ((2 * n + 1) * π * a / (2 * b)) ≤ 1 := by
    rw [tanh_eq_sinh_div_cosh, div_le_one (cosh_pos _)]
    exact (sinh_lt_cosh _).le
  have hp : ((n:ℝ) + 1) ^ 5 ≤ (2 * n + 1) ^ 5 := by
    apply pow_le_pow_left₀ (by positivity); linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  calc tanh ((2 * n + 1) * π * a / (2 * b)) / (2 * n + 1) ^ 5 ≤ 1 / (2 * n + 1) ^ 5 :=
        div_le_div_of_nonneg_right ht (by positivity)
    _ ≤ 1 / ((n:ℝ) + 1) ^ 5 := one_div_le_one_div_of_le (by positivity) hp

/-- The bounding series `∑ 1/(n + 1)⁵` is summable. -/
theorem summable_bound : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ 5) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 5))
  simpa using this

/-- The spec's torsion constant
`a*b**3*(1/3 - 64/pi**5*(b/a)*nsum(tanh((2*n+1)*pi*a/(2*b))/(2*n+1)**5, n, 0, oo))`
(A. J. C. B. de Saint-Venant (1856); Timoshenko & Goodier, §109, to check). -/
def svTorsion (a b : ℝ) : ℝ := a * b ^ 3 * (1 / 3 - 64 / π ^ 5 * (b / a) * ∑' n, svTerm a b n)

/-- **Spec `saint-venant-rectangular-torsion`, limit "thin strip".** For fixed `b > 0`,
`J/(a b³/3) → 1` as `a → ∞`. -/
theorem sv_thin_strip {b : ℝ} (hb : 0 < b) :
    Tendsto (fun a => svTorsion a b / (a * b ^ 3 / 3)) atTop (𝓝 1) := by
  set S := ∑' n : ℕ, 1 / ((n:ℝ) + 1) ^ 5
  -- 0 ≤ Σ svTerm ≤ S, so (b/a) Σ → 0
  have hsum : ∀ a, 0 ≤ a → 0 ≤ ∑' n, svTerm a b n ∧ ∑' n, svTerm a b n ≤ S := by
    intro a ha
    have hs : Summable (svTerm a b) :=
      Summable.of_nonneg_of_le (svTerm_nonneg ha hb) (fun n => svTerm_le n) summable_bound
    exact ⟨tsum_nonneg (svTerm_nonneg ha hb),
      hs.tsum_le_tsum (fun n => svTerm_le n) summable_bound⟩
  have hba : Tendsto (fun a : ℝ => b / a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hprod : Tendsto (fun a => b / a * ∑' n, svTerm a b n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (hba.mul_const S |> fun h => by simpa using h)
    · filter_upwards [eventually_gt_atTop 0] with a ha
      exact mul_nonneg (div_nonneg hb.le ha.le) (hsum a ha.le).1
    · filter_upwards [eventually_gt_atTop 0] with a ha
      exact mul_le_mul_of_nonneg_left (hsum a ha.le).2 (div_nonneg hb.le ha.le)
  have := ((hprod.const_mul (64 / π ^ 5)).const_sub (1 / 3)).mul_const 3
  rw [mul_zero, sub_zero, show (1 / 3 : ℝ) * 3 = 1 by norm_num] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with a ha
  unfold svTorsion
  field_simp

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.lame_equilibrium
#print axioms Stoodfast.Fields.Mechanics.lame_bore_hoop
#print axioms Stoodfast.Fields.Mechanics.lame_thin
#print axioms Stoodfast.Fields.Mechanics.lame_thick
#print axioms Stoodfast.Fields.Mechanics.secant_deflection_solves
#print axioms Stoodfast.Fields.Mechanics.secant_stress
#print axioms Stoodfast.Fields.Mechanics.secant_small_load
#print axioms Stoodfast.Fields.Mechanics.secant_no_eccentricity
#print axioms Stoodfast.Fields.Mechanics.disk_thin_ring
#print axioms Stoodfast.Fields.Mechanics.disk_pinhole
#print axioms Stoodfast.Fields.Mechanics.belleville_small
#print axioms Stoodfast.Fields.Mechanics.sv_thin_strip
