/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Fields · fluids · linear water waves on a layer of finite depth (dispersion relation)

## The model

Linear potential theory. Small waves on still water of depth `h` under gravity `g`
are described by a velocity potential `φ(x, z, t)` (`z` upward, free surface at `z = 0`, bed at
`z = −h`) with

* Laplace's equation `φ_xx + φ_zz = 0` (incompressible irrotational flow);
* no flow through the bed, `φ_z = 0` at `z = −h`;
* the combined linearised free-surface condition `φ_tt + g φ_z = 0` at `z = 0`.

## References

H. Lamb, *Hydrodynamics*, 6th ed. (Cambridge, 1932), §228 (to check);
J. Lighthill, *Waves in Fluids* (Cambridge, 1978), §3.1–3.2 (to check);
P. K. Kundu, I. M. Cohen, D. R. Dowling, *Fluid Mechanics*, 6th ed. (2016), §8.2 (to check).

## Main results

For the travelling mode `φ = cosh(k(z + h)) cos(k x − ω t)` with `k, h, g, ω > 0`:
* `mode_laplace`, `mode_bed`: Laplace's equation holds everywhere and `φ_z = 0` on the bed;
* `mode_surface_iff` (main theorem): the free-surface condition holds at every `x, t` **iff**
  the phase speed `ω/k` equals the spec expression `√(g/k · tanh(k h))`.
* `phaseSpeed_shallow`: `c → √(g h)` as `k → 0⁺`.
* `phaseSpeed_deep`: `c → √(g/k)` as `h → ∞`.
* `phaseSpeed_standard`: the formula with the standard acceleration of gravity
  `g_n = 9.80665 m s⁻²` (the spec's `g_n`).

## Assumptions

Linear (small-amplitude) theory, inviscid irrotational flow, flat bed, no surface
tension (all part of the model above).

## Not proved

Nonlinear (Stokes) corrections; that every solution is a superposition of such
modes.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.WaterWaves

open Real Set Filter Topology

/-- Spec `water-wave-dispersion`: the phase speed `c = √(g/k · tanh(k h))`. -/
def phaseSpeed (g k h : ℝ) : ℝ := sqrt (g / k * tanh (k * h))

/-- The travelling mode `φ(x, z, t) = cosh(k(z + h)) cos(k x − ω t)`. -/
def mode (k h ω : ℝ) (x z t : ℝ) : ℝ := cosh (k * (z + h)) * cos (k * x - ω * t)

/-- `d/ds cos(a s + b) = −a sin(a s + b)`. -/
lemma deriv_cos_lin (a b : ℝ) :
    deriv (fun s => cos (a * s + b)) = fun s => -(a * sin (a * s + b)) := by
  funext s
  have := ((hasDerivAt_id' s).const_mul a |>.add_const b).cos
  rw [this.deriv]; ring

/-- `d/ds sin(a s + b) = a cos(a s + b)`. -/
lemma deriv_sin_lin (a b : ℝ) :
    deriv (fun s => sin (a * s + b)) = fun s => a * cos (a * s + b) := by
  funext s
  have := ((hasDerivAt_id' s).const_mul a |>.add_const b).sin
  rw [this.deriv]; ring

/-- `d/ds cosh(a s + b) = a sinh(a s + b)`. -/
lemma deriv_cosh_lin (a b : ℝ) :
    deriv (fun s => cosh (a * s + b)) = fun s => a * sinh (a * s + b) := by
  funext s
  have := ((hasDerivAt_id' s).const_mul a |>.add_const b).cosh
  rw [this.deriv]; ring

/-- `d/ds sinh(a s + b) = a cosh(a s + b)`. -/
lemma deriv_sinh_lin (a b : ℝ) :
    deriv (fun s => sinh (a * s + b)) = fun s => a * cosh (a * s + b) := by
  funext s
  have := ((hasDerivAt_id' s).const_mul a |>.add_const b).sinh
  rw [this.deriv]; ring

/-- Second derivatives of the mode in `x`, `z`, `t`. -/
lemma mode_xx (k h ω x z t : ℝ) :
    deriv (deriv (fun x => mode k h ω x z t)) x = -(k ^ 2) * mode k h ω x z t := by
  have e : (fun x => mode k h ω x z t) =
      fun x => cosh (k * (z + h)) * cos (k * x + (-(ω * t))) := by
    funext x; simp [mode, sub_eq_add_neg]
  rw [e]
  have e1 : deriv (fun x => cosh (k * (z + h)) * cos (k * x + -(ω * t))) =
      fun x => (-(k * cosh (k * (z + h)))) * sin (k * x + -(ω * t)) := by
    funext x; rw [deriv_const_mul _ (by fun_prop), deriv_cos_lin]; ring
  rw [e1, deriv_const_mul _ (by fun_prop), deriv_sin_lin]
  simp only [mode, sub_eq_add_neg]; ring

/-- `φ_z = k sinh(k(z + h)) cos(k x − ω t)`. -/
lemma mode_z (k h ω x z t : ℝ) :
    deriv (fun z => mode k h ω x z t) z = k * sinh (k * (z + h)) * cos (k * x - ω * t) := by
  have e : (fun z => mode k h ω x z t) =
      fun z => cos (k * x - ω * t) * cosh (k * z + k * h) := by
    funext z; simp only [mode]; ring_nf
  rw [e, deriv_const_mul _ (by fun_prop), deriv_cosh_lin]
  ring_nf

/-- `φ_zz = k² φ`. -/
lemma mode_zz (k h ω x z t : ℝ) :
    deriv (deriv (fun z => mode k h ω x z t)) z = k ^ 2 * mode k h ω x z t := by
  have e : deriv (fun z => mode k h ω x z t) =
      fun z => (k * cos (k * x - ω * t)) * sinh (k * z + k * h) := by
    funext z; rw [mode_z]; ring_nf
  rw [e, deriv_const_mul _ (by fun_prop), deriv_sinh_lin]
  simp only [mode]; ring_nf

/-- `φ_tt = −ω² φ`. -/
lemma mode_tt (k h ω x z t : ℝ) :
    deriv (deriv (fun t => mode k h ω x z t)) t = -(ω ^ 2) * mode k h ω x z t := by
  have e : (fun t => mode k h ω x z t) =
      fun t => cosh (k * (z + h)) * cos ((-ω) * t + k * x) := by
    funext t; simp only [mode]; ring_nf
  rw [e]
  have e1 : deriv (fun t => cosh (k * (z + h)) * cos ((-ω) * t + k * x)) =
      fun t => (ω * cosh (k * (z + h))) * sin ((-ω) * t + k * x) := by
    funext t; rw [deriv_const_mul _ (by fun_prop), deriv_cos_lin]; ring
  rw [e1, deriv_const_mul _ (by fun_prop), deriv_sin_lin]
  simp only [mode]; ring_nf

/-- **Laplace's equation** `φ_xx + φ_zz = 0` everywhere. -/
theorem mode_laplace (k h ω x z t : ℝ) :
    deriv (deriv (fun x => mode k h ω x z t)) x + deriv (deriv (fun z => mode k h ω x z t)) z
      = 0 := by
  rw [mode_xx, mode_zz]; ring

/-- **No flow through the bed** `φ_z = 0` at `z = −h`. -/
theorem mode_bed (k h ω x t : ℝ) : deriv (fun z => mode k h ω x z t) (-h) = 0 := by
  rw [mode_z]; simp

/-- **Main theorem (dispersion relation).** For `k, h, g, ω > 0` the travelling mode satisfies the
free-surface condition `φ_tt + g φ_z = 0` at `z = 0` for every `x` and `t` if and only if its
phase speed `ω / k` equals `√(g/k · tanh(k h))`. -/
theorem mode_surface_iff {g k h ω : ℝ} (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) (hω : 0 < ω) :
    (∀ x t, deriv (deriv (fun t => mode k h ω x 0 t)) t + g * deriv (fun z => mode k h ω x z t) 0
      = 0) ↔ ω / k = phaseSpeed g k h := by
  have hc : 0 < cosh (k * h) := cosh_pos _
  have hth : tanh (k * h) = sinh (k * h) / cosh (k * h) := tanh_eq_sinh_div_cosh _
  have hsurf : ∀ x t, deriv (deriv (fun t => mode k h ω x 0 t)) t +
      g * deriv (fun z => mode k h ω x z t) 0 =
      (g * k * sinh (k * h) - ω ^ 2 * cosh (k * h)) * cos (k * x - ω * t) := by
    intro x t
    rw [mode_tt, mode_z]; simp only [mode, zero_add]; ring
  have hthpos : 0 < tanh (k * h) := by
    rw [hth]; exact div_pos (sinh_pos_iff.2 (by positivity)) hc
  have key : ω / k = phaseSpeed g k h ↔ ω ^ 2 = g * k * tanh (k * h) := by
    unfold phaseSpeed
    rw [eq_comm, sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    rw [div_pow]
    constructor
    · intro h; field_simp at h; linarith
    · intro h; field_simp; linarith
  rw [key]
  constructor
  · intro H
    have := H 0 0
    rw [hsurf] at this
    simp only [mul_zero, sub_zero, cos_zero, mul_one] at this
    rw [hth]; field_simp; linarith
  · intro hω2 x t
    rw [hsurf, hth] at *
    rw [hω2]
    field_simp
    ring

/-! ## Limits -/

/-- `tanh` has slope `1` at `0`. -/
lemma tanh_hasDerivAt_zero : HasDerivAt tanh 1 0 := by
  have h : tanh = fun x => sinh x / cosh x := by funext x; exact tanh_eq_sinh_div_cosh x
  rw [h]
  have := (hasDerivAt_sinh 0).div (hasDerivAt_cosh 0) (cosh_pos 0).ne'
  convert this using 1
  simp

/-- **Shallow-water limit.** `c → √(g h)` as `k → 0⁺`. -/
theorem phaseSpeed_shallow (g : ℝ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun k => phaseSpeed g k h) (𝓝[>] 0) (𝓝 (sqrt (g * h))) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 tanh_hasDerivAt_zero
  have hkh : Tendsto (fun k : ℝ => k * h) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun k : ℝ => k * h) (𝓝 0) (𝓝 (0 * h)) := tendsto_id.mul_const h
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact (mul_pos (show (0:ℝ) < k from hk) hh).ne'
  have h1 := (hs.comp hkh).const_mul (g * h)
  rw [mul_one] at h1
  have h2 := h1.sqrt
  apply h2.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk : 0 < k := hk
  simp only [Function.comp, slope, vsub_eq_sub, smul_eq_mul, sub_zero, tanh_zero, phaseSpeed]
  congr 1
  field_simp

/-- `tanh x → 1` as `x → ∞`. -/
lemma tendsto_tanh_atTop : Tendsto tanh atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => exp (-(2 * x))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub he |>.div
    ((tendsto_const_nhds (x := (1:ℝ))).add he) (by norm_num)
  simp only [sub_zero, add_zero, div_one] at h
  apply h.congr'
  filter_upwards with x
  simp only [Pi.div_apply]
  rw [tanh_eq]
  have h1 : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; ring_nf
  have h2 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  rw [h1]
  field_simp
  have hx : 0 < exp x := exp_pos x
  nlinarith [h2]

/-- **Deep-water limit.** `c → √(g/k)` as `h → ∞`. -/
theorem phaseSpeed_deep (g : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun h => phaseSpeed g k h) atTop (𝓝 (sqrt (g / k))) := by
  have h1 := (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hk)).const_mul (g / k)
  rw [mul_one] at h1
  exact h1.sqrt

/-- The spec with the standard acceleration of gravity `g_n = 9.80665 m s⁻²`
(BIPM *SI Brochure*, 9th ed.; the value in `Stoodfast.Units.Constants`). -/
theorem phaseSpeed_standard (k h : ℝ) :
    phaseSpeed (Stoodfast.SI.g_n.val : ℝ) k h = sqrt (9.80665 / k * tanh (k * h)) := by
  simp [phaseSpeed, Stoodfast.SI.g_n]
  norm_num

end Stoodfast.Fields.Fluids.WaterWaves

end

#print axioms Stoodfast.Fields.Fluids.WaterWaves.mode_laplace
#print axioms Stoodfast.Fields.Fluids.WaterWaves.mode_bed
#print axioms Stoodfast.Fields.Fluids.WaterWaves.mode_surface_iff
#print axioms Stoodfast.Fields.Fluids.WaterWaves.phaseSpeed_shallow
#print axioms Stoodfast.Fields.Fluids.WaterWaves.phaseSpeed_deep
