/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Force to extend a freely jointed chain (feasibility formalisation)

**What the formula says.** A polymer is modelled as a freely jointed chain: `N` rigid
segments of length `b` (the Kuhn length), each pointing in an independent, uniformly
random direction, pulled by a force `f` at temperature `T`. Its mean extension is
`⟨x⟩ = N b · L(f b/(k T))`, where `L(y) = coth y − 1/y` is the Langevin function. The
spec inverts this: the force that holds the chain at fractional extension
`u = ⟨x⟩/(N b)` is `f = (k T / b) · L⁻¹(u)`.

## Main results

No `sorry`, no new axioms.

* `integral_exp_mul`, `segmentZ_eq`: `∫_{-1}^{1} e^{y t} dt = 2 sinh(y)/y` (y ≠ 0), so the
  one-segment partition function `∫ exp(β f b cos θ) dΩ` is `4π sinh(y)/y`, `y = β f b`.
* `meanExtension_eq`: the mean extension, *defined* as `(1/β) ∂ ln Z_N/∂f` with
  `Z_N = z^N` (independent segments), equals `N b L(β f b)` (for `f ≠ 0`).
* `langevin_strictMonoOn`, `langevin_pos`, `langevin_lt_one`, `langevin_bijOn`:
  `L` is strictly increasing on `(0, ∞)` and maps `(0, ∞)` one-to-one *onto* `(0, 1)`. So
  `L⁻¹(u)` is well defined for every `u ∈ (0, 1)`: this is the well-posedness of the spec.
* `meanExtension_fjcForce`, `force_unique`: the spec's force
  `f = (kT/b) L⁻¹(u)` produces mean extension exactly `N b u`, and it is the only positive
  force that does.
* `langevin_lt_third`, `langevin_le_self` (partial): `0 < L(y) < y/3` (and `≤ y`) for
  `y > 0`, so `L(y) → 0` as `y → 0⁺` and `L` never exceeds the Gaussian-spring line.
  The matching lower bound, i.e. the asymptotic `L(y) ~ y/3`, is NOT proved.
* `dim_fb_over_kT`, `dim_kT_over_b`: `f b/(k T)` is dimensionless and `k T / b` is a
  force.

## Assumptions

As definitions or hypotheses, never axioms: segment orientations
independent and uniform on the sphere, with the solid-angle element `dΩ = dφ d(cos θ)`
(the `φ` integral gives `2π`, written into the definition); Boltzmann weight
`exp(β f b cos θ)` for a segment at angle `θ` to the force (potential energy `−f b cos θ`);
`Z_N = z^N`; `⟨x⟩ = (1/β) ∂ ln Z_N/∂f` (the fixed-force, Gibbs ensemble); `β = 1/(k T)`;
positivity of `k, T, b`.

## Not proved

The surface integral over the sphere itself (it is reduced by hand
to the integral over `cos θ` in the definition); that a fixed-force ensemble gives the same
force–extension curve as a fixed-extension one (true only for long chains); the
small-extension asymptotic `L(y) ~ y/3`, the near-full-extension law `f ≈ kT/(b(1−u))`, and
any numerical value. Real polymers (excluded volume, bending stiffness) are outside the model.

## References

* P. Langevin, "Magnétisme et théorie des électrons", Ann. Chim. Phys. 5, 70 (1905) —
  the function `coth y − 1/y` (for paramagnetism) — to check page numbers.
* W. Kuhn and F. Grün, Kolloid-Zeitschrift 101, 248–271 (1942) — the inverse-Langevin
  force law for the freely jointed chain.
* M. Rubinstein and R. H. Colby, *Polymer Physics* (Oxford University Press, 2003),
  ch. 2 (ideal chains, freely jointed chain) — to check the exact section on the
  force–extension (Langevin) relation.
* L. R. G. Treloar, *The Physics of Rubber Elasticity*, 3rd ed. (Oxford, 1975) — to check.
-/

noncomputable section

namespace Stoodfast.Feasibility.Biology

open Real Filter Topology Set

/-! ## Definitions -/

/-- The Langevin function `L(y) = coth y − 1/y` (Langevin 1905). -/
def langevin (y : ℝ) : ℝ := cosh y / sinh y - 1 / y

/-- One-segment partition function `z = ∫_{sphere} exp(β f b cos θ) dΩ`, with
`dΩ = dφ d(cos θ)`; the `φ` integral (`2π`) is done by hand, leaving the integral over
`t = cos θ ∈ [−1, 1]`. -/
def segmentZ (β f b : ℝ) : ℝ := 2 * π * ∫ t in (-1 : ℝ)..1, exp (β * f * b * t)

/-- Partition function of `N` independent segments, `Z_N = z^N`. -/
def chainZ (N : ℕ) (β f b : ℝ) : ℝ := segmentZ β f b ^ N

/-- Mean extension along the force, `⟨x⟩ = (1/β) ∂ ln Z_N / ∂f`. -/
def meanExtension (N : ℕ) (β b f : ℝ) : ℝ :=
  (1 / β) * deriv (fun f' => log (chainZ N β f' b)) f

/-! ## (a) The orientation integral -/

/-- **(a)** `∫_{-1}^{1} e^{y t} dt = 2 sinh(y)/y` for `y ≠ 0` (fundamental theorem of
calculus). -/
theorem integral_exp_mul {y : ℝ} (hy : y ≠ 0) :
    ∫ t in (-1 : ℝ)..1, exp (y * t) = 2 * sinh y / y := by
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun t => exp (y * t) / y) (exp (y * t)) t := by
    intro t _
    have := (((hasDerivAt_id' t).const_mul y).exp).div_const y
    convert this using 1
    field_simp
  have hc : Continuous fun t => exp (y * t) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), sinh_eq]
  simp only [mul_one, mul_neg]
  field_simp

/-- **(a)** The one-segment partition function is `4π sinh(y)/y` with `y = β f b ≠ 0`. -/
theorem segmentZ_eq {β f b : ℝ} (hy : β * f * b ≠ 0) :
    segmentZ β f b = 4 * π * sinh (β * f * b) / (β * f * b) := by
  rw [segmentZ, integral_exp_mul hy]
  ring

/-! ## (b) Mean extension = N b L(β f b) -/

/-- `sinh y ≠ 0` whenever `y ≠ 0` (`sinh` is injective with `sinh 0 = 0`). -/
lemma sinh_ne_zero_of_ne {y : ℝ} (hy : y ≠ 0) : sinh y ≠ 0 := fun h =>
  hy (Real.sinh_injective (h.trans sinh_zero.symm))

/-- **(b)** For `β > 0`, `b > 0`, `f ≠ 0`: `(1/β) ∂ ln Z_N/∂f = N b L(β f b)`. -/
theorem meanExtension_eq (N : ℕ) {β b f : ℝ} (hβ : 0 < β) (hb : 0 < b) (hf : f ≠ 0) :
    meanExtension N β b f = N * b * langevin (β * f * b) := by
  have hy : ∀ g : ℝ, g ≠ 0 → β * g * b ≠ 0 := fun g hg => by
    have := hβ.ne'; have := hb.ne'; positivity
  have h4π : (4 * π : ℝ) ≠ 0 := by positivity
  let H : ℝ → ℝ := fun g =>
    (N : ℝ) * (log (4 * π) + log (sinh (β * g * b)) - log (β * g * b))
  have heq : (fun g => log (chainZ N β g b)) =ᶠ[𝓝 f] H := by
    filter_upwards [isOpen_ne.mem_nhds hf] with g hg
    have hyg := hy g hg
    rw [chainZ, segmentZ_eq hyg, log_pow,
      log_div (mul_ne_zero h4π (sinh_ne_zero_of_ne hyg)) hyg,
      log_mul h4π (sinh_ne_zero_of_ne hyg)]
  have hlin : HasDerivAt (fun g => β * g * b) (β * 1 * b) f :=
    ((hasDerivAt_id' f).const_mul β).mul_const b
  have hH : HasDerivAt H ((N : ℝ) * (0 + cosh (β * f * b) * (β * 1 * b) / sinh (β * f * b)
      - β * 1 * b / (β * f * b))) f :=
    (((hasDerivAt_const f (log (4 * π))).add (hlin.sinh.log (sinh_ne_zero_of_ne (hy f hf)))).sub
      (hlin.log (hy f hf))).const_mul (N : ℝ)
  rw [meanExtension, heq.deriv_eq, hH.deriv, langevin]
  have := sinh_ne_zero_of_ne (hy f hf)
  have := hβ.ne'
  field_simp
  ring

/-! ## (c) The Langevin function is a bijection `(0, ∞) → (0, 1)` -/

/-- If `g 0 = 0` and `g' > 0` on `(0, ∞)`, then `g > 0` on `(0, ∞)`. -/
lemma pos_of_deriv_pos {g g' : ℝ → ℝ} (h0 : g 0 = 0) (hd : ∀ x, HasDerivAt g (g' x) x)
    (hpos : ∀ x, 0 < x → 0 < g' x) {y : ℝ} (hy : 0 < y) : 0 < g y := by
  have hmono : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]; exact hpos x hx)
  have := hmono (Set.mem_Ici.2 le_rfl) (show y ∈ Ici (0 : ℝ) from hy.le) hy
  rwa [h0] at this

/-- `y cosh y − sinh y > 0` for `y > 0` (equivalently `tanh y < y`). -/
lemma mul_cosh_sub_sinh_pos {y : ℝ} (hy : 0 < y) : 0 < y * cosh y - sinh y := by
  refine pos_of_deriv_pos (g := fun y => y * cosh y - sinh y) (g' := fun y => y * sinh y)
    (by simp) (fun x => ?_) (fun x hx => mul_pos hx (sinh_pos_iff.2 hx)) hy
  have := ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
  convert this using 1; ring

/-- `cosh y − 1 < y sinh y` for `y > 0`. -/
lemma cosh_sub_one_lt {y : ℝ} (hy : 0 < y) : cosh y - 1 < y * sinh y := by
  have := pos_of_deriv_pos (g := fun y => y * sinh y - cosh y + 1) (g' := fun y => y * cosh y)
    (by simp) (fun x => ?_) (fun x hx => mul_pos hx (cosh_pos x)) hy
  · linarith
  have := (((hasDerivAt_id' x).mul (hasDerivAt_sinh x)).sub (hasDerivAt_cosh x)).add_const 1
  convert this using 1; ring

/-- For `y > 0`, `L(y)` as a single fraction: `(y cosh y − sinh y) / (y sinh y)`. -/
lemma langevin_eq_div {y : ℝ} (hy : 0 < y) :
    langevin y = (cosh y * y - sinh y * 1) / (sinh y * y) := by
  rw [langevin, div_sub_div _ _ (sinh_pos_iff.2 hy).ne' hy.ne']

/-- **(c)** `L(y) > 0` for `y > 0`. -/
theorem langevin_pos {y : ℝ} (hy : 0 < y) : 0 < langevin y := by
  have hs := sinh_pos_iff.2 hy
  rw [langevin_eq_div hy]
  apply div_pos _ (mul_pos hs hy)
  linarith [mul_cosh_sub_sinh_pos hy]

/-- **(c)** `L(y) < 1` for `y > 0`. -/
theorem langevin_lt_one {y : ℝ} (hy : 0 < y) : langevin y < 1 := by
  have hs := sinh_pos_iff.2 hy
  rw [langevin_eq_div hy, div_lt_one (mul_pos hs hy), sinh_eq, cosh_eq, exp_neg]
  set E := exp y with hEdef
  have hE : 0 < E := exp_pos y
  have hE2 : 2 * y + 1 < E * E := by
    have := add_one_lt_exp (show 2 * y ≠ 0 by positivity)
    rw [show 2 * y = y + y by ring, exp_add, ← hEdef] at this; linarith
  have h1 : E⁻¹ * (2 * y + 1) < E⁻¹ * (E * E) := mul_lt_mul_of_pos_left hE2 (inv_pos.2 hE)
  have h2 : E⁻¹ * (E * E) = E := by field_simp
  nlinarith

/-- **(d, partial)** `L(y) ≤ y` for `y > 0`; with `langevin_pos` this squeezes `L(y) → 0`
as `y → 0⁺`. (The sharp law `L(y) ~ y/3` is not proved.) -/
theorem langevin_le_self {y : ℝ} (hy : 0 < y) : langevin y ≤ y := by
  have hs := sinh_pos_iff.2 hy
  rw [langevin_eq_div hy, div_le_iff₀ (mul_pos hs hy)]
  have h1 := self_lt_sinh_iff.2 hy
  have h2 := mul_lt_mul_of_pos_left (cosh_sub_one_lt hy) hy
  nlinarith

/-- **(d, partial)** The small-extension bound `L(y) < y/3` for `y > 0` (the Gaussian-spring
law `f ≈ 3kTu/b` is the statement that this bound is sharp as `y → 0`, which is NOT proved). -/
theorem langevin_lt_third {y : ℝ} (hy : 0 < y) : langevin y < y / 3 := by
  have hs := sinh_pos_iff.2 hy
  have hg := pos_of_deriv_pos
    (g := fun y => y * y / 3 * sinh y - y * cosh y + sinh y)
    (g' := fun y => y / 3 * (y * cosh y - sinh y))
    (by simp) (fun x => ?_) (fun x hx => mul_pos (by positivity) (mul_cosh_sub_sinh_pos hx)) hy
  · rw [langevin_eq_div hy, div_lt_iff₀ (mul_pos hs hy)]
    nlinarith
  have := (((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 3).mul (hasDerivAt_sinh x)).sub
    ((hasDerivAt_id' x).mul (hasDerivAt_cosh x))).add (hasDerivAt_sinh x)
  convert this using 1; simp only [Pi.mul_apply]; ring

/-- `L(y) > 1 − 1/y` for `y > 0` (because `coth y > 1`). -/
lemma one_sub_inv_lt_langevin {y : ℝ} (hy : 0 < y) : 1 - 1 / y < langevin y := by
  have hs := sinh_pos_iff.2 hy
  have hcs : sinh y < cosh y := by
    have := cosh_sub_sinh y; linarith [exp_pos (-y)]
  have : 1 < cosh y / sinh y := (one_lt_div hs).2 hcs
  rw [langevin]; linarith

/-- Derivative of the Langevin function: `L'(y) = 1/y² − 1/sinh² y`. -/
lemma hasDerivAt_langevin {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt langevin (1 / y ^ 2 - 1 / sinh y ^ 2) y := by
  have hs := sinh_ne_zero_of_ne hy
  have := ((hasDerivAt_cosh y).div (hasDerivAt_sinh y) hs).sub
    ((hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id' y) hy)
  refine this.congr_deriv ?_
  have hc : sinh y * sinh y - cosh y * cosh y = -1 := by
    rw [← sq, ← sq]; linarith [cosh_sq_sub_sinh_sq y]
  rw [hc]; ring

/-- The Langevin function is continuous on `(0, ∞)`. -/
lemma langevin_continuousOn : ContinuousOn langevin (Ioi 0) := fun _x hx =>
  (hasDerivAt_langevin (ne_of_gt hx)).continuousAt.continuousWithinAt

/-- **(c)** The Langevin function is strictly increasing on `(0, ∞)`. -/
theorem langevin_strictMonoOn : StrictMonoOn langevin (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) langevin_continuousOn (fun x hx => ?_)
  rw [interior_Ioi] at hx
  have hx' : (0 : ℝ) < x := hx
  rw [(hasDerivAt_langevin hx'.ne').deriv, sub_pos]
  apply one_div_lt_one_div_of_lt (by positivity)
  have := self_lt_sinh_iff.2 hx'
  nlinarith

/-- **(c)** Every `u ∈ (0, 1)` is a value of `L` on `(0, ∞)` (intermediate value theorem). -/
theorem langevin_surjOn : SurjOn langevin (Ioi 0) (Ioo 0 1) := by
  rintro u ⟨hu0, hu1⟩
  set a := u / 2 with ha'
  set b := 1 / (1 - u)
  have ha : 0 < a := by positivity
  have hb1 : 1 < b := (one_lt_div (by linarith)).2 (by linarith)
  have hab : a ≤ b := by linarith
  have hLa : langevin a ≤ u := by linarith [langevin_le_self ha]
  have hLb : u ≤ langevin b := by
    have := one_sub_inv_lt_langevin (show 0 < b by linarith)
    have hb' : 1 / b = 1 - u := by simp [b]
    linarith
  obtain ⟨y, hy, hyu⟩ := intermediate_value_Icc hab
    (langevin_continuousOn.mono fun x hx => lt_of_lt_of_le ha hx.1) ⟨hLa, hLb⟩
  exact ⟨y, lt_of_lt_of_le ha hy.1, hyu⟩

/-- **(c) Well-posedness.** `L` is a bijection from `(0, ∞)` onto `(0, 1)`. -/
theorem langevin_bijOn : BijOn langevin (Ioi 0) (Ioo 0 1) :=
  ⟨fun _ hy => ⟨langevin_pos hy, langevin_lt_one hy⟩, langevin_strictMonoOn.injOn,
    langevin_surjOn⟩

/-- The inverse Langevin function on `(0, 1)` (well defined by `langevin_bijOn`). -/
def invLangevin (u : ℝ) : ℝ := Function.invFunOn langevin (Ioi 0) u

/-- For `u ∈ (0, 1)`, `L⁻¹(u)` is positive and `L(L⁻¹(u)) = u`. -/
theorem invLangevin_spec {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < invLangevin u ∧ langevin (invLangevin u) = u :=
  Function.invFunOn_pos (langevin_surjOn hu)

/-- For `u ∈ (0, 1)`, the only `y > 0` with `L(y) = u` is `L⁻¹(u)`. -/
theorem invLangevin_unique {u y : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hy : 0 < y)
    (h : langevin y = u) : y = invLangevin u :=
  langevin_strictMonoOn.injOn hy (invLangevin_spec hu).1 (h.trans (invLangevin_spec hu).2.symm)

/-! ## (c′) The spec's force law -/

/-- The spec's force: `f = (k T / b) · L⁻¹(u)`. -/
def fjcForce (k T b u : ℝ) : ℝ := k * T / b * invLangevin u

/-- **(c′)** The spec's force produces mean extension exactly `N b u` (with `β = 1/(kT)`). -/
theorem meanExtension_fjcForce (N : ℕ) {k T b u : ℝ} (hk : 0 < k) (hT : 0 < T) (hb : 0 < b)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    meanExtension N (1 / (k * T)) b (fjcForce k T b u) = N * b * u := by
  obtain ⟨hy, hL⟩ := invLangevin_spec hu
  have hf : fjcForce k T b u ≠ 0 := by unfold fjcForce; positivity
  rw [meanExtension_eq N (by positivity) hb hf]
  have : 1 / (k * T) * fjcForce k T b u * b = invLangevin u := by
    unfold fjcForce; field_simp
  rw [this, hL]

/-- **(c′)** Uniqueness: a positive force giving mean extension `N b u` (with `N ≥ 1`) is
the spec's force. -/
theorem force_unique {N : ℕ} (hN : 0 < N) {k T b u f : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hb : 0 < b) (hu : u ∈ Ioo (0 : ℝ) 1) (hf : 0 < f)
    (h : meanExtension N (1 / (k * T)) b f = N * b * u) : f = fjcForce k T b u := by
  rw [meanExtension_eq N (by positivity) hb hf.ne'] at h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNb : (N : ℝ) * b ≠ 0 := by positivity
  have hL : langevin (1 / (k * T) * f * b) = u := mul_left_cancel₀ hNb h
  have := invLangevin_unique hu (by positivity) hL
  unfold fjcForce; rw [← this]; field_simp

/-! ## (e) Units -/

open Dim in
/-- `f b / (k T)` is dimensionless: N·m / ((J K⁻¹)·K). -/
theorem dim_fb_over_kT : force * L / (SI.dim_k * Θ) = (1 : Dim) := by dim_eq

open Dim in
/-- `k T / b` has the dimension of a force, so `f = (kT/b) L⁻¹(u)` is a force. -/
theorem dim_kT_over_b : SI.dim_k * Θ / L = force := by dim_eq

end Stoodfast.Feasibility.Biology

end

#print axioms Stoodfast.Feasibility.Biology.segmentZ_eq
#print axioms Stoodfast.Feasibility.Biology.meanExtension_eq
#print axioms Stoodfast.Feasibility.Biology.langevin_bijOn
#print axioms Stoodfast.Feasibility.Biology.langevin_strictMonoOn
#print axioms Stoodfast.Feasibility.Biology.meanExtension_fjcForce
#print axioms Stoodfast.Feasibility.Biology.force_unique
#print axioms Stoodfast.Feasibility.Biology.langevin_le_self
#print axioms Stoodfast.Feasibility.Biology.langevin_lt_third
#print axioms Stoodfast.Feasibility.Biology.dim_fb_over_kT
