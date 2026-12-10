/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Continuum.IsentropicFlow
import Stoodfast.Physics.Continuum.JumpConditions

/-!
# Fields · fluids · supersonic Pitot tube (Rayleigh Pitot formula)

**The spec.** A Pitot tube in a supersonic stream reads the stagnation pressure `p₀₂` behind the
normal shock standing in front of it. The free-stream Mach number `M₁` is the root `x` of

  `g(x) = γ/(γ − 1) ln((γ + 1)/2 · x²) − 1/(γ − 1) ln(2γ/(γ + 1) x² − (γ − 1)/(γ + 1)) − ln P`,

with `P = p₀₂/p₁` (Rayleigh's Pitot formula in logarithmic form).

## Main results

* `pitot_derived` (derivation through the roots): if stations 1 and 2 satisfy the
  Rankine–Hugoniot conditions with a real jump (root `normalShock_pressureRatio`), and the gas
  behind the shock is brought to rest isentropically (roots `Isentrope`,
  `stagnationPressure_eq`, energy conservation), then `g(M₁) = 0` with `P = p₀₂/p₁` and
  `M₁ = u₁/√(γ p₁ v₁)`.
* `pitot_existsUnique` (well-posedness): for `γ > 1` and `P > ((γ + 1)/2)^{γ/(γ−1)}` (the sonic
  Pitot ratio) `g` has exactly one root `x > 1`.

## References

(Anderson, *Modern Compressible Flow*, 3rd ed., 2003, §3.7 and eq. 3.83, Rayleigh Pitot tube
formula; Liepmann & Roshko, *Elements of Gasdynamics*, 1957, §2.10; numbers to check.)

## Not proved

The two stated limits (hypersonic and weak-shock).
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.Pitot

open Real Set Filter Topology
open Stoodfast.Physics.Continuum

/-- Spec `rayleigh-pitot-supersonic`, the root function `g(x)`. -/
def pitotResidual (γ P x : ℝ) : ℝ :=
  γ / (γ - 1) * log ((γ + 1) / 2 * x ^ 2) -
    1 / (γ - 1) * log (2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1)) - log P

/-- **Derived.** Normal shock (Rankine–Hugoniot, `v₂ ≠ v₁`) followed by isentropic stagnation of
the post-shock gas: with `p v = R T` at station 2, `P(T₂) = p₂` on the isentrope `P`, and `p₀₂ =
P(T₀₂)`, the free-stream Mach number is a root of the spec's equation with `P = p₀₂/p₁`. -/
theorem pitot_derived {γ R m p₁ v₁ u₁ p₂ v₂ u₂ T₂ : ℝ} (hγ : 1 < γ) (hR : 0 < R)
    (hp₁ : 0 < p₁) (hv₁ : 0 < v₁) (hp₂ : 0 < p₂) (hv₂ : 0 < v₂) (hm : m ≠ 0)
    (h : RankineHugoniot γ m p₁ v₁ u₁ p₂ v₂ u₂) (hne : v₂ ≠ v₁)
    (hT₂ : T₂ = p₂ * v₂ / R) {P : ℝ → ℝ} (hP : Isentrope γ P) (hPT : P T₂ = p₂) :
    pitotResidual γ (P (stagnationTemperature γ R T₂ u₂) / p₁) (u₁ / sqrt (γ * p₁ * v₁)) = 0 := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hγ2 : 0 < γ + 1 := by linarith
  have hT2 : 0 < T₂ := by rw [hT₂]; positivity
  have hshock := normalShock_pressureRatio hγ hp₁ h hne
  obtain ⟨h1, h2, hM, _⟩ := h
  -- `M₁² = m² v₁/(γ p₁)`
  set x := u₁ / sqrt (γ * p₁ * v₁) with hx
  have hx2 : x ^ 2 = m ^ 2 * v₁ / (γ * p₁) := by
    rw [hx, div_pow, sq_sqrt (by positivity), h1]; field_simp
  have hxpos : 0 < x ^ 2 := by rw [hx2]; positivity
  -- pressure ratio `π`
  set π' := 2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1) with hπ
  have hux : u₁ ^ 2 / (γ * p₁ * v₁) = x ^ 2 := by
    rw [hx, div_pow, sq_sqrt (by positivity)]
  have hπ' : p₂ / p₁ = π' := by
    rw [hshock, hux, hπ]; field_simp; ring
  have hπpos : 0 < π' := by rw [← hπ']; positivity
  -- `(γ + 1)(p₂ − p₁) = 2 (m² v₁ − γ p₁)` and then `γ (p₁ + p₂) = m² (v₁ + v₂)`
  have hA : (γ + 1) * (p₂ - p₁) = 2 * (m ^ 2 * v₁ - γ * p₁) := by
    have := hπ'
    rw [hπ, hx2] at this
    field_simp at this
    linear_combination this
  have hkey : γ * (p₁ + p₂) = m ^ 2 * (v₁ + v₂) := by linear_combination hA + hM
  have hC : 2 * γ * p₂ + (γ - 1) * m ^ 2 * v₂ = (γ + 1) * m ^ 2 * v₁ := by
    linear_combination hkey - γ * hM
  -- stagnation pressure behind the shock
  have hst := stagnationPressure_eq hγ hR hT2 u₂ hP
  rw [hPT] at hst
  have hM2 : machSq γ R T₂ u₂ = m ^ 2 * v₂ / (γ * p₂) := by
    rw [machSq, hT₂, h2]; field_simp
  rw [hM2] at hst
  -- `1 + (γ − 1) M₂²/2 = (γ + 1) M₁² / (2 π)`
  have hX : 1 + (γ - 1) * (m ^ 2 * v₂ / (γ * p₂)) / 2 = (γ + 1) / 2 * x ^ 2 / π' := by
    have hR' : (γ + 1) / 2 * x ^ 2 / π' = (γ + 1) * m ^ 2 * v₁ / (2 * γ * p₂) := by
      rw [← hπ', hx2]; field_simp
    rw [hR', ← hC]
    field_simp
  have hP02 : P (stagnationTemperature γ R T₂ u₂) / p₁ =
      π' * ((γ + 1) / 2 * x ^ 2 / π') ^ (γ / (γ - 1)) := by
    rw [hst, hX, mul_div_right_comm, hπ']
  unfold pitotResidual
  rw [hP02, ← hπ]
  have hq : 0 < (γ + 1) / 2 * x ^ 2 := by positivity
  rw [log_mul hπpos.ne' (by positivity), log_rpow (by positivity),
    log_div hq.ne' hπpos.ne']
  field_simp
  ring

/-- **Well-posedness.** For `γ > 1` and `P > ((γ + 1)/2)^{γ/(γ−1)}`, the spec's equation has
exactly one root `x > 1`. -/
theorem pitot_existsUnique {γ P : ℝ} (hγ : 1 < γ) (hP : ((γ + 1) / 2) ^ (γ / (γ - 1)) < P) :
    ∃! x, 1 < x ∧ pitotResidual γ P x = 0 := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hγ2 : 0 < γ + 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  have hP0 : 0 < P := lt_trans (by positivity) hP
  set k := γ / (γ - 1)
  have hπpos : ∀ x : ℝ, 1 ≤ x → 1 ≤ 2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1) := by
    intro x hx
    have : 1 ≤ x ^ 2 := one_le_pow₀ hx
    rw [show 2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1) =
      1 + 2 * γ / (γ + 1) * (x ^ 2 - 1) by field_simp; ring]
    have : 0 ≤ 2 * γ / (γ + 1) * (x ^ 2 - 1) := by
      apply mul_nonneg (by positivity); linarith
    linarith
  have hcont : ContinuousOn (pitotResidual γ P) (Ici 1) := by
    intro x hx
    have hx : (1:ℝ) ≤ x := hx
    apply ContinuousAt.continuousWithinAt
    unfold pitotResidual
    have h1 : (γ + 1) / 2 * x ^ 2 ≠ 0 := by
      have : 0 < x := by linarith
      positivity
    have h2 : 2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1) ≠ 0 := by
      have := hπpos x hx; linarith
    exact ((continuousAt_const.mul ((by fun_prop : ContinuousAt
      (fun x : ℝ => (γ + 1) / 2 * x ^ 2) x).log h1)).sub
      (continuousAt_const.mul ((by fun_prop : ContinuousAt
      (fun x : ℝ => 2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1)) x).log h2))).sub
      continuousAt_const
  -- derivative on `x > 1`
  have hderiv : ∀ x : ℝ, 1 < x → HasDerivAt (pitotResidual γ P)
      (k * (2 / x) - 1 / (γ - 1) * (4 * γ / (γ + 1) * x /
        (2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1)))) x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hπx := hπpos x hx.le
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have ha := (hsq.const_mul ((γ + 1) / 2)).log (by positivity)
    have hb := ((hsq.const_mul (2 * γ / (γ + 1))).sub_const ((γ - 1) / (γ + 1))).log
      (by linarith)
    have := ((ha.const_mul k).sub (hb.const_mul (1 / (γ - 1)))).sub_const (log P)
    refine this.congr_deriv ?_
    field_simp
    ring
  have hmono : StrictMonoOn (pitotResidual γ P) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1) hcont
    intro x hx
    rw [interior_Ici] at hx
    have hx : 1 < x := hx
    have hx0 : 0 < x := by linarith
    rw [(hderiv x hx).deriv]
    have hπx := hπpos x hx.le
    have hπx0 : 0 < 2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1) := by linarith
    rw [sub_pos]
    have h1 : 1 < x ^ 2 := one_lt_pow₀ hx two_ne_zero
    have hD : 0 < 2 * γ * x ^ 2 - (γ - 1) := by nlinarith [mul_lt_mul_of_pos_left h1 hγ0]
    have e1 : 1 / (γ - 1) * (4 * γ / (γ + 1) * x / (2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1)))
        = 4 * γ * x / ((γ - 1) * (2 * γ * x ^ 2 - (γ - 1))) := by
      rw [show 2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1) = (2 * γ * x ^ 2 - (γ - 1)) / (γ + 1)
        by field_simp]
      field_simp
    have e2 : k * (2 / x) = 2 * γ / ((γ - 1) * x) := by simp only [k]; field_simp
    rw [e1, e2, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2 : 0 < 2 * x ^ 2 - 1 := by linarith
    have := mul_pos (mul_pos (mul_pos hγ0 hγ1) hγ1) h2
    nlinarith [this]
  have h1 : pitotResidual γ P 1 < 0 := by
    unfold pitotResidual
    rw [show 2 * γ / (γ + 1) * (1:ℝ) ^ 2 - (γ - 1) / (γ + 1) = 1 by field_simp; ring, log_one,
      mul_zero, sub_zero, one_pow, mul_one, sub_neg]
    have := log_lt_log (by positivity) hP
    rwa [log_rpow (by positivity)] at this
  -- lower bound `g(x) ≥ 2 ln x + c` for `x ≥ 1`
  set c := k * log ((γ + 1) / 2) - 1 / (γ - 1) * log (2 * γ / (γ + 1)) - log P
  have hlow : ∀ x : ℝ, 1 ≤ x → 2 * log x + c ≤ pitotResidual γ P x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hle : 2 * γ / (γ + 1) * x ^ 2 - (γ - 1) / (γ + 1) ≤ 2 * γ / (γ + 1) * x ^ 2 := by
      have : 0 ≤ (γ - 1) / (γ + 1) := by positivity
      linarith
    have hl := log_le_log (by linarith [hπpos x hx]) hle
    rw [log_mul (by positivity) (by positivity), log_pow] at hl
    unfold pitotResidual
    rw [log_mul (by positivity) (by positivity), log_pow]
    have hk : γ / (γ - 1) = 1 + 1 / (γ - 1) := by field_simp; ring
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 1 / (γ - 1))
    simp only [c, k]
    rw [hk]
    nlinarith
  set x1 := exp (max 0 (-c / 2) + 1)
  have hx1 : 1 < x1 := one_lt_exp_iff.2 (by positivity)
  have hF1 : 0 < pitotResidual γ P x1 := by
    have := hlow x1 hx1.le
    have : log x1 = max 0 (-c / 2) + 1 := log_exp _
    have : -c / 2 ≤ max 0 (-c / 2) := le_max_right _ _
    linarith
  obtain ⟨x, hxI, hx⟩ := intermediate_value_Icc hx1.le (hcont.mono Icc_subset_Ici_self)
    ⟨h1.le, hF1.le⟩
  have hxgt : 1 < x := by
    rcases eq_or_lt_of_le hxI.1 with h | h
    · subst h; linarith
    · exact h
  refine ⟨x, ⟨hxgt, hx⟩, fun y ⟨hy, hy0⟩ => ?_⟩
  exact hmono.injOn (le_of_lt hy) (le_of_lt hxgt) (hy0.trans hx.symm)

end Stoodfast.Fields.Fluids.Pitot

end

#print axioms Stoodfast.Fields.Fluids.Pitot.pitot_derived
#print axioms Stoodfast.Fields.Fluids.Pitot.pitot_existsUnique
