/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · electromagnetism · Onsager dielectric constant; demagnetising factor of a sphere

1. **Onsager's dielectric constant of a polar liquid** (L. Onsager, *J. Am. Chem. Soc.* 58
   (1936) 1486; C. J. F. Böttcher, *Theory of Electric Polarization*, vol. 1, 2nd ed., 1973,
   ch. 6, to check). With `y = N α/(3 ε₀)`, the Clausius–Mossotti value `n² = (1 + 2y)/(1 − y)`
   and `b = N μ²/(ε₀ k T (1 − y)²)`, the spec is
   `ε = (n² + b + √((n² + b)² + 8 n⁴))/4`.
2. **Demagnetising factor of a spheroid along its axis** `N_z = ∫₀¹ t²/(m² + (1 − m²) t²) dt`.
   The closed forms and the needle and thin-disc limits are proved in `Demag.lean`.

## Main results

* `onsager_solves`: `ε` satisfies Onsager's equation
  `(ε − n²)(2ε + n²)/ε = N μ² (n² + 2)²/(9 ε₀ k T)` (with `(n² + 2)/3 = 1/(1 − y)`).
* `onsager_unique`: it is the only positive solution.
* `onsager_nonpolar`: `ε → n²` (Clausius–Mossotti) as `μ → 0`.
* `onsager_debye`: `(ε − 1)/(N (α + μ²/(3kT))/ε₀) → 1` as `N → 0⁺` (Debye, linear order).
* `demag_sphere`: `N_z = 1/3` for the sphere `m = 1` (exact).

## Not proved

The strongly polar large-`ε` form of Onsager's constant.
-/

noncomputable section

namespace Stoodfast.Fields.EM.Dielectrics

open Real Set Filter Topology

/-! ## 1. Onsager -/

/-- Clausius–Mossotti value `n² = (1 + 2y)/(1 − y)`, `y = N α/(3 ε₀)`. -/
def cmValue (N α ε₀ : ℝ) : ℝ := (1 + 2 * N * α / (3 * ε₀)) / (1 - N * α / (3 * ε₀))

/-- Orientation term `b = N μ²/(ε₀ k T (1 − y)²)`. -/
def orientTerm (N α μ ε₀ k T : ℝ) : ℝ := N * μ ^ 2 / (ε₀ * k * T * (1 - N * α / (3 * ε₀)) ^ 2)

/-- Spec `onsager-dielectric-constant` (literal form). -/
def onsagerEps (N α μ ε₀ k T : ℝ) : ℝ :=
  ((1 + 2 * N * α / (3 * ε₀)) / (1 - N * α / (3 * ε₀)) +
      N * μ ^ 2 / (ε₀ * k * T * (1 - N * α / (3 * ε₀)) ^ 2) +
    sqrt (((1 + 2 * N * α / (3 * ε₀)) / (1 - N * α / (3 * ε₀)) +
        N * μ ^ 2 / (ε₀ * k * T * (1 - N * α / (3 * ε₀)) ^ 2)) ^ 2 +
      8 * ((1 + 2 * N * α / (3 * ε₀)) / (1 - N * α / (3 * ε₀))) ^ 2)) / 4

/-- The spec value rewritten as `ε = (n² + b + √((n² + b)² + 8 n⁴))/4` with `n² = cmValue` and
`b = orientTerm` (true by definition). -/
lemma onsagerEps_eq (N α μ ε₀ k T : ℝ) :
    onsagerEps N α μ ε₀ k T = (cmValue N α ε₀ + orientTerm N α μ ε₀ k T +
      sqrt ((cmValue N α ε₀ + orientTerm N α μ ε₀ k T) ^ 2 + 8 * cmValue N α ε₀ ^ 2)) / 4 := rfl

/-- Onsager's equation `(ε − n²)(2ε + n²) = ε · N μ² (n² + 2)²/(9 ε₀ k T)`
(Onsager 1936; Böttcher 1973, ch. 6). -/
def OnsagerEq (N α μ ε₀ k T ε : ℝ) : Prop :=
  (ε - cmValue N α ε₀) * (2 * ε + cmValue N α ε₀) =
    ε * (N * μ ^ 2 * (cmValue N α ε₀ + 2) ^ 2 / (9 * ε₀ * k * T))

/-- For `ε₀ ≠ 0` and `y ≠ 1`, `(n² + 2)²/9 = 1/(1 − y)²`, i.e. `(n² + 2)/3 = 1/(1 − y)` up to
squaring. -/
lemma cm_add_two {N α ε₀ : ℝ} (hε : ε₀ ≠ 0) (hy : N * α / (3 * ε₀) ≠ 1) :
    (cmValue N α ε₀ + 2) ^ 2 / 9 = 1 / (1 - N * α / (3 * ε₀)) ^ 2 := by
  have h1 : 1 - N * α / (3 * ε₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  have h4 : ε₀ * 3 - N * α ≠ 0 := by
    intro h; apply h1; rw [show N * α = ε₀ * 3 by linarith]; field_simp; ring
  have h3 : cmValue N α ε₀ + 2 = 3 / (1 - N * α / (3 * ε₀)) := by
    unfold cmValue
    rw [div_add' _ _ _ h1]
    congr 1
    ring
  rw [h3]
  field_simp
  ring

/-- The orientation term in Onsager's equation equals `b`. -/
lemma orient_eq {N α μ ε₀ k T : ℝ} (hε : ε₀ ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0)
    (hy : N * α / (3 * ε₀) ≠ 1) :
    N * μ ^ 2 * (cmValue N α ε₀ + 2) ^ 2 / (9 * ε₀ * k * T) = orientTerm N α μ ε₀ k T := by
  have h := cm_add_two (N := N) (α := α) hε hy
  have h1 : 1 - N * α / (3 * ε₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  rw [show N * μ ^ 2 * (cmValue N α ε₀ + 2) ^ 2 / (9 * ε₀ * k * T) =
    N * μ ^ 2 / (ε₀ * k * T) * ((cmValue N α ε₀ + 2) ^ 2 / 9) by field_simp, h]
  unfold orientTerm
  field_simp

/-- **Solves the model.** The spec value satisfies Onsager's equation. -/
theorem onsager_solves {N α μ ε₀ k T : ℝ} (hε : ε₀ ≠ 0) (hk : k ≠ 0) (hT : T ≠ 0)
    (hy : N * α / (3 * ε₀) ≠ 1) : OnsagerEq N α μ ε₀ k T (onsagerEps N α μ ε₀ k T) := by
  unfold OnsagerEq
  rw [orient_eq hε hk hT hy, onsagerEps_eq]
  set a := cmValue N α ε₀
  set b := orientTerm N α μ ε₀ k T
  have hs : sqrt ((a + b) ^ 2 + 8 * a ^ 2) ^ 2 = (a + b) ^ 2 + 8 * a ^ 2 :=
    sq_sqrt (by positivity)
  linear_combination (1 / 8 : ℝ) * hs

/-- **Uniqueness.** If `n² ≠ 0`, Onsager's equation has at most one positive solution, so the spec
value is the physical root. -/
theorem onsager_unique {N α μ ε₀ k T ε₁ ε₂ : ℝ} (ha : cmValue N α ε₀ ≠ 0)
    (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) (e₁ : OnsagerEq N α μ ε₀ k T ε₁) (e₂ : OnsagerEq N α μ ε₀ k T ε₂) :
    ε₁ = ε₂ := by
  unfold OnsagerEq at e₁ e₂
  set a := cmValue N α ε₀
  set c := N * μ ^ 2 * (a + 2) ^ 2 / (9 * ε₀ * k * T)
  by_contra hne
  have hsum : 2 * (ε₁ + ε₂) = a + c := by
    have : (ε₁ - ε₂) * (2 * (ε₁ + ε₂) - (a + c)) = 0 := by linear_combination e₁ - e₂
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linarith
  -- then `2 ε₁ ε₂ = −a²`, impossible for positive roots
  have hprod : 2 * ε₁ * ε₂ = -a ^ 2 := by
    have : 2 * ε₁ ^ 2 - (a + c) * ε₁ - a ^ 2 = 0 := by linear_combination e₁
    rw [← hsum] at this
    nlinarith
  have : 0 < a ^ 2 := by positivity
  nlinarith [mul_pos h₁ h₂]

/-- The spec value is positive when `n² > 0` and the orientation term `b ≥ 0`. -/
lemma onsager_pos {N α μ ε₀ k T : ℝ} (ha : 0 < cmValue N α ε₀)
    (hb : 0 ≤ orientTerm N α μ ε₀ k T) : 0 < onsagerEps N α μ ε₀ k T := by
  rw [onsagerEps_eq]; positivity

/-- **Non-polar limit (Clausius–Mossotti).** `ε → n²` as `μ → 0`, when `n² > 0`. -/
theorem onsager_nonpolar {N α ε₀ k T : ℝ} (ha : 0 < cmValue N α ε₀) :
    Tendsto (fun μ => onsagerEps N α μ ε₀ k T) (𝓝 0) (𝓝 (cmValue N α ε₀)) := by
  have hc : Continuous fun μ => onsagerEps N α μ ε₀ k T := by
    unfold onsagerEps; fun_prop
  have h := hc.tendsto 0
  have hv : onsagerEps N α 0 ε₀ k T = cmValue N α ε₀ := by
    rw [onsagerEps_eq]
    have h0 : orientTerm N α 0 ε₀ k T = 0 := by simp [orientTerm]
    rw [h0, add_zero, show cmValue N α ε₀ ^ 2 + 8 * cmValue N α ε₀ ^ 2 =
      (3 * cmValue N α ε₀) ^ 2 by ring, sqrt_sq (by linarith)]
    ring
  rwa [hv] at h

/-- **Debye limit (dilute polar gas).** `(ε − 1) / (N (α + μ²/(3 k T))/ε₀) → 1` as `N → 0⁺`. -/
theorem onsager_debye {α μ ε₀ k T : ℝ} (hε : 0 < ε₀) (hk : 0 < k) (hT : 0 < T)
    (hD : 0 < α + μ ^ 2 / (3 * k * T)) :
    Tendsto (fun N => (onsagerEps N α μ ε₀ k T - 1) / (N * (α + μ ^ 2 / (3 * k * T)) / ε₀))
      (𝓝[>] 0) (𝓝 1) := by
  set D := (α + μ ^ 2 / (3 * k * T)) / ε₀ with hDdef
  have hD0 : D ≠ 0 := by positivity
  -- `a = 1 + N P`, `b = N Q`
  set y : ℝ → ℝ := fun N => N * α / (3 * ε₀)
  set P : ℝ → ℝ := fun N => α / ε₀ / (1 - y N)
  set Q : ℝ → ℝ := fun N => μ ^ 2 / (ε₀ * k * T * (1 - y N) ^ 2)
  set S : ℝ → ℝ := fun N => sqrt ((1 + N * P N + N * Q N) ^ 2 + 8 * (1 + N * P N) ^ 2)
  set G : ℝ → ℝ := fun N => (P N + Q N) / 4 +
    (2 * (P N + Q N) + N * (P N + Q N) ^ 2 + 16 * P N + 8 * N * P N ^ 2) / (4 * (S N + 3))
  have hyc : ContinuousAt (fun N => 1 - y N) 0 := by simp only [y]; fun_prop
  have hy0 : (1 - y 0) = 1 := by simp [y]
  have hPc : ContinuousAt P 0 :=
    ContinuousAt.div (f := fun _ => α / ε₀) (g := fun N => 1 - y N) continuousAt_const hyc
      (by rw [hy0]; norm_num)
  have hQc : ContinuousAt Q 0 :=
    ContinuousAt.div (f := fun _ => μ ^ 2) (g := fun N => ε₀ * k * T * (1 - y N) ^ 2)
      continuousAt_const (continuousAt_const.mul (hyc.pow 2)) (by rw [hy0]; positivity)
  have hSc : ContinuousAt S 0 := by
    have : ContinuousAt (fun N => (1 + N * P N + N * Q N) ^ 2 + 8 * (1 + N * P N) ^ 2) 0 :=
      (((continuousAt_const.add (continuousAt_id.mul hPc)).add
        (continuousAt_id.mul hQc)).pow 2).add
        (continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.mul hPc)).pow 2))
    exact this.sqrt
  have hS0 : S 0 = 3 := by
    simp only [S, zero_mul, add_zero]
    rw [show (1:ℝ) ^ 2 + 8 * 1 ^ 2 = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hS0' : S 0 + 3 ≠ 0 := by rw [hS0]; norm_num
  have hGc : ContinuousAt G 0 := by
    have hnum : ContinuousAt (fun N => 2 * (P N + Q N) + N * (P N + Q N) ^ 2 + 16 * P N +
        8 * N * P N ^ 2) 0 :=
      (((continuousAt_const.mul (hPc.add hQc)).add (continuousAt_id.mul ((hPc.add hQc).pow 2))).add
        (continuousAt_const.mul hPc)).add ((continuousAt_const.mul continuousAt_id).mul (hPc.pow 2))
    have hden : ContinuousAt (fun N => 4 * (S N + 3)) 0 :=
      continuousAt_const.mul (hSc.add continuousAt_const)
    exact ((hPc.add hQc).div_const 4).add
      (ContinuousAt.div (f := fun N => 2 * (P N + Q N) + N * (P N + Q N) ^ 2 + 16 * P N +
        8 * N * P N ^ 2) (g := fun N => 4 * (S N + 3)) hnum hden (by positivity))
  have hG0 : G 0 = D := by
    simp only [G, hS0, P, Q, y, zero_mul, zero_div, sub_zero, div_one, mul_zero,
      add_zero, one_pow, mul_one]
    rw [hDdef]
    field_simp
    ring
  have h := (hGc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).div_const D
  rw [hG0, div_self hD0] at h
  apply h.congr'
  -- for small `N > 0`: `(ε − 1)/N = G N`
  have hyev : ∀ᶠ N in 𝓝[>] (0:ℝ), 1 - y N ≠ 0 := by
    have : ∀ᶠ N in 𝓝 (0:ℝ), 1 - y N ≠ 0 :=
      hyc.eventually_ne (by rw [hy0]; norm_num)
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hyev] with N hN hy1
  have hN : (0:ℝ) < N := hN
  have h4 : ε₀ * 3 - N * α ≠ 0 := by
    intro h; apply hy1; simp only [y]; rw [show N * α = ε₀ * 3 by linarith]; field_simp; ring
  have hcm : cmValue N α ε₀ = 1 + N * P N := by
    simp only [cmValue, P, y] at hy1 ⊢
    rw [eq_comm, eq_div_iff hy1, add_mul, mul_assoc, div_mul_cancel₀ _ hy1]
    field_simp
    ring
  have hor : orientTerm N α μ ε₀ k T = N * Q N := by
    simp only [orientTerm, Q, y]
    field_simp
  rw [onsagerEps_eq, hcm, hor]
  have hs2 : S N ^ 2 = (1 + N * P N + N * Q N) ^ 2 + 8 * (1 + N * P N) ^ 2 :=
    sq_sqrt (by positivity)
  have hSpos : 0 ≤ S N := sqrt_nonneg _
  have hS3 : S N + 3 ≠ 0 := by linarith
  change G N / D =((1 + N * P N + N * Q N + S N) / 4 - 1) / (N * (α + μ ^ 2 / (3 * k * T)) / ε₀)
  rw [hDdef]
  simp only [G]
  field_simp
  have hpos3 : 3 * α * k * T + μ ^ 2 ≠ 0 := by
    have h3 : (0:ℝ) < 3 * k * T := by positivity
    have h5 := mul_pos hD h3
    rw [add_mul, div_mul_cancel₀ _ h3.ne'] at h5
    linarith
  rw [div_left_inj₀ hpos3]
  linear_combination (-1) * hs2

/-! ## 2. Demagnetising factor -/

/-- Spec `ellipsoid-demagnetizing-factor`: `∫₀¹ t²/(m² + (1 − m²) t²) dt`. -/
def demagFactor (m : ℝ) : ℝ := ∫ t in (0:ℝ)..1, t ^ 2 / (m ^ 2 + (1 - m ^ 2) * t ^ 2)

/-- **Sphere.** `N_z(1) = 1/3`. -/
theorem demag_sphere : demagFactor 1 = 1 / 3 := by
  unfold demagFactor
  norm_num

end Stoodfast.Fields.EM.Dielectrics

end

#print axioms Stoodfast.Fields.EM.Dielectrics.onsager_solves
#print axioms Stoodfast.Fields.EM.Dielectrics.onsager_unique
#print axioms Stoodfast.Fields.EM.Dielectrics.onsager_nonpolar
#print axioms Stoodfast.Fields.EM.Dielectrics.onsager_debye
#print axioms Stoodfast.Fields.EM.Dielectrics.demag_sphere
