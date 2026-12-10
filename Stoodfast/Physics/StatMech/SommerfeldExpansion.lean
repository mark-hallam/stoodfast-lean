/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.Sommerfeld

/-!
# Physics layer · statistical mechanics · the Sommerfeld term for real orders

`Sommerfeld.lean` proves the `π²/6` term exactly for integer orders by a reflection trick.
This file proves the same second-order term for **every real order** `−1 < j ≤ 2` (in
particular the half-integer orders of a three-dimensional electron gas), as a limit:

  `F_j(η) = η^{j+1}/(j+1) · [1 + j(j+1) π² / (6 η²) + o(η⁻²)]`   as `η → +∞`

(A. Sommerfeld, *Z. Phys.* 47, 1 (1928); N. W. Ashcroft and N. D. Mermin, *Solid State
Physics* (1976), Appendix C — equation number to check). Convention: unnormalised
`F_j(η) = ∫₀^∞ x^j / (1 + exp(x − η)) dx`.

## Method

Integration by parts gives `(j+1) F_j(η) = ∫₀^∞ x^{j+1} w(x − η) dx` with the
bell-shaped weight `w = f(1 − f) = −∂f/∂x`. Splitting at the Fermi level and reflecting
(`w` is even) gives `∫₀^∞ [(η+u)^a + 1_{u≤η}(η−u)^a] w(u) du` with `a = j + 1`
(`moment_split`). A third-order Taylor bound for `(1+v)^a + (1−v)^a`
(`abs_pp_sub_le`, by three applications of the mean value inequality) and dominated
convergence then give the limit, using `∫₀^∞ w = 1/2` and `∫₀^∞ u² w = 2F_1(0) = π²/6`
(`Sommerfeld.lean`).

## Main results

* `abs_pp_sub_le`: `|(1+v)^a + (1−v)^a − 2 − a(a−1)v²| ≤ 8|a(a−1)(a−2)| v³` for
  `0 < a ≤ 3`, `0 ≤ v ≤ 1/2`.
* `moment_split`, `integral_bell`, `integral_sq_bell`: the integral identities above.
* `fermi_sommerfeld_second`: `η² [(j+1) F_j(η)/η^{j+1} − 1] → j(j+1)π²/6` for
  `−1 < j ≤ 2`.

## Not proved

Orders `j > 2` by this route (the Taylor bound uses `a ≤ 3`; integer
orders up to 4 are exact in `Sommerfeld.lean`); terms beyond second order for non-integer `j`.
-/

noncomputable section
namespace Stoodfast.Physics.FermiDirac
open Real MeasureTheory Set Filter Topology

/-- `pp b t = (1+t)^b + (1−t)^b`. -/
def pp (b t : ℝ) : ℝ := (1 + t) ^ b + (1 - t) ^ b
/-- `mm b t = (1+t)^b − (1−t)^b`. -/
def mm (b t : ℝ) : ℝ := (1 + t) ^ b - (1 - t) ^ b

/-- `d/dt [(1+t)^b + (1−t)^b] = b [(1+t)^{b−1} − (1−t)^{b−1}]` for `−1 < t < 1`. -/
lemma hasDerivAt_pp (b t : ℝ) (h1 : 0 < 1 + t) (h2 : 0 < 1 - t) :
    HasDerivAt (pp b) (b * mm (b - 1) t) t := by
  have e1 := ((hasDerivAt_id' t).const_add 1).rpow_const (p := b) (Or.inl h1.ne')
  have e2 := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := b) (Or.inl h2.ne')
  refine (e1.add e2).congr_deriv ?_
  unfold mm; ring

/-- `d/dt [(1+t)^b − (1−t)^b] = b [(1+t)^{b−1} + (1−t)^{b−1}]` for `−1 < t < 1`. -/
lemma hasDerivAt_mm (b t : ℝ) (h1 : 0 < 1 + t) (h2 : 0 < 1 - t) :
    HasDerivAt (mm b) (b * pp (b - 1) t) t := by
  have e1 := ((hasDerivAt_id' t).const_add 1).rpow_const (p := b) (Or.inl h1.ne')
  have e2 := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := b) (Or.inl h2.ne')
  refine (e1.sub e2).congr_deriv ?_
  unfold pp; ring

/-- For `−3 ≤ b ≤ 0` and `0 ≤ t ≤ 1/2`, both `(1+t)^b` and `(1−t)^b` are at most `8`. -/
lemma rpow_le_eight (b t : ℝ) (hb0 : b ≤ 0) (hb3 : -3 ≤ b) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    (1 + t) ^ b ≤ 8 ∧ (1 - t) ^ b ≤ 8 := by
  constructor
  · have := rpow_le_one_of_one_le_of_nonpos (by linarith : (1:ℝ) ≤ 1 + t) hb0
    linarith
  · calc (1 - t) ^ b ≤ (1 / 2 : ℝ) ^ b := rpow_le_rpow_of_nonpos (by norm_num) (by linarith) hb0
      _ ≤ (1 / 2 : ℝ) ^ (-3 : ℝ) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb3
      _ = 8 := by rw [rpow_neg (by norm_num)]; norm_num

/-- For `−3 ≤ b ≤ 0` and `0 ≤ t ≤ 1/2`, `|(1+t)^b − (1−t)^b| ≤ 8`. -/
lemma abs_mm_le (b t : ℝ) (hb0 : b ≤ 0) (hb3 : -3 ≤ b) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    |mm b t| ≤ 8 := by
  obtain ⟨h1, h2⟩ := rpow_le_eight b t hb0 hb3 ht0 ht
  have p1 : 0 ≤ (1 + t) ^ b := rpow_nonneg (by linarith) _
  have p2 : 0 ≤ (1 - t) ^ b := rpow_nonneg (by linarith) _
  rw [mm, abs_le]; constructor <;> linarith

/-- **Third-order Taylor bound.** For `0 < a ≤ 3` and `0 ≤ v ≤ 1/2`,
`|(1+v)^a + (1−v)^a − 2 − a(a−1)v²| ≤ 8 |a(a−1)(a−2)| v³`. -/
theorem abs_pp_sub_le (a v : ℝ) (ha0 : 0 < a) (ha3 : a ≤ 3) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    |pp a v - 2 - a * (a - 1) * v ^ 2| ≤ 8 * |a * (a - 1) * (a - 2)| * v ^ 3 := by
  have hpos : ∀ t ∈ Icc (0:ℝ) v, 0 < 1 + t ∧ 0 < 1 - t := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have pp0 : ∀ b, pp b 0 = 2 := fun b => by simp [pp]; norm_num
  have mm0 : ∀ b, mm b 0 = 0 := fun b => by simp [mm]
  -- step 1: |pp(a−2) t − 2| ≤ 8|a−2| t
  have s1 : ∀ t ∈ Icc (0:ℝ) v, |pp (a - 2) t - 2| ≤ 8 * |a - 2| * t := by
    intro t ht
    have h := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := pp (a - 2)) (f' := fun s => (a - 2) * mm (a - 2 - 1) s) (C := 8 * |a - 2|)
      (fun s hs => (hasDerivAt_pp (a - 2) s (by linarith [hs.1])
        (by linarith [hs.2, ht.2])).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm 8]
        exact mul_le_mul_of_nonneg_left (abs_mm_le _ _ (by linarith) (by linarith) hs.1
          (by linarith [hs.2, ht.2])) (abs_nonneg _))
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    rw [pp0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h
    exact h
  -- step 2: |mm(a−1) t − 2(a−1)t| ≤ 8|a−1||a−2| v t
  have s2 : ∀ t ∈ Icc (0:ℝ) v,
      |mm (a - 1) t - 2 * (a - 1) * t| ≤ 8 * |a - 1| * |a - 2| * v * t := by
    intro t ht
    have h := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => mm (a - 1) s - 2 * (a - 1) * s)
      (f' := fun s => (a - 1) * pp (a - 1 - 1) s - 2 * (a - 1)) (C := 8 * |a - 1| * |a - 2| * v)
      (fun s hs => by
        have := (hasDerivAt_mm (a - 1) s (by linarith [hs.1]) (by linarith [hs.2, ht.2])).sub
          ((hasDerivAt_id' s).const_mul (2 * (a - 1)))
        convert this.hasDerivWithinAt using 1; ring)
      (fun s hs => by
        have hs' : s ∈ Icc (0:ℝ) v := ⟨hs.1, hs.2.trans ht.2⟩
        have := s1 s hs'
        rw [show a - 1 - 1 = a - 2 by ring, Real.norm_eq_abs,
          show (a - 1) * pp (a - 2) s - 2 * (a - 1) = (a - 1) * (pp (a - 2) s - 2) by ring, abs_mul]
        have h8 : 8 * |a - 2| * s ≤ 8 * |a - 2| * v := by
          have := hs'.2; have := abs_nonneg (a - 2); nlinarith
        calc |a - 1| * |pp (a - 2) s - 2| ≤ |a - 1| * (8 * |a - 2| * v) :=
              mul_le_mul_of_nonneg_left (this.trans h8) (abs_nonneg _)
          _ = 8 * |a - 1| * |a - 2| * v := by ring)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    simp only [mm0, mul_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    exact h
  -- step 3
  have h := (convex_Icc (0:ℝ) v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => pp a s - 2 - a * (a - 1) * s ^ 2)
    (f' := fun s => a * mm (a - 1) s - a * (a - 1) * (2 * s))
    (C := 8 * |a * (a - 1) * (a - 2)| * v ^ 2)
    (fun s hs => by
      have := ((hasDerivAt_pp a s (hpos s hs).1 (hpos s hs).2).sub_const 2).sub
        ((hasDerivAt_pow 2 s).const_mul (a * (a - 1)))
      convert this.hasDerivWithinAt using 1; push_cast; ring)
    (fun s hs => by
      have := s2 s hs
      rw [Real.norm_eq_abs, show a * mm (a - 1) s - a * (a - 1) * (2 * s) =
        a * (mm (a - 1) s - 2 * (a - 1) * s) by ring, abs_mul]
      have hsv : 8 * |a - 1| * |a - 2| * v * s ≤ 8 * |a - 1| * |a - 2| * v * v := by
        have := hs.2; have := abs_nonneg (a - 1); have := abs_nonneg (a - 2)
        have : 0 ≤ 8 * |a - 1| * |a - 2| * v := by positivity
        nlinarith
      calc |a| * |mm (a - 1) s - 2 * (a - 1) * s| ≤ |a| * (8 * |a - 1| * |a - 2| * v * v) :=
            mul_le_mul_of_nonneg_left (this.trans hsv) (abs_nonneg _)
        _ = 8 * |a * (a - 1) * (a - 2)| * v ^ 2 := by rw [abs_mul, abs_mul]; ring)
    (left_mem_Icc.mpr hv0) (right_mem_Icc.mpr hv0)
  simp only [pp0, Real.norm_eq_abs, sub_zero, abs_of_nonneg hv0] at h
  norm_num at h
  calc _ ≤ 8 * (|a| * |a - 1| * |a - 2|) * v ^ 2 * v := h
    _ = _ := by rw [abs_mul, abs_mul]; ring


/-! ## The moment integral around the Fermi level -/

/-- The bell-shaped weight `w(u) = f(u)(1 − f(u))` at `η = 0` (equal to `−∂f/∂u`). -/
def bell (u : ℝ) : ℝ := occ 0 u * (1 - occ 0 u)

/-- Shifting the Fermi level: `occ η x = occ 0 (x − η)`. -/
lemma occ_shift (η x : ℝ) : occ η x = occ 0 (x - η) := by simp [occ]

/-- The bell weight is even: `w(−u) = w(u)`. -/
lemma bell_neg (u : ℝ) : bell (-u) = bell u := by
  have h : occ 0 (-u) = 1 - occ 0 u := by
    simp only [occ, sub_zero, exp_neg]
    have := exp_pos u
    field_simp
    ring
  simp only [bell, h]; ring

/-- The bell weight is non-negative. -/
lemma bell_nonneg (u : ℝ) : 0 ≤ bell u := by
  have h1 := occ_pos 0 u; have h2 := occ_le_one 0 u
  unfold bell; nlinarith

/-- The bell weight is continuous. -/
lemma bell_continuous : Continuous bell := by
  unfold bell; exact (occ_continuous 0).mul (continuous_const.sub (occ_continuous 0))

/-- `(u + η)^a w(u)` is integrable on `(0, ∞)` for `a, η > 0`. -/
lemma split_up_integrableOn (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    IntegrableOn (fun u => (u + η) ^ a * bell u) (Ioi 0) := by
  set g : ℝ → ℝ := fun x => x ^ a * (occ η x * (1 - occ η x)) with hg
  have hgi : IntegrableOn g (Ioi 0) := moment_integrableOn a η (by linarith)
  have hgx : ∀ x, g x = x ^ a * bell (x - η) := fun x => by simp only [hg, bell, ← occ_shift]
  have hmp := measurePreserving_add_right (volume : Measure ℝ) η
  have hemb := measurableEmbedding_addRight η
  have hpre : (fun x : ℝ => x + η) ⁻¹' Ioi η = Ioi 0 := by
    rw [preimage_add_const_Ioi, sub_self]
  have := (hmp.integrableOn_comp_preimage hemb (f := g) (s := Ioi η)).mpr
    (hgi.mono_set (Ioi_subset_Ioi hη.le))
  rw [hpre] at this
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Function.comp_apply, hgx, add_sub_cancel_right]

/-- `1_{u≤η} (η − u)^a w(u)` is integrable on `(0, ∞)` for `a > 0`. -/
lemma split_down_integrableOn (a η : ℝ) (ha : 0 < a) :
    IntegrableOn ((Iic η).indicator (fun u => (η - u) ^ a * bell u)) (Ioi 0) := by
  have hcont : ContinuousOn (fun u => (η - u) ^ a * bell u) (Icc 0 η) := by
    refine ContinuousOn.mul ?_ bell_continuous.continuousOn
    exact fun u _ => (continuousAt_rpow_const _ a (Or.inr ha.le)).comp
      (continuousAt_const.sub continuousAt_id) |>.continuousWithinAt
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- **The moment integral split at the Fermi level.** For `a > 0`, `η > 0`,
`∫₀^∞ x^a (−∂f/∂x) dx = ∫₀^∞ [(u+η)^a + 1_{u≤η} (η−u)^a] w(u) du`. -/
theorem moment_split (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∫ x in Ioi (0:ℝ), x ^ a * (occ η x * (1 - occ η x)) =
      ∫ u in Ioi (0:ℝ), ((u + η) ^ a * bell u +
        (Iic η).indicator (fun u => (η - u) ^ a * bell u) u) := by
  set g : ℝ → ℝ := fun x => x ^ a * (occ η x * (1 - occ η x)) with hg
  have hgi : IntegrableOn g (Ioi 0) := moment_integrableOn a η (by linarith)
  have hgx : ∀ x, g x = x ^ a * bell (x - η) := fun x => by simp only [hg, bell, ← occ_shift]
  -- split at η
  have hsplit : ∫ x in Ioi (0:ℝ), g x = (∫ x in Ioc (0:ℝ) η, g x) + ∫ x in Ioi η, g x := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hgi.mono_set Ioc_subset_Ioi_self) (hgi.mono_set (Ioi_subset_Ioi hη.le)),
      Ioc_union_Ioi_eq_Ioi hη.le]
  -- the part above η, translated
  have hmp := measurePreserving_add_right (volume : Measure ℝ) η
  have hemb := measurableEmbedding_addRight η
  have hpre : (fun x : ℝ => x + η) ⁻¹' Ioi η = Ioi 0 := by
    rw [preimage_add_const_Ioi, sub_self]
  have hup : ∫ x in Ioi η, g x = ∫ u in Ioi (0:ℝ), (u + η) ^ a * bell u := by
    rw [← hmp.setIntegral_preimage_emb hemb g (Ioi η), hpre]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    simp only [hgx, add_sub_cancel_right]
  have hupi := split_up_integrableOn a η ha hη
  -- the part below η, reflected
  have hcont : ContinuousOn (fun u => (η - u) ^ a * bell u) (Icc 0 η) := by
    refine ContinuousOn.mul ?_ bell_continuous.continuousOn
    exact fun u _ => (continuousAt_rpow_const _ a (Or.inr ha.le)).comp
      (continuousAt_const.sub continuousAt_id) |>.continuousWithinAt
  have hdown : ∫ x in Ioc (0:ℝ) η, g x = ∫ u in Ioc (0:ℝ) η, (η - u) ^ a * bell u := by
    rw [← intervalIntegral.integral_of_le hη.le, ← intervalIntegral.integral_of_le hη.le]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := η) g η
    rw [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [hgx, show η - u - η = -u by ring, bell_neg]
  have hdowni : IntegrableOn (fun u => (η - u) ^ a * bell u) (Ioc 0 η) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hind : ∫ u in Ioi (0:ℝ), (Iic η).indicator (fun u => (η - u) ^ a * bell u) u =
      ∫ u in Ioc (0:ℝ) η, (η - u) ^ a * bell u := by
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  have hindi := split_down_integrableOn a η ha
  rw [integral_add hupi hindi, hind, ← hdown, ← hup, add_comm, ← hsplit]


/-- `∫₀^∞ w(u) du = 1/2`. -/
lemma integral_bell : ∫ u in Ioi (0:ℝ), bell u = 1 / 2 := by
  have hderiv : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun y => -occ 0 y) (bell x) x := by
    intro x _
    have h := (occ_hasDerivAt_x 0 x).neg
    rw [neg_neg] at h
    exact h
  have hint : IntegrableOn bell (Ioi 0) := by
    have := moment_integrableOn 0 0 (by norm_num)
    refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp [bell]
  have hlim : Tendsto (fun y => -occ 0 y) atTop (𝓝 0) := by
    have hup : Tendsto (fun y : ℝ => exp (-y)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h0 : Tendsto (fun y => occ 0 y) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun y => (occ_pos 0 y).le) (fun y => ?_)
      have := occ_le_exp 0 y; simpa using this
    simpa using h0.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp [occ]; norm_num

/-- `∫₀^∞ u² w(u) du = π²/6`. -/
lemma integral_sq_bell : ∫ u in Ioi (0:ℝ), u ^ 2 * bell u = π ^ 2 / 6 := by
  have h := moment_occ_deriv 2 0 two_pos
  rw [show (2:ℝ) - 1 = 1 by norm_num, fermi_one_zero] at h
  rw [show π ^ 2 / 6 = 2 * (π ^ 2 / 12) by ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp only [bell, rpow_two]

/-- `u^k w(u)` is integrable on `(0, ∞)` for every natural `k`. -/
lemma integrableOn_pow_bell (k : ℕ) : IntegrableOn (fun u => u ^ k * bell u) (Ioi 0) := by
  have := moment_integrableOn (k:ℝ) 0 (by have := k.cast_nonneg (α := ℝ); linarith)
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [bell, rpow_natCast]


/-! ## The second-order Sommerfeld term for every real order `−1 < j ≤ 2` -/

/-- The rescaled integrand `η² [(1 + u/η)^a + 1_{u≤η}(1 − u/η)^a − 2]`. -/
def sq (a η u : ℝ) : ℝ :=
  η ^ 2 * ((1 + u / η) ^ a + (Iic η).indicator (fun u => (1 - u / η) ^ a) u - 2)

/-- Constant of the domination bound. -/
def sqConst (a : ℝ) : ℝ := |a * (a - 1)| + 8 * |a * (a - 1) * (a - 2)| + 25

/-- Domination bound: `|sq a η u| ≤ sqConst a · (u² + u³)` for `0 < a ≤ 3`, `η ≥ 1`, `u > 0`. -/
lemma abs_sq_le (a η u : ℝ) (ha0 : 0 < a) (ha3 : a ≤ 3) (hη : 1 ≤ η) (hu : 0 < u) :
    |sq a η u| ≤ sqConst a * (u ^ 2 + u ^ 3) := by
  have hη0 : 0 < η := by linarith
  set v := u / η with hvdef
  have hv0 : 0 < v := div_pos hu hη0
  have e2 : η ^ 2 * v ^ 2 = u ^ 2 := by rw [hvdef]; field_simp
  have e3 : η ^ 2 * v ^ 3 ≤ u ^ 3 := by
    have : η ^ 2 * v ^ 3 = u ^ 3 / η := by rw [hvdef]; field_simp
    rw [this, div_le_iff₀ hη0]
    have := pow_pos hu 3; nlinarith
  have hu2 := pow_pos hu 2
  have hu3 := pow_pos hu 3
  have hK : 0 ≤ 8 * |a * (a - 1) * (a - 2)| := by positivity
  have hA : 0 ≤ |a * (a - 1)| := abs_nonneg _
  unfold sq sqConst
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ η ^ 2)]
  rcases le_or_gt v (1 / 2) with hv | hv
  · have huη : u ∈ Iic η := by
      change u ≤ η
      have : u = v * η := by rw [hvdef]; field_simp
      nlinarith
    rw [indicator_of_mem huη]
    have hT := abs_pp_sub_le a v ha0 ha3 hv0.le hv
    have hX : |(1 + v) ^ a + (1 - v) ^ a - 2| ≤ |a * (a - 1)| * v ^ 2 +
        8 * |a * (a - 1) * (a - 2)| * v ^ 3 := by
      have h1 : |(1 + v) ^ a + (1 - v) ^ a - 2| ≤
          |pp a v - 2 - a * (a - 1) * v ^ 2| + |a * (a - 1) * v ^ 2| := by
        have := abs_add_le (pp a v - 2 - a * (a - 1) * v ^ 2) (a * (a - 1) * v ^ 2)
        simp only [pp, sub_add_cancel] at this ⊢
        exact this
      rw [abs_mul (a * (a - 1)), abs_of_nonneg (by positivity : (0:ℝ) ≤ v ^ 2)] at h1
      linarith
    calc η ^ 2 * |(1 + v) ^ a + (1 - v) ^ a - 2|
        ≤ η ^ 2 * (|a * (a - 1)| * v ^ 2 + 8 * |a * (a - 1) * (a - 2)| * v ^ 3) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ = |a * (a - 1)| * (η ^ 2 * v ^ 2) + 8 * |a * (a - 1) * (a - 2)| * (η ^ 2 * v ^ 3) := by
          ring
      _ ≤ |a * (a - 1)| * u ^ 2 + 8 * |a * (a - 1) * (a - 2)| * u ^ 3 := by
          rw [e2]; nlinarith
      _ ≤ _ := by nlinarith
  · have hI0 : 0 ≤ (Iic η).indicator (fun u => (1 - u / η) ^ a) u := by
      by_cases h : u ∈ Iic η
      · rw [indicator_of_mem h]
        have : u ≤ η := h
        exact rpow_nonneg (by rw [sub_nonneg, div_le_one hη0]; exact this) _
      · rw [indicator_of_notMem h]
    have hI1 : (Iic η).indicator (fun u => (1 - u / η) ^ a) u ≤ 1 := by
      by_cases h : u ∈ Iic η
      · rw [indicator_of_mem h]
        have : u ≤ η := h
        exact rpow_le_one (by rw [sub_nonneg, div_le_one hη0]; exact this)
          (by have := div_pos hu hη0; linarith) ha0.le
      · rw [indicator_of_notMem h]; norm_num
    have hP0 : 0 ≤ (1 + v) ^ a := rpow_nonneg (by linarith) _
    have hP : (1 + v) ^ a ≤ (1 + v) ^ 3 := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; exact ha3)
    have hX : |(1 + v) ^ a + (Iic η).indicator (fun u => (1 - u / η) ^ a) u - 2| ≤
        25 * (v ^ 2 + v ^ 3) := by
      rw [abs_le]; constructor <;> nlinarith
    calc η ^ 2 * |(1 + v) ^ a + (Iic η).indicator (fun u => (1 - u / η) ^ a) u - 2|
        ≤ η ^ 2 * (25 * (v ^ 2 + v ^ 3)) := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = 25 * (η ^ 2 * v ^ 2) + 25 * (η ^ 2 * v ^ 3) := by ring
      _ ≤ 25 * u ^ 2 + 25 * u ^ 3 := by rw [e2]; nlinarith
      _ ≤ _ := by nlinarith

/-- Pointwise limit: `sq a η u → a(a − 1) u²` as `η → ∞`, for `0 < a ≤ 3` and `u > 0`. -/
lemma tendsto_sq (a u : ℝ) (ha0 : 0 < a) (ha3 : a ≤ 3) (hu : 0 < u) :
    Tendsto (fun η => sq a η u) atTop (𝓝 (a * (a - 1) * u ^ 2)) := by
  set K := 8 * |a * (a - 1) * (a - 2)|
  have hlim : Tendsto (fun η : ℝ => K * u ^ 3 * η⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (K * u ^ 3)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun η => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 * u), eventually_gt_atTop (0:ℝ)] with η h2u hη0
  set v := u / η with hvdef
  have hv0 : 0 ≤ v := (div_pos hu hη0).le
  have hv : v ≤ 1 / 2 := by rw [hvdef, div_le_iff₀ hη0]; linarith
  have huη : u ∈ Iic η := by change u ≤ η; linarith
  have hT := abs_pp_sub_le a v ha0 ha3 hv0 hv
  have e : sq a η u - a * (a - 1) * u ^ 2 = η ^ 2 * (pp a v - 2 - a * (a - 1) * v ^ 2) := by
    unfold sq pp
    rw [indicator_of_mem huη, hvdef]
    field_simp
  rw [Real.norm_eq_abs, e, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ η ^ 2)]
  calc η ^ 2 * |pp a v - 2 - a * (a - 1) * v ^ 2| ≤ η ^ 2 * (K * v ^ 3) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = K * u ^ 3 * η⁻¹ := by rw [hvdef]; field_simp

/-- **Second-order Sommerfeld expansion for real orders.** For every `−1 < j ≤ 2`,
`η² [(j+1) F_j(η)/η^{j+1} − 1] → j(j+1) π²/6` as `η → +∞`, i.e.
`F_j(η) = η^{j+1}/(j+1) · [1 + j(j+1)π²/(6η²) + o(η⁻²)]`
(Sommerfeld 1928; Ashcroft and Mermin, Appendix C). -/
theorem fermi_sommerfeld_second (j : ℝ) (hj : -1 < j) (hj2 : j ≤ 2) :
    Tendsto (fun η => η ^ 2 * ((j + 1) * fermi j η / η ^ (j + 1) - 1)) atTop
      (𝓝 ((j + 1) * j * π ^ 2 / 6)) := by
  set a := j + 1 with hadef
  have ha0 : 0 < a := by linarith
  have ha3 : a ≤ 3 := by linarith
  set μ : Measure ℝ := volume.restrict (Ioi (0:ℝ)) with hμ
  have hdct : Tendsto (fun η => ∫ u, sq a η u * bell u ∂μ) atTop
      (𝓝 (∫ u, a * (a - 1) * u ^ 2 * bell u ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => sqConst a * (u ^ 2 + u ^ 3) * bell u) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall (fun η => ?_)
      have hm : Measurable (fun u => sq a η u) := by
        unfold sq
        refine measurable_const.mul (((Measurable.pow_const ?_ a).add
          (Measurable.indicator (Measurable.pow_const ?_ a) measurableSet_Iic)).sub
          measurable_const)
        · exact measurable_const.add (measurable_id.div_const η)
        · exact measurable_const.sub (measurable_id.div_const η)
      exact (hm.mul bell_continuous.measurable).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with η hη
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bell_nonneg u)]
      exact mul_le_mul_of_nonneg_right (abs_sq_le a η u ha0 ha3 hη hu) (bell_nonneg u)
    · have h := ((integrableOn_pow_bell 2).add (integrableOn_pow_bell 3)).const_mul (sqConst a)
      refine IntegrableOn.congr_fun h (fun u _ => ?_) measurableSet_Ioi
      simp only [Pi.add_apply]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have := (tendsto_sq a u ha0 ha3 hu).mul_const (bell u)
      simpa [mul_assoc] using this
  have hval : ∫ u, a * (a - 1) * u ^ 2 * bell u ∂μ = (j + 1) * j * π ^ 2 / 6 := by
    have : ∫ u, a * (a - 1) * u ^ 2 * bell u ∂μ = a * (a - 1) * ∫ u, u ^ 2 * bell u ∂μ := by
      rw [← integral_const_mul]; congr 1; funext u; ring
    rw [this, hμ, integral_sq_bell, hadef]; ring
  rw [hval] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  have hηa : 0 < η ^ a := rpow_pos_of_pos hη a
  have hmom := moment_occ_deriv a η ha0
  rw [moment_split a η ha0 hη, show a - 1 = j by rw [hadef]; ring] at hmom
  have hupi := split_up_integrableOn a η ha0 hη
  have hindi := split_down_integrableOn a η ha0
  have hbi : IntegrableOn bell (Ioi 0) := by
    have := integrableOn_pow_bell 0; simpa using this
  have hpt : ∀ u ∈ Ioi (0:ℝ), sq a η u * bell u =
      η ^ 2 / η ^ a * ((u + η) ^ a * bell u + (Iic η).indicator (fun u => (η - u) ^ a * bell u) u)
        - 2 * η ^ 2 * bell u := by
    intro u hu
    have hu0 : (0:ℝ) < u := hu
    have h1 : (1 + u / η) ^ a = (u + η) ^ a / η ^ a := by
      rw [show 1 + u / η = (u + η) / η by field_simp; ring, div_rpow (by linarith) hη.le]
    unfold sq
    rw [h1]
    by_cases h : u ∈ Iic η
    · have hle : u ≤ η := h
      rw [indicator_of_mem h, indicator_of_mem h,
        show 1 - u / η = (η - u) / η by field_simp, div_rpow (by linarith) hη.le]
      field_simp
    · rw [indicator_of_notMem h, indicator_of_notMem h]
      field_simp
      ring
  rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hpt)]
  have h1 : IntegrableOn (fun u => η ^ 2 / η ^ a * ((u + η) ^ a * bell u +
      (Iic η).indicator (fun u => (η - u) ^ a * bell u) u)) (Ioi 0) :=
    (hupi.add hindi).const_mul _
  have h2 : IntegrableOn (fun u => 2 * η ^ 2 * bell u) (Ioi 0) := hbi.const_mul _
  rw [integral_sub h1 h2, integral_const_mul,
    integral_const_mul, hmom, integral_bell]
  field_simp

end Stoodfast.Physics.FermiDirac

end

#print axioms Stoodfast.Physics.FermiDirac.abs_pp_sub_le
#print axioms Stoodfast.Physics.FermiDirac.moment_split
#print axioms Stoodfast.Physics.FermiDirac.integral_bell
#print axioms Stoodfast.Physics.FermiDirac.integral_sq_bell
#print axioms Stoodfast.Physics.FermiDirac.fermi_sommerfeld_second
