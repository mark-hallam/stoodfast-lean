/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.Planck

/-!
# Fields · electromagnetism · electron emission, gas breakdown, thermal noise, diode circuits

Five specs. Physical constants (`ε₀`, `e`, `m_e`, `k_B`, `h`) appear as positive real parameters.

1. **Johnson–Nyquist noise with the quantum correction** `S = 4 R h f / (e^{hf/(k_B T)} − 1)`.
   *Derived* from Nyquist's theorem `S = 4 R ε(f)` (H. Nyquist, *Phys. Rev.* 32 (1928) 110;
   H. B. Callen and T. A. Welton, *Phys. Rev.* 83 (1951) 34; the zero-point term excluded),
   where `ε(f)` is the mean thermal energy of one oscillator mode from the statistical-mechanics
   root (`Stoodfast.Physics.StatMech.Planck.thermalEnergy_eq`). Limits: `S → 4 k_B T R` as
   `f → 0⁺`; `S / (4 R h f e^{−hf/(k_B T)}) → 1` as `f → ∞`.
2. **Paschen breakdown voltage** `V = B p d / ln(A p d / ln(1 + 1/γ))`. *Solves the model*: with
   Townsend's first coefficient `α = A p exp(−B p/E)`, `E = V/d`, the self-sustaining condition
   `γ (e^{α d} − 1) = 1` holds for a positive `V` **iff** `V` is the spec value
   (J. S. Townsend, *Electricity in Gases*, 1915; Y. P. Raizer, *Gas Discharge Physics*, 1991,
   §7.2, to check). Limits (in `d` at fixed `p`): near the left asymptote
   `V / (B p d/(A p d/ln(1 + 1/γ) − 1)) → 1`; for large `p d`, `V / (B p d/ln(A p d)) → 1`.
3. **Child–Langmuir law with emission velocity**
   `J = 4ε₀/9 √(2e/m) (√(V + U₀) − √U₀)(√(V + U₀) + 2√U₀)² / d²`. Limits only: `U₀ → 0⁺` gives
   the Child–Langmuir law `4ε₀/9 √(2e/m) V^{3/2}/d²`; for `U₀ → ∞`,
   `J / (2 ε₀ √(2e/m) V √U₀ / d²) → 1`. NOT derived (the space-charge Poisson problem is not
   formalised).
4. **Schottky emission** `J = λ (4π m e k²/h³) T² exp(−(e φ − √(e³ E/(4π ε₀ ε_r)))/(k T))`.
   Limits only: `E → 0⁺` gives the Richardson–Dushman law, and the first-order lowering
   `(J − J₀) / (J₀ Δ/(k T)) → 1` with `Δ = √(e³ E/(4π ε₀ ε_r))`. NOT derived.
5. **Diode with series resistance**
   `I = n k T/(e R) · W(I_s R e/(n k T) · exp((V + I_s R) e/(n k T))) − I_s`. *Solves the model*:
   for `W(z)` the principal Lambert-W value (the unique `w ≥ 0` with `w eʷ = z`, existence and
   uniqueness proved here), `I` satisfies the Shockley equation with series resistance
   `I = I_s (exp(e (V − I R)/(n k T)) − 1)`, and that equation has only this solution.
   NOT proved: the three stated limits.

## Main results

* `johnson_derived`: Nyquist's `S = 4 R ε(f)` with the oscillator thermal energy is the spec
  Johnson–Nyquist expression.
* `johnson_classical`: `S → 4 k_B T R` as `f → 0⁺`.
* `johnson_wien`: `S / (4 R h f e^{−hf/(k_B T)}) → 1` as `f → ∞`.
* `paschen_iff`: a positive `V` meets Townsend's breakdown criterion iff it is the Paschen voltage.
* `paschen_left`: `V / (B p d/(A p d/ln(1 + 1/γ) − 1)) → 1` at the left asymptote.
* `paschen_large`: `V / (B p d/ln(A p d)) → 1` as `d → ∞`.
* `childLangmuir_zero`: `U₀ → 0⁺` gives the Child–Langmuir law.
* `childLangmuir_large`: `J / (2 ε₀ √(2e/m) V √U₀ / d²) → 1` as `U₀ → ∞`.
* `schottky_zeroField`: `E → 0⁺` gives the Richardson–Dushman current.
* `schottky_firstOrder`: `(J − J₀) / (J₀ Δ/(k T)) → 1` as `E → 0⁺`.
* `lambertW_existsUnique`: for `z ≥ 0` there is exactly one `w ≥ 0` with `w eʷ = z`.
* `diode_solves`: the spec diode current satisfies the Shockley equation with series resistance.
* `diode_unique`: that equation has at most one solution.
-/

noncomputable section

namespace Stoodfast.Fields.EM.Emission

open Real Set Filter Topology
open Stoodfast.Physics.StatMech.Oscillator

/-! ## 1. Johnson–Nyquist noise -/

/-- Spec `quantum-johnson-noise`: `4 R h f / (e^{hf/(k T)} − 1)`. -/
def johnsonNoise (R h f k T : ℝ) : ℝ := 4 * R * h * f / (exp (h * f / (k * T)) - 1)

/-- **Derived.** Nyquist's `S = 4 R ε(f)` with `ε` the thermal energy of an oscillator mode
(root `Planck.thermalEnergy`) is the spec expression. -/
theorem johnson_derived {R h f k T : ℝ} (hh : 0 < h) (hk : 0 < k) (hf : 0 < f) (hT : 0 < T) :
    4 * R * Stoodfast.Physics.StatMech.Planck.thermalEnergy h k f T = johnsonNoise R h f k T := by
  rw [Stoodfast.Physics.StatMech.Planck.thermalEnergy_eq hh hk hf hT, johnsonNoise]
  ring

/-- **Classical limit.** `S → 4 k T R` as `f → 0⁺`. -/
theorem johnson_classical {R h k T : ℝ} (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) :
    Tendsto (fun f => johnsonNoise R h f k T) (𝓝[>] 0) (𝓝 (4 * k * T * R)) := by
  have hx : Tendsto (fun f : ℝ => h * f / (k * T)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun f : ℝ => h * f / (k * T)) (𝓝 0) (𝓝 (h * 0 / (k * T))) :=
        ((continuous_const.mul continuous_id).div_const _).tendsto 0
      rw [mul_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with f hf
      exact (div_pos (mul_pos hh hf) (by positivity)).ne'
  have := (mul_planckOcc_tendsto_zero.comp hx).const_mul (4 * k * T * R)
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with f hf
  have hf' : (0 : ℝ) < f := hf
  have := exp_sub_one_pos (div_pos (mul_pos hh hf') (mul_pos hk hT))
  simp only [Function.comp, planckOcc, johnsonNoise]
  field_simp

/-- **Quantum (Wien) limit.** `S / (4 R h f e^{−hf/(kT)}) → 1` as `f → ∞`. -/
theorem johnson_wien {R h k T : ℝ} (hR : R ≠ 0) (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) :
    Tendsto (fun f => johnsonNoise R h f k T / (4 * R * h * f * exp (-(h * f / (k * T)))))
      atTop (𝓝 1) := by
  have hx : Tendsto (fun f : ℝ => h * f / (k * T)) atTop atTop :=
    (tendsto_id.const_mul_atTop (mul_pos hh (by positivity : 0 < 1 / (k * T)))).congr
      fun f => by simp only [id]; field_simp
  refine (planckOcc_div_tendsto_atTop.comp hx).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with f hf
  have := exp_sub_one_pos (div_pos (mul_pos hh hf) (mul_pos hk hT))
  have := exp_pos (-(h * f / (k * T)))
  simp only [Function.comp, planckOcc, johnsonNoise]
  field_simp

/-! ## 2. Paschen's law -/

/-- Townsend's first ionisation coefficient `α = A p exp(−B p / E)` (Raizer 1991, §4.1). -/
def townsendAlpha (A B p E : ℝ) : ℝ := A * p * exp (-(B * p / E))

/-- Spec `paschen-breakdown-voltage`: `V = B p d / ln(A p d / ln(1 + 1/γ))`. -/
def paschenVoltage (A B γ p d : ℝ) : ℝ := B * p * d / log (A * p * d / log (1 + 1 / γ))

/-- **Solves the model.** For `A, B, p, d, γ > 0` with `A p d > ln(1 + 1/γ)` (right of the
asymptote), a positive voltage `V` satisfies Townsend's breakdown criterion
`γ (exp(α d) − 1) = 1` with `E = V/d` if and only if `V` is the Paschen voltage. -/
theorem paschen_iff {A B γ p d V : ℝ} (hA : 0 < A) (hB : 0 < B) (hγ : 0 < γ) (hp : 0 < p)
    (hd : 0 < d) (hasym : log (1 + 1 / γ) < A * p * d) (hV : 0 < V) :
    γ * (exp (townsendAlpha A B p (V / d) * d) - 1) = 1 ↔ V = paschenVoltage A B γ p d := by
  set K := log (1 + 1 / γ) with hK
  have hK0 : 0 < K := log_pos (by have : 0 < 1 / γ := by positivity
                                  linarith)
  have hL : 0 < log (A * p * d / K) := log_pos (by rw [one_lt_div hK0]; exact hasym)
  -- the criterion is equivalent to `α d = K`
  have step1 : γ * (exp (townsendAlpha A B p (V / d) * d) - 1) = 1 ↔
      townsendAlpha A B p (V / d) * d = K := by
    constructor
    · intro h
      have : exp (townsendAlpha A B p (V / d) * d) = 1 + 1 / γ := by
        rw [show (1:ℝ) + 1 / γ = (γ + 1) / γ by field_simp, eq_div_iff hγ.ne']
        linear_combination h
      rw [hK, ← this, log_exp]
    · intro h
      rw [h, hK, exp_log (by positivity)]
      field_simp; ring
  rw [step1]
  unfold townsendAlpha paschenVoltage
  rw [← hK]
  constructor
  · intro h
    have h2 : exp (-(B * p / (V / d))) = K / (A * p * d) := by
      rw [eq_div_iff (by positivity)]; linarith
    have h3 := congrArg log h2
    rw [log_exp, log_div hK0.ne' (by positivity)] at h3
    have h4 : log (A * p * d / K) = B * p * d / V := by
      rw [log_div (by positivity) hK0.ne']
      have : B * p / (V / d) = B * p * d / V := by field_simp
      linarith
    rw [h4]; field_simp
  · intro h
    have hV' : B * p / (V / d) = log (A * p * d / K) := by
      rw [h]; field_simp
    rw [hV', exp_neg, exp_log (by positivity)]
    field_simp

/-- **Left-asymptote limit.** At fixed `p`, as `d` decreases to `ln(1 + 1/γ)/(A p)`,
`V / (B p d/(A p d/ln(1 + 1/γ) − 1)) → 1`. -/
theorem paschen_left {A B γ p : ℝ} (hA : 0 < A) (hB : 0 < B) (hγ : 0 < γ) (hp : 0 < p) :
    Tendsto (fun d => paschenVoltage A B γ p d /
      (B * p * d / (A * p * d / log (1 + 1 / γ) - 1)))
      (𝓝[>] (log (1 + 1 / γ) / (A * p))) (𝓝 1) := by
  set K := log (1 + 1 / γ)
  have hK0 : 0 < K := log_pos (by have : 0 < 1 / γ := by positivity
                                  linarith)
  -- `w = A p d / K → 1⁺`
  have hw : Tendsto (fun d => A * p * d / K) (𝓝[>] (K / (A * p))) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun d : ℝ => A * p * d / K) (𝓝 (K / (A * p)))
          (𝓝 (A * p * (K / (A * p)) / K)) :=
        ((continuous_const.mul continuous_id).div_const _).tendsto _
      rw [show A * p * (K / (A * p)) / K = 1 by field_simp] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with d hd
      have hd : K / (A * p) < d := hd
      have : 1 < A * p * d / K := by
        rw [one_lt_div hK0]; rw [div_lt_iff₀ (by positivity)] at hd; linarith
      exact this.ne'
  -- `(w − 1)/ln w → 1` as `w → 1`
  have hlog : Tendsto (fun w : ℝ => log w / (w - 1)) (𝓝[≠] 1) (𝓝 1) := by
    have := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_log (one_ne_zero))
    rw [inv_one] at this
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [slope, log_one, div_eq_inv_mul]
  have h := (hlog.inv₀ one_ne_zero).comp hw
  rw [inv_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd : K / (A * p) < d := hd
  have hd0 : 0 < d := lt_trans (by positivity) hd
  have hw1 : 1 < A * p * d / K := by
    rw [one_lt_div hK0]; rw [div_lt_iff₀ (by positivity)] at hd; linarith
  have hl : 0 < log (A * p * d / K) := log_pos hw1
  have hw0 : A * p * d / K - 1 ≠ 0 := by linarith
  simp only [Function.comp, paschenVoltage]
  rw [show log (1 + 1 / γ) = K from rfl]
  clear_value K
  rw [inv_div]
  field_simp

/-- **Large-`pd` limit.** At fixed `p`, `V / (B p d/ln(A p d)) → 1` as `d → ∞`. -/
theorem paschen_large {A B γ p : ℝ} (hA : 0 < A) (hB : 0 < B) (hγ : 0 < γ) (hp : 0 < p) :
    Tendsto (fun d => paschenVoltage A B γ p d / (B * p * d / log (A * p * d))) atTop (𝓝 1) := by
  set K := log (1 + 1 / γ)
  have hlog : Tendsto (fun d : ℝ => log (A * p * d)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  have hq : Tendsto (fun d : ℝ => log K / log (A * p * d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hq).inv₀ (by norm_num)
  rw [sub_zero, inv_one] at h
  have hK0 : 0 < K := log_pos (by have : 0 < 1 / γ := by positivity
                                  linarith)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (max 1 (2 * K / (A * p)) ), hlog.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < A * p / K))).eventually_gt_atTop 0]
    with d hd hl hl2
  have hd0 : 0 < d := lt_of_lt_of_le one_pos (le_max_left _ _) |>.trans hd
  have hl2 : 0 < log (A * p * d / K) := by
    have : A * p * d / K = A * p / K * d := by ring
    rw [this]; exact hl2
  have e : log (A * p * d / K) = log (A * p * d) - log K := log_div (by positivity) hK0.ne'
  simp only [paschenVoltage]
  rw [e] at hl2 ⊢
  field_simp

/-! ## 3. Child–Langmuir with emission velocity -/

/-- Spec `child-langmuir-initial-velocity`. -/
def childLangmuir (ε₀ e m V U₀ d : ℝ) : ℝ :=
  4 * ε₀ / 9 * sqrt (2 * e / m) * (sqrt (V + U₀) - sqrt U₀) * (sqrt (V + U₀) + 2 * sqrt U₀) ^ 2 /
    d ^ 2

/-- **Zero emission velocity.** `J → 4ε₀/9 √(2e/m) V^{3/2}/d²` as `U₀ → 0⁺` (Child–Langmuir). -/
theorem childLangmuir_zero (ε₀ e m d : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    Tendsto (fun U₀ => childLangmuir ε₀ e m V U₀ d) (𝓝[>] 0)
      (𝓝 (4 * ε₀ / 9 * sqrt (2 * e / m) * V ^ (3 / 2 : ℝ) / d ^ 2)) := by
  have hc : Continuous fun U₀ => childLangmuir ε₀ e m V U₀ d := by
    unfold childLangmuir; fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hv : childLangmuir ε₀ e m V 0 d =
      4 * ε₀ / 9 * sqrt (2 * e / m) * V ^ (3 / 2 : ℝ) / d ^ 2 := by
    unfold childLangmuir
    simp only [add_zero, sqrt_zero, sub_zero, mul_zero]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add' hV (by norm_num), rpow_one,
      ← sqrt_eq_rpow, ← sq_sqrt hV]
    rw [sqrt_sq (sqrt_nonneg V)]
    ring
  rwa [hv] at h

/-- **Emission energy far above the gap voltage.** `J / (2 ε₀ √(2e/m) V √U₀ / d²) → 1` as
`U₀ → ∞`. -/
theorem childLangmuir_large {ε₀ e m V d : ℝ} (hε : 0 < ε₀) (he : 0 < e) (hm : 0 < m) (hV : 0 < V)
    (hd : d ≠ 0) :
    Tendsto (fun U₀ => childLangmuir ε₀ e m V U₀ d /
        (2 * ε₀ * sqrt (2 * e / m) * V * sqrt U₀ / d ^ 2))
      atTop (𝓝 1) := by
  -- `q = √(1 + V/U₀) → 1`
  have hq : Tendsto (fun U₀ : ℝ => sqrt (1 + V * U₀⁻¹)) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := V)).mul tendsto_inv_atTop_zero)).sqrt
    simpa using this
  have hg := (((hq.add_const 2).pow 2).div (hq.add_const 1) (by norm_num)).const_mul (2 / 9)
  norm_num at hg
  apply hg.congr'
  filter_upwards [eventually_gt_atTop 0] with U hU
  have hs : sqrt (V + U) = sqrt U * sqrt (1 + V * U⁻¹) := by
    rw [← sqrt_mul hU.le]; congr 1; field_simp; ring
  have hsU : 0 < sqrt U := sqrt_pos.2 hU
  set q := sqrt (1 + V * U⁻¹) with hqdef
  have hq1 : 1 < q := by
    rw [hqdef, lt_sqrt (by norm_num)]; have : 0 < V * U⁻¹ := by positivity
    linarith
  have hdiff : sqrt (V + U) - sqrt U = V / (sqrt (V + U) + sqrt U) := by
    have h1 : sqrt (V + U) ^ 2 = V + U := sq_sqrt (by linarith)
    have h2 : sqrt U ^ 2 = U := sq_sqrt hU.le
    have : 0 < sqrt (V + U) + sqrt U := by positivity
    field_simp
    nlinarith
  unfold childLangmuir
  rw [hdiff, hs]
  have hpos : 0 < sqrt (2 * e / m) := sqrt_pos.2 (by positivity)
  field_simp
  ring

/-! ## 4. Schottky emission -/

/-- Barrier lowering `Δ = √(e³ E/(4π ε₀ ε_r))` (Schottky effect). -/
def schottkyLowering (e ε₀ εr E : ℝ) : ℝ := sqrt (e ^ 3 * E / (4 * π * ε₀ * εr))

/-- Spec `schottky-thermionic-emission`. -/
def schottkyCurrent (lam m e k h T φ E ε₀ εr : ℝ) : ℝ :=
  lam * 4 * π * m * e * k ^ 2 / h ^ 3 * T ^ 2 *
    exp (-(e * φ - sqrt (e ^ 3 * E / (4 * π * ε₀ * εr))) / (k * T))

/-- The Richardson–Dushman current `λ A₀ T² e^{−eφ/(kT)}`. -/
def richardson (lam m e k h T φ : ℝ) : ℝ :=
  lam * 4 * π * m * e * k ^ 2 / h ^ 3 * T ^ 2 * exp (-(e * φ) / (k * T))

/-- The Schottky current factors as the Richardson–Dushman current times `exp(Δ/(k T))`. -/
lemma schottky_factor (lam m e k h T φ E ε₀ εr : ℝ) :
    schottkyCurrent lam m e k h T φ E ε₀ εr =
      richardson lam m e k h T φ * exp (schottkyLowering e ε₀ εr E / (k * T)) := by
  unfold schottkyCurrent richardson schottkyLowering
  have : exp (-(e * φ - sqrt (e ^ 3 * E / (4 * π * ε₀ * εr))) / (k * T)) =
      exp (-(e * φ) / (k * T)) * exp (sqrt (e ^ 3 * E / (4 * π * ε₀ * εr)) / (k * T)) := by
    rw [← exp_add]; congr 1; field_simp; ring
  rw [this]; ring

/-- The barrier lowering `Δ = √(e³ E/(4π ε₀ ε_r))` tends to `0` as `E → 0⁺`. -/
lemma schottkyLowering_tendsto (e ε₀ εr : ℝ) :
    Tendsto (fun E => schottkyLowering e ε₀ εr E) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous fun E => schottkyLowering e ε₀ εr E := by
    unfold schottkyLowering; fun_prop
  have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [schottkyLowering] using h

/-- **Zero-field limit.** `J → J_RD` (Richardson–Dushman) as `E → 0⁺`. -/
theorem schottky_zeroField (lam m e k h T φ ε₀ εr : ℝ) :
    Tendsto (fun E => schottkyCurrent lam m e k h T φ E ε₀ εr) (𝓝[>] 0)
      (𝓝 (richardson lam m e k h T φ)) := by
  have h1 := (schottkyLowering_tendsto e ε₀ εr).div_const (k * T)
  rw [zero_div] at h1
  have h2 := ((continuous_exp.tendsto 0).comp h1).const_mul (richardson lam m e k h T φ)
  rw [exp_zero, mul_one] at h2
  refine h2.congr (fun E => ?_)
  simp only [Function.comp]
  rw [schottky_factor]

/-- **Weak barrier lowering (first order).** `(J − J_RD) / (J_RD Δ/(kT)) → 1` as `E → 0⁺`, for
`e, ε₀, ε_r > 0` and `J_RD ≠ 0`. -/
theorem schottky_firstOrder {lam m e k h T φ ε₀ εr : ℝ} (he : 0 < e) (hε : 0 < ε₀) (hεr : 0 < εr)
    (hkT : 0 < k * T) (hJ : richardson lam m e k h T φ ≠ 0) :
    Tendsto (fun E => (schottkyCurrent lam m e k h T φ E ε₀ εr - richardson lam m e k h T φ) /
      (richardson lam m e k h T φ * (schottkyLowering e ε₀ εr E / (k * T)))) (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun E => schottkyLowering e ε₀ εr E / (k * T)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (schottkyLowering_tendsto e ε₀ εr).div_const (k * T)
      rwa [zero_div] at this
    · filter_upwards [self_mem_nhdsWithin] with E hE
      have hE : (0:ℝ) < E := hE
      unfold schottkyLowering
      exact (div_pos (sqrt_pos.2 (by positivity)) hkT).ne'
  have hslope : Tendsto (fun t : ℝ => (exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    have := (hasDerivAt_exp 0).tendsto_slope_zero
    simp only [zero_add, exp_zero, smul_eq_mul] at this
    refine this.congr (fun t => ?_)
    rw [div_eq_inv_mul]
  apply (hslope.comp hs).congr'
  filter_upwards [self_mem_nhdsWithin] with E hE
  simp only [Function.comp]
  rw [schottky_factor]
  have hE : (0:ℝ) < E := hE
  have hΔ : schottkyLowering e ε₀ εr E / (k * T) ≠ 0 := by
    unfold schottkyLowering
    exact (div_pos (sqrt_pos.2 (by positivity)) hkT).ne'
  field_simp

/-! ## 5. Diode with series resistance -/

/-- **Principal Lambert W is well defined.** For `z ≥ 0` there is exactly one `w ≥ 0` with
`w eʷ = z`. -/
theorem lambertW_existsUnique {z : ℝ} (hz : 0 ≤ z) : ∃! w, 0 ≤ w ∧ w * exp w = z := by
  have hc : ContinuousOn (fun w => w * exp w) (Icc 0 z) := by fun_prop
  have hz' : z ≤ z * exp z := by
    have := add_one_le_exp z
    nlinarith [exp_pos z]
  obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc hz hc ⟨by simpa using hz, hz'⟩
  refine ⟨w, ⟨hw.1, hwz⟩, fun y ⟨hy, hyz⟩ => ?_⟩
  have hmono : StrictMonoOn (fun w => w * exp w) (Ici 0) := by
    intro a ha b hb hab
    have ha : (0:ℝ) ≤ a := ha
    have : exp a < exp b := exp_lt_exp.2 hab
    have := exp_pos a
    simp only
    nlinarith
  exact hmono.injOn hy hw.1 (hyz.trans hwz.symm)

/-- Spec `diode-series-resistance-current`, with `W` the principal Lambert-W value at the stated
argument: `I = n k T/(e R) · W − I_s`. -/
def diodeCurrent (n k T e R Is w : ℝ) : ℝ := n * k * T / (e * R) * w - Is

/-- **Solves the model.** If `w eʷ = I_s R e/(n k T) · exp((V + I_s R) e/(n k T))`, then the spec
current satisfies the Shockley equation with series resistance,
`I = I_s (exp(e (V − I R)/(n k T)) − 1)`. -/
theorem diode_solves {n k T e R Is V w : ℝ} (hn : 0 < n) (hk : 0 < k) (hT : 0 < T) (he : 0 < e)
    (hR : 0 < R) (hIs : 0 < Is)
    (hw : w * exp w = Is * R * e / (n * k * T) * exp ((V + Is * R) * e / (n * k * T))) :
    diodeCurrent n k T e R Is w =
      Is * (exp (e * (V - diodeCurrent n k T e R Is w * R) / (n * k * T)) - 1) := by
  set Vt := n * k * T / e with hVt
  have hVt0 : 0 < Vt := by positivity
  have harg : e * (V - diodeCurrent n k T e R Is w * R) / (n * k * T) =
      (V + Is * R) * e / (n * k * T) - w := by
    unfold diodeCurrent; field_simp; ring
  rw [harg, exp_sub]
  have hexp : exp ((V + Is * R) * e / (n * k * T)) = w * exp w * (n * k * T) / (Is * R * e) := by
    rw [hw]; field_simp
  rw [hexp]
  have := exp_pos w
  unfold diodeCurrent
  field_simp

/-- **Uniqueness.** The Shockley equation with series resistance has at most one solution `I`. -/
theorem diode_unique {n k T e R Is V I₁ I₂ : ℝ} (hn : 0 < n) (hk : 0 < k) (hT : 0 < T)
    (he : 0 < e) (hR : 0 < R) (hIs : 0 < Is)
    (h₁ : I₁ = Is * (exp (e * (V - I₁ * R) / (n * k * T)) - 1))
    (h₂ : I₂ = Is * (exp (e * (V - I₂ * R) / (n * k * T)) - 1)) : I₁ = I₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : e * (V - I₂ * R) / (n * k * T) < e * (V - I₁ * R) / (n * k * T) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      apply mul_lt_mul_of_pos_left _ he
      nlinarith
    have := exp_lt_exp.2 this
    nlinarith
  · have : e * (V - I₁ * R) / (n * k * T) < e * (V - I₂ * R) / (n * k * T) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      apply mul_lt_mul_of_pos_left _ he
      nlinarith
    have := exp_lt_exp.2 this
    nlinarith

end Stoodfast.Fields.EM.Emission

end

#print axioms Stoodfast.Fields.EM.Emission.johnson_derived
#print axioms Stoodfast.Fields.EM.Emission.johnson_classical
#print axioms Stoodfast.Fields.EM.Emission.johnson_wien
#print axioms Stoodfast.Fields.EM.Emission.paschen_iff
#print axioms Stoodfast.Fields.EM.Emission.paschen_left
#print axioms Stoodfast.Fields.EM.Emission.paschen_large
#print axioms Stoodfast.Fields.EM.Emission.childLangmuir_zero
#print axioms Stoodfast.Fields.EM.Emission.childLangmuir_large
#print axioms Stoodfast.Fields.EM.Emission.schottky_zeroField
#print axioms Stoodfast.Fields.EM.Emission.schottky_firstOrder
#print axioms Stoodfast.Fields.EM.Emission.lambertW_existsUnique
#print axioms Stoodfast.Fields.EM.Emission.diode_solves
#print axioms Stoodfast.Fields.EM.Emission.diode_unique
