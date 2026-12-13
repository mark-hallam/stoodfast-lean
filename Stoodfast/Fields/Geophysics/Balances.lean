/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · geophysics · balance laws and exact closed forms

Formulas that are the solution of a stated balance (isostasy, hydrostatic equilibrium of
fresh and salt water, the time-average equation, gradient-wind balance, the Dix relation),
and exact special values, limits and integrals of closed forms used in gravity, geodesy,
seismology and meteorology. Sources: W. Lowrie, *Fundamentals of Geophysics*, 2nd ed.
(to check); J. R. Holton, *An Introduction to Dynamic Meteorology*, 4th ed., sections 1.6 and
3.2 (to check); C. H. Dix, *Geophysics* 20, 68 (1955) (to check); T. Utsu, *Geophys. Mag.* 30,
521 (1961) (to check).

## Main results

No `sorry`, no new axioms.
* `airy_root_iff`: equal column masses `ρ_c (h + r) = ρ_m r` hold exactly when
  `r = ρ_c h/(ρ_m − ρ_c)`.
* `ghybenHerzberg_iff`: `ρ_s z = ρ_f (z + h)` exactly when `z = ρ_f/(ρ_s − ρ_f) · h`.
* `wyllie_iff`: `Δt = φ Δt_f + (1 − φ) Δt_ma` exactly when
  `φ = (Δt − Δt_ma)/(Δt_f − Δt_ma)`.
* `gradientWind_balance`, `gradientWind_nonneg`: the spec's speed solves
  `V²/R + 2Ω sin φ · V = G/ρ` and is non-negative.
* `dix_of_rms`: the interval velocity follows from the additivity of `V² t`;
  `dix_surface`, `dix_uniform` are the spec's two limits.
* `somigliana_equator`, `somigliana_pole`: normal gravity is `g_e` at the equator and `g_p` at
  the pole.
* `darwinRadau_homogeneous`, `darwinRadau_condensed`: the values `2/5` and `2/15`.
* `bouguer_tendsto`: the disk attraction tends to the infinite-slab value `2π G ρ h`.
* `omori_integral`, `omori_p_one`, `omori_saturation`: the Omori–Utsu count in closed form
  for `p ≠ 1`, the logarithmic form for `p = 1`, and the finite total `n₀ c/(p − 1)` for
  `p > 1`.
* `hypsometric_closed_form`, `hypsometric_isothermal`: the hypsometric integral evaluated.

## Assumptions

The balances are hypotheses of the `iff` statements; the remaining formulas are taken as
definitions (Somigliana's closed form, the Darwin–Radau relation, the on-axis attraction of a
disk, the Omori–Utsu rate, a constant lapse rate).

## Not proved

The physical derivations of those definitions (potential theory of the level ellipsoid,
Clairaut theory, the gravity integral of a disk); first-order asymptotic limits not listed.
-/

noncomputable section

namespace Stoodfast.Fields.Geophysics.Balances

open Real Filter Topology

/-! ## Linear balances -/

/-- **Airy–Heiskanen root.** A crustal column with topography `h` and root `r` (crust density
`ρ_c`, mantle density `ρ_m ≠ ρ_c`) has the same mass as the reference column, that is
`ρ_c (h + r) = ρ_m r`, exactly when `r = ρ_c h/(ρ_m − ρ_c)`. -/
theorem airy_root_iff {ρc ρm : ℝ} (h r : ℝ) (hρ : ρm ≠ ρc) :
    ρc * (h + r) = ρm * r ↔ r = ρc * h / (ρm - ρc) := by
  have hd : ρm - ρc ≠ 0 := sub_ne_zero.2 hρ
  rw [eq_div_iff hd]
  constructor <;> intro H <;> linarith

/-- **Ghyben–Herzberg.** The fresh-water column of height `z + h` (density `ρ_f`) balances the
salt-water column of height `z` (density `ρ_s ≠ ρ_f`) exactly when
`z = ρ_f/(ρ_s − ρ_f) · h`. -/
theorem ghybenHerzberg_iff {ρf ρs : ℝ} (h z : ℝ) (hρ : ρs ≠ ρf) :
    ρs * z = ρf * (z + h) ↔ z = ρf / (ρs - ρf) * h := by
  have hd : ρs - ρf ≠ 0 := sub_ne_zero.2 hρ
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  constructor <;> intro H <;> linarith

/-- **Wyllie time average.** The transit time is the volume-weighted mean
`Δt = φ Δt_f + (1 − φ) Δt_ma` exactly when `φ = (Δt − Δt_ma)/(Δt_f − Δt_ma)`. -/
theorem wyllie_iff {dtf dtma : ℝ} (dt φ : ℝ) (hd : dtf ≠ dtma) :
    dt = φ * dtf + (1 - φ) * dtma ↔ φ = (dt - dtma) / (dtf - dtma) := by
  have hd' : dtf - dtma ≠ 0 := sub_ne_zero.2 hd
  rw [eq_div_iff hd']
  constructor <;> intro H <;> linarith

/-! ## Gradient wind -/

/-- Cyclonic gradient-wind speed
`V = −Ω sin φ · R + √((Ω sin φ · R)² + R G/ρ)`. -/
def gradientWind (G ρ φ R Ω : ℝ) : ℝ :=
  -Ω * sin φ * R + √((Ω * sin φ * R) ^ 2 + R * G / ρ)

/-- **Gradient-wind balance.** For `R > 0`, `ρ > 0` and `G ≥ 0` the spec's speed satisfies
centrifugal plus Coriolis equals pressure-gradient force per unit mass:
`V²/R + 2Ω sin φ · V = G/ρ`. -/
theorem gradientWind_balance {G ρ R : ℝ} (φ Ω : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hG : 0 ≤ G) :
    gradientWind G ρ φ R Ω ^ 2 / R + 2 * Ω * sin φ * gradientWind G ρ φ R Ω = G / ρ := by
  have hG' : 0 ≤ R * G / ρ := by positivity
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (Ω * sin φ * R)) hG')
  set s := √((Ω * sin φ * R) ^ 2 + R * G / ρ) with hsdef
  have hV : gradientWind G ρ φ R Ω = -Ω * sin φ * R + s := rfl
  have hs' : s ^ 2 * ρ = (Ω * sin φ * R) ^ 2 * ρ + R * G := by
    rw [hs]
    field_simp
  rw [hV, div_add' _ _ _ hR.ne', div_eq_div_iff hR.ne' hρ.ne']
  linear_combination hs'

/-- The gradient-wind speed is non-negative when `R G/ρ ≥ 0`. -/
theorem gradientWind_nonneg {G ρ R : ℝ} (φ Ω : ℝ) (hG : 0 ≤ R * G / ρ) :
    0 ≤ gradientWind G ρ φ R Ω := by
  unfold gradientWind
  have h1 : |Ω * sin φ * R| ≤ √((Ω * sin φ * R) ^ 2 + R * G / ρ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 := le_abs_self (Ω * sin φ * R)
  linarith

/-! ## Dix interval velocity -/

/-- Dix interval velocity `V_int = √((V₂² t₂ − V₁² t₁)/(t₂ − t₁))`. -/
def dix (V1 t1 V2 t2 : ℝ) : ℝ := √((V2 ^ 2 * t2 - V1 ^ 2 * t1) / (t2 - t1))

/-- **Dix's formula from the root-mean-square definition.** If the squared RMS velocities
add in time, `V₂² t₂ = V₁² t₁ + v² (t₂ − t₁)`, with `v ≥ 0` and `t₂ ≠ t₁`, then the layer
velocity `v` is the Dix interval velocity. -/
theorem dix_of_rms {V1 t1 V2 t2 v : ℝ} (hv : 0 ≤ v) (ht : t2 ≠ t1)
    (h : V2 ^ 2 * t2 = V1 ^ 2 * t1 + v ^ 2 * (t2 - t1)) : dix V1 t1 V2 t2 = v := by
  have hd : t2 - t1 ≠ 0 := sub_ne_zero.2 ht
  unfold dix
  have : (V2 ^ 2 * t2 - V1 ^ 2 * t1) / (t2 - t1) = v ^ 2 := by
    rw [div_eq_iff hd]
    linarith
  rw [this, Real.sqrt_sq hv]

/-- Upper reflector at the surface (spec `limits[0]`): `t₁ = 0` gives `V₂`. -/
theorem dix_surface {V2 t2 : ℝ} (V1 : ℝ) (hV : 0 ≤ V2) (ht : t2 ≠ 0) :
    dix V1 0 V2 t2 = V2 :=
  dix_of_rms hV ht (by ring)

/-- Uniform medium (spec `limits[1]`): `V₁ = V₂` gives `V₂`. -/
theorem dix_uniform {V t1 t2 : ℝ} (hV : 0 ≤ V) (ht : t2 ≠ t1) : dix V t1 V t2 = V :=
  dix_of_rms hV ht (by ring)

/-! ## Somigliana normal gravity -/

/-- Somigliana's closed form for normal gravity on the ellipsoid,
`γ(φ) = (a g_e cos²φ + b g_p sin²φ)/√(a² cos²φ + b² sin²φ)`. -/
def somigliana (a b ge gp φ : ℝ) : ℝ :=
  (a * ge * cos φ ^ 2 + b * gp * sin φ ^ 2) / √(a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2)

/-- Equator (spec `limits[0]`): `γ(0) = g_e`. -/
theorem somigliana_equator {a : ℝ} (b ge gp : ℝ) (ha : 0 < a) :
    somigliana a b ge gp 0 = ge := by
  simp only [somigliana, cos_zero, one_pow, mul_one, sin_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero]
  rw [Real.sqrt_sq ha.le]
  field_simp

/-- Pole (spec `limits[1]`): `γ(π/2) = g_p`. -/
theorem somigliana_pole {b : ℝ} (a ge gp : ℝ) (hb : 0 < b) :
    somigliana a b ge gp (π / 2) = gp := by
  simp only [somigliana, cos_pi_div_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sin_pi_div_two, one_pow, mul_one, zero_add]
  rw [Real.sqrt_sq hb.le]
  field_simp

/-! ## Darwin–Radau -/

/-- Darwin–Radau inertia factor `C/(M a²) = (2/3)(1 − (2/5) √(5q/(2f) − 1))`. -/
def darwinRadau (f q : ℝ) : ℝ := 2 / 3 * (1 - 2 / 5 * √(5 * q / (2 * f) - 1))

/-- Homogeneous body (spec `limits[0]`): the Maclaurin flattening `f = 5q/4` gives `2/5`. -/
theorem darwinRadau_homogeneous {q : ℝ} (hq : q ≠ 0) : darwinRadau (5 * q / 4) q = 2 / 5 := by
  unfold darwinRadau
  have : 5 * q / (2 * (5 * q / 4)) - 1 = 1 := by
    field_simp
    norm_num
  rw [this, Real.sqrt_one]
  norm_num

/-- Centrally condensed body (spec `limits[1]`): the Roche flattening `f = q/2` gives
`2/15`. -/
theorem darwinRadau_condensed {q : ℝ} (hq : q ≠ 0) : darwinRadau (q / 2) q = 2 / 15 := by
  unfold darwinRadau
  have : 5 * q / (2 * (q / 2)) - 1 = 2 ^ 2 := by
    field_simp
    norm_num
  rw [this, Real.sqrt_sq (by norm_num)]
  norm_num

/-! ## Bouguer slab -/

/-- Attraction of a uniform disk of thickness `h` and radius `R` at the centre of its upper
face, `Δg = 2π G ρ h (1 − h/(R + √(R² + h²)))`. -/
def bouguerDisk (G ρ h R : ℝ) : ℝ := 2 * π * G * ρ * h * (1 - h / (R + √(R ^ 2 + h ^ 2)))

/-- **Infinite slab** (spec `limits[0]`): as `R → ∞` the attraction tends to the classical
Bouguer correction `2π G ρ h`. -/
theorem bouguer_tendsto (G ρ h : ℝ) :
    Tendsto (fun R => bouguerDisk G ρ h R) atTop (𝓝 (2 * π * G * ρ * h)) := by
  have hden : Tendsto (fun R : ℝ => R + √(R ^ 2 + h ^ 2)) atTop atTop :=
    tendsto_atTop_mono (fun R => le_add_of_nonneg_right (Real.sqrt_nonneg _)) tendsto_id
  have h1 := ((tendsto_const_nhds (x := h)).div_atTop hden).const_sub 1
  have h2 := h1.const_mul (2 * π * G * ρ * h)
  rw [sub_zero, mul_one] at h2
  exact h2

/-! ## Omori–Utsu aftershock count -/

/-- Cumulative Omori–Utsu count `N(t) = n₀ c ∫₀^{t/c} (1 + s)^(−p) ds`, as a function of
`x = t/c`. -/
def omori (n0 c p x : ℝ) : ℝ := n0 * c * ∫ s in (0 : ℝ)..x, (1 + s) ^ (-p)

/-- The integrand `(1 + s)^(−p)` is interval integrable on `[0, x]` for `x ≥ 0`. -/
lemma omori_integrable (p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun s : ℝ => (1 + s) ^ (-p)) MeasureTheory.volume 0 x := by
  apply ContinuousOn.intervalIntegrable
  refine ContinuousOn.rpow_const (by fun_prop) fun s hs => Or.inl ?_
  rw [Set.uIcc_of_le hx] at hs
  have := hs.1
  linarith

/-- **Closed form for `p ≠ 1`.** `N = n₀ c ((1 + x)^(1 − p) − 1)/(1 − p)` for `x ≥ 0`. -/
theorem omori_integral {p x : ℝ} (n0 c : ℝ) (hp : p ≠ 1) (hx : 0 ≤ x) :
    omori n0 c p x = n0 * c * (((1 + x) ^ (1 - p) - 1) / (1 - p)) := by
  have hp' : 1 - p ≠ 0 := sub_ne_zero.2 (Ne.symm hp)
  have hint : ∫ s in (0 : ℝ)..x, (1 + s) ^ (-p) =
      (1 + x) ^ (1 - p) / (1 - p) - (1 + 0) ^ (1 - p) / (1 - p) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => (1 + s) ^ (1 - p) / (1 - p)) (fun s hs => ?_) (omori_integrable p hx)
    rw [Set.uIcc_of_le hx] at hs
    have hpos : 1 + s ≠ 0 := by
      have := hs.1
      linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by
      simpa using (hasDerivAt_id' s).const_add 1
    have h2 := (h1.rpow_const (p := 1 - p) (Or.inl hpos)).div_const (1 - p)
    convert h2 using 1
    have : 1 - p - 1 = -p := by ring
    rw [this]
    field_simp
  unfold omori
  rw [hint]
  simp only [add_zero, one_rpow]
  ring

/-- **`p = 1`** (spec `limits[2]`): `N = n₀ c ln(1 + x)` for `x ≥ 0`, the original Omori
form. -/
theorem omori_p_one {x : ℝ} (n0 c : ℝ) (hx : 0 ≤ x) :
    omori n0 c 1 x = n0 * c * log (1 + x) := by
  have hint : ∫ s in (0 : ℝ)..x, (1 + s) ^ (-(1 : ℝ)) = log (1 + x) - log (1 + 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => log (1 + s)) (fun s hs => ?_) (omori_integrable 1 hx)
    rw [Set.uIcc_of_le hx] at hs
    have hpos : 1 + s ≠ 0 := by
      have := hs.1
      linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by
      simpa using (hasDerivAt_id' s).const_add 1
    have h2 := h1.log hpos
    convert h2 using 1
    rw [Real.rpow_neg_one, one_div]
  unfold omori
  rw [hint]
  simp

/-- **Finite total for `p > 1`** (spec `limits[1]`): `N → n₀ c/(p − 1)` as `x = t/c → ∞`. -/
theorem omori_saturation {p : ℝ} (n0 c : ℝ) (hp : 1 < p) :
    Tendsto (fun x => omori n0 c p x) atTop (𝓝 (n0 * c / (p - 1))) := by
  have hshift : Tendsto (fun x : ℝ => 1 + x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h0 : Tendsto (fun x : ℝ => (1 + x) ^ (1 - p)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := p - 1) (by linarith)).comp hshift
    refine this.congr fun x => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  have h1 := ((h0.sub_const 1).div_const (1 - p)).const_mul (n0 * c)
  have hval : n0 * c * ((0 - 1) / (1 - p)) = n0 * c / (p - 1) := by
    have h1p : 1 - p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact (omori_integral n0 c hp.ne' hx).symm

/-! ## Hypsometric equation -/

/-- Hypsometric thickness with a constant lapse rate `Γ` of virtual temperature:
`ΔZ = R/(M g) ∫₀^{ln(p₁/p₂)} T₁ exp(−R Γ x/(M g)) dx`. -/
def hypsometric (R M g T1 Γ p1 p2 : ℝ) : ℝ :=
  R / (M * g) * ∫ x in (0 : ℝ)..log (p1 / p2), T1 * exp (-R * Γ * x / (M * g))

/-- **Closed form.** For `R, Γ, M, g ≠ 0`,
`ΔZ = (T₁/Γ)(1 − exp(−R Γ ln(p₁/p₂)/(M g)))`. -/
theorem hypsometric_closed_form {R M g Γ : ℝ} (T1 p1 p2 : ℝ) (hR : R ≠ 0) (hM : M ≠ 0)
    (hg : g ≠ 0) (hΓ : Γ ≠ 0) :
    hypsometric R M g T1 Γ p1 p2 =
      T1 / Γ * (1 - exp (-R * Γ * log (p1 / p2) / (M * g))) := by
  have hint : ∫ x in (0 : ℝ)..log (p1 / p2), T1 * exp (-R * Γ * x / (M * g)) =
      -(T1 * (M * g) / (R * Γ)) * exp (-R * Γ * log (p1 / p2) / (M * g)) -
        -(T1 * (M * g) / (R * Γ)) * exp (-R * Γ * 0 / (M * g)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -(T1 * (M * g) / (R * Γ)) * exp (-R * Γ * x / (M * g)))
      (fun x _ => ?_) ((by fun_prop : Continuous fun x : ℝ =>
        T1 * exp (-R * Γ * x / (M * g))).intervalIntegrable _ _)
    have h1 : HasDerivAt (fun x : ℝ => -R * Γ * x / (M * g)) (-R * Γ / (M * g)) x := by
      simpa using ((hasDerivAt_id' x).const_mul (-R * Γ)).div_const (M * g)
    have h2 := (h1.exp).const_mul (-(T1 * (M * g) / (R * Γ)))
    convert h2 using 1
    field_simp
  unfold hypsometric
  rw [hint]
  simp only [mul_zero, zero_div, exp_zero, mul_one]
  field_simp
  ring

/-- **Isothermal layer** (spec `limits[0]`): with `Γ = 0`,
`ΔZ = R T₁/(M g) · ln(p₁/p₂)`. -/
theorem hypsometric_isothermal (R M g T1 p1 p2 : ℝ) :
    hypsometric R M g T1 0 p1 p2 = R * T1 / (M * g) * log (p1 / p2) := by
  unfold hypsometric
  simp only [mul_zero, zero_mul, zero_div, exp_zero, mul_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  ring

end Stoodfast.Fields.Geophysics.Balances

end

#print axioms Stoodfast.Fields.Geophysics.Balances.airy_root_iff
#print axioms Stoodfast.Fields.Geophysics.Balances.ghybenHerzberg_iff
#print axioms Stoodfast.Fields.Geophysics.Balances.wyllie_iff
#print axioms Stoodfast.Fields.Geophysics.Balances.gradientWind_balance
#print axioms Stoodfast.Fields.Geophysics.Balances.dix_of_rms
#print axioms Stoodfast.Fields.Geophysics.Balances.somigliana_pole
#print axioms Stoodfast.Fields.Geophysics.Balances.darwinRadau_condensed
#print axioms Stoodfast.Fields.Geophysics.Balances.bouguer_tendsto
#print axioms Stoodfast.Fields.Geophysics.Balances.omori_integral
#print axioms Stoodfast.Fields.Geophysics.Balances.omori_p_one
#print axioms Stoodfast.Fields.Geophysics.Balances.omori_saturation
#print axioms Stoodfast.Fields.Geophysics.Balances.hypsometric_closed_form
