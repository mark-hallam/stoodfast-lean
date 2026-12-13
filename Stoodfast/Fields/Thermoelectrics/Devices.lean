/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · thermoelectrics · device formulas with constant properties

Closed forms of thermoelectric device theory (A. F. Ioffe, *Semiconductor Thermoelements and
Thermoelectric Cooling*, Infosearch 1957; H. J. Goldsmid, *Introduction to Thermoelectricity*,
Springer 2010; sections to check). Each formula is stated exactly as in its library spec.

## Main results

* `bipolar_tendsto_few_holes`, `bipolar_tendsto_few_electrons`: the minority band sets the
  bipolar thermal conductivity (spec `bipolar-thermal-conductivity`).
* `engineeringZT_eq`, `engineeringZT_const`: the three linear-property integrals evaluated;
  constant properties give `S² ΔT/(ρ κ)` (spec `engineering-figure-of-merit`).
* `ettingshausen_drop_le`, `ettingshausen_drop_at_best_current`, `ettingshausen_cold_root`,
  `ettingshausen_cold_unique`: the parabolic-profile drop is at most `Z_E T_c²/2`, reached at
  `J* = N B T_c/(ρ L)`; the spec's cold temperature is the unique positive solution of
  `T_h − T_c = Z_E T_c²/2` (spec `ettingshausen-cooler-max-delta-t`).
* `tegPower_le_matched`, `tegPower_matched`: the load power is largest at `R_L = R_i`, where
  it is `(S ΔT)²/(4 R_i)` (spec `teg-load-matched-power`).
* `tegEfficiency_tendsto_carnot`, `tegEfficiency_lt_carnot`: the generator efficiency is below
  the Carnot value and tends to it as `Z → ∞`
  (spec `thermoelectric-generator-max-efficiency`).
* `tecCOP_tendsto_carnot`: the cooler's best coefficient of performance tends to the Carnot
  value `T_c/(T_h − T_c)` as `Z → ∞` (spec `thermoelectric-cooler-max-cop`).
* `compatibility_tendsto_poor`: `s/zT → 1/(2 S T)` as `zT → 0`
  (spec `thermoelectric-compatibility-factor`).
* `npAreaRatio_minimises`: the spec's area ratio minimises the product `K R`, hence maximises
  the couple figure of merit (spec `np-leg-area-ratio-optimum`).
* `thermocoupleEMF_eq`, `thermocoupleEMF_eq_integral_seebeck`: the EMF integral in closed
  form, and as the integral of the Seebeck coefficient over temperature
  (spec `thermocouple-emf-integral`).
* `thomsonProfile_hasDerivAt`, `thomsonProfileDeriv_hasDerivAt`, `thomson_energy_balance`,
  `thomsonProfile_zero`, `thomsonProfile_one`: the leg temperature profile solves
  `k T″ − τ J T′ + ρ J² = 0` with the two end temperatures
  (spec `thomson-heat-leg-temperature-profile`).

## Assumptions

Temperature-independent material properties (in the engineering figure of merit: properties
linear between the two end values, as the spec states). The device formulas are definitions;
the Ettingshausen parabolic profile and the `K R` product are stated inside the theorems that
use them.

## Not proved

The transport theory behind the formulas; uniqueness of the Thomson profile; the remaining
stated limits (small `Z`, small temperature difference) of the efficiency and COP formulas.
-/

noncomputable section

namespace Stoodfast.Fields.Thermoelectrics.Devices

open Real Filter Topology

/-! ## Bipolar thermal conductivity -/

/-- Bipolar thermal conductivity `σ_e σ_h/(σ_e + σ_h) (S_h − S_e)² T`. -/
def bipolar (σe σh Se Sh T : ℝ) : ℝ := σe * σh / (σe + σh) * (Sh - Se) ^ 2 * T

/-- The formula is symmetric in the two bands' conductivities. -/
theorem bipolar_comm (σe σh Se Sh T : ℝ) : bipolar σe σh Se Sh T = bipolar σh σe Se Sh T := by
  unfold bipolar
  rw [mul_comm σe σh, add_comm σe σh]

/-- Few holes (spec `limits[0]`): as `σ_e → ∞` the bipolar term tends to
`σ_h (S_h − S_e)² T`. -/
theorem bipolar_tendsto_few_holes {σh : ℝ} (Se Sh T : ℝ) (hσh : 0 ≤ σh) :
    Tendsto (fun σe => bipolar σe σh Se Sh T) atTop (𝓝 (σh * (Sh - Se) ^ 2 * T)) := by
  have h0 : Tendsto (fun σe : ℝ => σh / σe) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun σe : ℝ => σh / (1 + σh / σe) * (Sh - Se) ^ 2 * T) atTop
      (𝓝 (σh / (1 + 0) * (Sh - Se) ^ 2 * T)) :=
    ((tendsto_const_nhds.div (h0.const_add 1) (by norm_num)).mul_const _).mul_const _
  rw [add_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σe hσe
  unfold bipolar
  have h2 : σe + σh ≠ 0 := by positivity
  have h3 : σh / (1 + σh / σe) = σe * σh / (σe + σh) := by field_simp
  rw [h3]

/-- Few electrons (spec `limits[1]`): as `σ_h → ∞` the bipolar term tends to
`σ_e (S_h − S_e)² T`. -/
theorem bipolar_tendsto_few_electrons {σe : ℝ} (Se Sh T : ℝ) (hσe : 0 ≤ σe) :
    Tendsto (fun σh => bipolar σe σh Se Sh T) atTop (𝓝 (σe * (Sh - Se) ^ 2 * T)) :=
  (bipolar_tendsto_few_holes Se Sh T hσe).congr fun σh => bipolar_comm σh σe Se Sh T

/-! ## Engineering figure of merit -/

/-- `∫₀¹ (a + (b − a) u) du = (a + b)/2`. -/
lemma integral_linear (a b : ℝ) : ∫ u in (0 : ℝ)..1, (a + (b - a) * u) = (a + b) / 2 := by
  have h : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => a * u + (b - a) * u ^ 2 / 2) (a + (b - a) * u) u := by
    intro u _
    have := ((hasDerivAt_id u).const_mul a).add
      (((hasDerivAt_pow 2 u).const_mul (b - a)).div_const 2)
    exact this.congr_deriv (by simp only [Nat.reduceSub]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- Engineering figure of merit for properties that vary linearly between their cold-side and
hot-side values, with the three averages written as integrals as in the spec. -/
def engineeringZT (Tc Th Sc Sh ρc ρh κc κh : ℝ) : ℝ :=
  (Th - Tc) * (∫ u in (0 : ℝ)..1, (Sc + (Sh - Sc) * u)) ^ 2 /
    ((∫ u in (0 : ℝ)..1, (ρc + (ρh - ρc) * u)) * ∫ u in (0 : ℝ)..1, (κc + (κh - κc) * u))

/-- The integrals evaluated: each average is the mean of the two end values. -/
theorem engineeringZT_eq (Tc Th Sc Sh ρc ρh κc κh : ℝ) :
    engineeringZT Tc Th Sc Sh ρc ρh κc κh =
      (Th - Tc) * ((Sc + Sh) / 2) ^ 2 / ((ρc + ρh) / 2 * ((κc + κh) / 2)) := by
  unfold engineeringZT
  rw [integral_linear, integral_linear, integral_linear]

/-- Temperature-independent properties (spec `limits[0]`): `ZT_eng = S² (T_h − T_c)/(ρ κ)`. -/
theorem engineeringZT_const (Tc Th S ρ κ : ℝ) :
    engineeringZT Tc Th S S ρ ρ κ κ = S ^ 2 * (Th - Tc) / (ρ * κ) := by
  rw [engineeringZT_eq, show (S + S) / 2 = S by ring, show (ρ + ρ) / 2 = ρ by ring,
    show (κ + κ) / 2 = κ by ring]
  ring

/-! ## Ettingshausen cooler -/

/-- Cold-side temperature of an Ettingshausen cooler at its best current and no heat load,
`(√(1 + 2 Z_E T_h) − 1)/Z_E`. -/
def ettingshausenCold (Z Th : ℝ) : ℝ := (√(1 + 2 * Z * Th) - 1) / Z

/-- The spec's largest temperature drop `T_h − (√(1 + 2 Z_E T_h) − 1)/Z_E`. -/
def ettingshausenDrop (Z Th : ℝ) : ℝ := Th - (√(1 + 2 * Z * Th) - 1) / Z

/-- **Best current.** For the parabolic profile `T(x) = T_c + (N B J T_c/κ) x − (ρ J²/(2κ)) x²`
the drop across the length `L` is at most `(N B)²/(ρ κ) · T_c²/2 = Z_E T_c²/2`, whatever the
current density `J`. (`NB` stands for the product `N B`.) -/
theorem ettingshausen_drop_le {ρ κ : ℝ} (NB Tc J L : ℝ) (hρ : 0 < ρ) (hκ : 0 < κ) :
    NB * J * Tc / κ * L - ρ * J ^ 2 / (2 * κ) * L ^ 2 ≤ NB ^ 2 / (ρ * κ) * Tc ^ 2 / 2 := by
  have key : NB ^ 2 / (ρ * κ) * Tc ^ 2 / 2 - (NB * J * Tc / κ * L - ρ * J ^ 2 / (2 * κ) * L ^ 2) =
      ρ / (2 * κ) * (J * L - NB * Tc / ρ) ^ 2 := by
    field_simp
    ring
  have h : 0 ≤ ρ / (2 * κ) * (J * L - NB * Tc / ρ) ^ 2 := by positivity
  linarith

/-- The bound is reached at the current density `J* = N B T_c/(ρ L)`. -/
theorem ettingshausen_drop_at_best_current {ρ κ L : ℝ} (NB Tc : ℝ) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hL : 0 < L) :
    NB * (NB * Tc / (ρ * L)) * Tc / κ * L - ρ * (NB * Tc / (ρ * L)) ^ 2 / (2 * κ) * L ^ 2 =
      NB ^ 2 / (ρ * κ) * Tc ^ 2 / 2 := by
  field_simp
  ring

/-- **The spec's formula solves the model relation.** With `T_c` the spec's cold temperature,
the drop is `T_h − T_c = Z_E T_c²/2`, and `0 < T_c < T_h`. -/
theorem ettingshausen_cold_root {Z Th : ℝ} (hZ : 0 < Z) (hTh : 0 < Th) :
    ettingshausenDrop Z Th = Z * ettingshausenCold Z Th ^ 2 / 2 ∧
      0 < ettingshausenCold Z Th ∧ ettingshausenCold Z Th < Th := by
  have hpos : 0 < 2 * Z * Th := by positivity
  have hs := sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 2 * Z * Th)
  have hs1 : 1 < √(1 + 2 * Z * Th) := by
    rw [lt_sqrt (by norm_num)]
    linarith
  unfold ettingshausenDrop ettingshausenCold
  generalize √(1 + 2 * Z * Th) = s at hs hs1
  refine ⟨?_, div_pos (by linarith) hZ, ?_⟩
  · field_simp
    linear_combination (-1 : ℝ) * hs
  · rw [div_lt_iff₀ hZ]
    nlinarith

/-- Uniqueness: a positive cold temperature with `T_h − T_c = Z_E T_c²/2` is the spec's. -/
theorem ettingshausen_cold_unique {Z Th Tc : ℝ} (hZ : 0 < Z) (hTc : 0 < Tc)
    (h : Th - Tc = Z * Tc ^ 2 / 2) : Tc = ettingshausenCold Z Th := by
  have hsq : 1 + 2 * Z * Th = (Z * Tc + 1) ^ 2 := by linear_combination (2 * Z) * h
  unfold ettingshausenCold
  rw [hsq, sqrt_sq (by positivity)]
  field_simp
  ring

/-! ## Generator power into a load -/

/-- Power delivered to a load `R_L` by a generator of open-circuit voltage `S ΔT` and internal
resistance `R_i`: `(S ΔT)² R_L/(R_i + R_L)²`. -/
def tegPower (S dT Ri RL : ℝ) : ℝ := (S * dT) ^ 2 * RL / (Ri + RL) ^ 2

/-- Matched load (spec `limits[2]`): at `R_L = R_i` the power is `(S ΔT)²/(4 R_i)`. -/
theorem tegPower_matched {Ri : ℝ} (S dT : ℝ) (hRi : Ri ≠ 0) :
    tegPower S dT Ri Ri = (S * dT) ^ 2 / (4 * Ri) := by
  unfold tegPower
  field_simp
  ring

/-- **Maximum power transfer.** For positive resistances the load power never exceeds the
matched-load value. -/
theorem tegPower_le_matched {Ri RL : ℝ} (S dT : ℝ) (hRi : 0 < Ri) (hRL : 0 < RL) :
    tegPower S dT Ri RL ≤ (S * dT) ^ 2 / (4 * Ri) := by
  unfold tegPower
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (S * dT)) (sq_nonneg (Ri - RL))]

/-! ## Maximum efficiency and coefficient of performance -/

/-- `(m − a)/(m + b) → 1` as `m → ∞`. -/
lemma tendsto_sub_div_add (a b : ℝ) : Tendsto (fun m : ℝ => (m - a) / (m + b)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℝ => (a + b) / (m + b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ b tendsto_id)
  have h1 : Tendsto (fun m : ℝ => 1 - (a + b) / (m + b)) atTop (𝓝 (1 - 0)) := h0.const_sub 1
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (-b)] with m hm
  have h2 : m + b ≠ 0 := by linarith
  field_simp
  ring

/-- `√(1 + Z (T_h + T_c)/2) → ∞` as `Z → ∞`. -/
lemma tendsto_sqrt_one_add {Th Tc : ℝ} (hT : 0 < Th + Tc) :
    Tendsto (fun Z : ℝ => √(1 + Z * (Th + Tc) / 2)) atTop atTop := by
  have e : (fun Z : ℝ => 1 + Z * (Th + Tc) / 2) = fun Z => 1 + (Th + Tc) / 2 * Z := by
    funext Z; ring
  have h : Tendsto (fun Z : ℝ => 1 + Z * (Th + Tc) / 2) atTop atTop := by
    rw [e]
    exact tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop (by positivity))
  exact tendsto_sqrt_atTop.comp h

/-- Maximum generator efficiency
`(1 − T_c/T_h)(√(1 + Z T̄) − 1)/(√(1 + Z T̄) + T_c/T_h)`, `T̄ = (T_h + T_c)/2`. -/
def tegEfficiency (Th Tc Z : ℝ) : ℝ :=
  (1 - Tc / Th) * (√(1 + Z * (Th + Tc) / 2) - 1) / (√(1 + Z * (Th + Tc) / 2) + Tc / Th)

/-- Carnot limit (spec `limits[1]`): as `Z → ∞` the efficiency tends to `1 − T_c/T_h`. -/
theorem tegEfficiency_tendsto_carnot {Th Tc : ℝ} (hT : 0 < Th + Tc) :
    Tendsto (fun Z => tegEfficiency Th Tc Z) atTop (𝓝 (1 - Tc / Th)) := by
  have h := ((tendsto_sub_div_add 1 (Tc / Th)).comp (tendsto_sqrt_one_add hT)).const_mul
    (1 - Tc / Th)
  rw [mul_one] at h
  refine h.congr fun Z => ?_
  unfold tegEfficiency
  simp only [Function.comp_apply]
  ring

/-- The efficiency is strictly below the Carnot efficiency for `0 < T_c < T_h`. -/
theorem tegEfficiency_lt_carnot {Th Tc : ℝ} (Z : ℝ) (hTc : 0 < Tc) (hlt : Tc < Th) :
    tegEfficiency Th Tc Z < 1 - Tc / Th := by
  have hTh : 0 < Th := hTc.trans hlt
  have hm := sqrt_nonneg (1 + Z * (Th + Tc) / 2)
  have hc : 0 < Tc / Th := div_pos hTc hTh
  have ha : 0 < 1 - Tc / Th := sub_pos.mpr ((div_lt_one hTh).mpr hlt)
  have hq : (√(1 + Z * (Th + Tc) / 2) - 1) / (√(1 + Z * (Th + Tc) / 2) + Tc / Th) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  unfold tegEfficiency
  rw [mul_div_assoc]
  calc (1 - Tc / Th) * ((√(1 + Z * (Th + Tc) / 2) - 1) / (√(1 + Z * (Th + Tc) / 2) + Tc / Th))
      < (1 - Tc / Th) * 1 := mul_lt_mul_of_pos_left hq ha
    _ = 1 - Tc / Th := mul_one _

/-- Maximum coefficient of performance of a thermoelectric cooler,
`T_c/(T_h − T_c) · (√(1 + Z T̄) − T_h/T_c)/(√(1 + Z T̄) + 1)`. -/
def tecCOP (Tc Th Z : ℝ) : ℝ :=
  Tc / (Th - Tc) * (√(1 + Z * (Th + Tc) / 2) - Th / Tc) / (√(1 + Z * (Th + Tc) / 2) + 1)

/-- Ideal material (spec `limits[0]`): as `Z → ∞` the COP tends to the Carnot value
`T_c/(T_h − T_c)`. -/
theorem tecCOP_tendsto_carnot {Th Tc : ℝ} (hT : 0 < Th + Tc) :
    Tendsto (fun Z => tecCOP Tc Th Z) atTop (𝓝 (Tc / (Th - Tc))) := by
  have h := ((tendsto_sub_div_add (Th / Tc) 1).comp (tendsto_sqrt_one_add hT)).const_mul
    (Tc / (Th - Tc))
  rw [mul_one] at h
  refine h.congr fun Z => ?_
  unfold tecCOP
  simp only [Function.comp_apply]
  ring

/-! ## Compatibility factor -/

/-- Thermoelectric compatibility factor `(√(1 + zT) − 1)/(S T)`. -/
def compatibility (zT S T : ℝ) : ℝ := (√(1 + zT) - 1) / (S * T)

/-- Poor thermoelectric (spec `limits[0]`): `s/zT → 1/(2 S T)` as `zT → 0`, that is
`s ≈ zT/(2 S T)`. -/
theorem compatibility_tendsto_poor {S T : ℝ} (hS : S ≠ 0) (hT : T ≠ 0) :
    Tendsto (fun z => compatibility z S T / z) (𝓝[≠] 0) (𝓝 (1 / (2 * S * T))) := by
  have hc : Continuous (fun z : ℝ => 1 / (√(1 + z) + 1) / (S * T)) :=
    (continuous_const.div ((continuous_const.add continuous_id).sqrt.add continuous_const)
      (fun z => (add_pos_of_nonneg_of_pos (sqrt_nonneg _) one_pos).ne')).div_const _
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have e : 1 / (√(1 + 0) + 1) / (S * T) = 1 / (2 * S * T) := by
    rw [add_zero, sqrt_one, div_div]
    congr 1
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with z hz hz1
  have hz0 : z ≠ 0 := by simpa using hz
  have hs := sq_sqrt (by linarith [Set.mem_Ioi.mp hz1] : (0 : ℝ) ≤ 1 + z)
  have hp : √(1 + z) + 1 ≠ 0 := by positivity
  have key : √(1 + z) - 1 = z / (√(1 + z) + 1) := by
    rw [eq_div_iff hp]
    linear_combination hs
  unfold compatibility
  rw [key]
  field_simp

/-! ## Optimal leg-area ratio -/

/-- The spec's optimal area ratio `A_n/A_p = √(ρ_n κ_p/(ρ_p κ_n))`. -/
def npAreaRatio (ρn ρp κn κp : ℝ) : ℝ := √(ρn * κp / (ρp * κn))

/-- The product `K R` of thermal conductance and electrical resistance of a couple with
area ratio `x = A_n/A_p` (equal leg lengths), up to the common factor `L/A_p · A_p/L`:
`(ρ_n/x + ρ_p)(κ_n x + κ_p)`. -/
def krProduct (ρn ρp κn κp x : ℝ) : ℝ := (ρn / x + ρp) * (κn * x + κp)

/-- **The spec's ratio is the optimum.** For positive properties, `K R` at any area ratio
`x > 0` is at least its value at `√(ρ_n κ_p/(ρ_p κ_n))`; since `Z = (α_p − α_n)²/(K R)`, this
ratio maximises the couple figure of merit. -/
theorem npAreaRatio_minimises {ρn ρp κn κp x : ℝ} (hρn : 0 < ρn) (hρp : 0 < ρp)
    (hκn : 0 < κn) (hκp : 0 < κp) (hx : 0 < x) :
    krProduct ρn ρp κn κp (npAreaRatio ρn ρp κn κp) ≤ krProduct ρn ρp κn κp x := by
  have hs2 : npAreaRatio ρn ρp κn κp ^ 2 = ρn * κp / (ρp * κn) := sq_sqrt (by positivity)
  have hsp : 0 < npAreaRatio ρn ρp κn κp := sqrt_pos.mpr (by positivity)
  generalize npAreaRatio ρn ρp κn κp = s at hs2 hsp
  have ha : ρn * κp = ρp * κn * s ^ 2 := by
    rw [hs2]
    field_simp
  have key : krProduct ρn ρp κn κp x - krProduct ρn ρp κn κp s =
      ρp * κn * (x - s) ^ 2 / x := by
    unfold krProduct
    field_simp
    linear_combination (s - x) * ha
  have h : 0 ≤ ρp * κn * (x - s) ^ 2 / x := by positivity
  linarith

/-! ## Thermocouple EMF -/

/-- Thermocouple EMF for a relative Seebeck coefficient
`S(T) = a + b (T − T_r) + c (T − T_r)²`, written as in the spec with the scaled variable
`u = (T − T_r)/(T_m − T_r)`. -/
def thermocoupleEMF (Tr Tm a b c : ℝ) : ℝ :=
  (Tm - Tr) * ∫ u in (0 : ℝ)..1, (a + b * (Tm - Tr) * u + c * ((Tm - Tr) * u) ^ 2)

/-- The integral evaluated: `V = a ΔT + b ΔT²/2 + c ΔT³/3` with `ΔT = T_m − T_r`. The spec's
two limits are the cases `b = c = 0` and `c = 0` of this closed form. -/
theorem thermocoupleEMF_eq (Tr Tm a b c : ℝ) :
    thermocoupleEMF Tr Tm a b c =
      a * (Tm - Tr) + b * (Tm - Tr) ^ 2 / 2 + c * (Tm - Tr) ^ 3 / 3 := by
  unfold thermocoupleEMF
  have h : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => a * u + b * (Tm - Tr) * u ^ 2 / 2 + c * (Tm - Tr) ^ 2 * u ^ 3 / 3)
        (a + b * (Tm - Tr) * u + c * ((Tm - Tr) * u) ^ 2) u := by
    intro u _
    have := (((hasDerivAt_id u).const_mul a).add
      (((hasDerivAt_pow 2 u).const_mul (b * (Tm - Tr))).div_const 2)).add
      (((hasDerivAt_pow 3 u).const_mul (c * (Tm - Tr) ^ 2)).div_const 3)
    exact this.congr_deriv (by simp only [Nat.reduceSub]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- **The EMF is the integral of the Seebeck coefficient** from the reference to the measuring
junction temperature. -/
theorem thermocoupleEMF_eq_integral_seebeck (Tr Tm a b c : ℝ) :
    thermocoupleEMF Tr Tm a b c = ∫ T in Tr..Tm, (a + b * (T - Tr) + c * (T - Tr) ^ 2) := by
  have h : ∀ T ∈ Set.uIcc Tr Tm,
      HasDerivAt (fun T : ℝ => a * (T - Tr) + b * (T - Tr) ^ 2 / 2 + c * (T - Tr) ^ 3 / 3)
        (a + b * (T - Tr) + c * (T - Tr) ^ 2) T := by
    intro T _
    have hd : HasDerivAt (fun T : ℝ => T - Tr) 1 T := (hasDerivAt_id T).sub_const Tr
    have := ((hd.const_mul a).add (((hd.pow 2).const_mul b).div_const 2)).add
      (((hd.pow 3).const_mul c).div_const 3)
    exact this.congr_deriv (by simp only [Nat.reduceSub]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _), thermocoupleEMF_eq]
  ring

/-! ## Temperature profile of a leg with Thomson heat -/

/-- Temperature at fractional position `s = x/L` of a leg with end temperatures `T₀`, `T₁`,
Joule heat `ρ J²` and Thomson heat `−τ J dT/dx`. -/
def thomsonProfile (T0 T1 L k ρ τ J s : ℝ) : ℝ :=
  T0 + ρ * J / τ * L * s +
    (T1 - T0 - ρ * J * L / τ) * (exp (τ * J * L * s / k) - 1) / (exp (τ * J * L / k) - 1)

/-- First derivative of the profile with respect to `s`. -/
def thomsonProfileDeriv (T0 T1 L k ρ τ J s : ℝ) : ℝ :=
  ρ * J / τ * L +
    (T1 - T0 - ρ * J * L / τ) * (exp (τ * J * L * s / k) * (τ * J * L / k)) /
      (exp (τ * J * L / k) - 1)

/-- Second derivative of the profile with respect to `s`. -/
def thomsonProfileDeriv2 (T0 T1 L k ρ τ J s : ℝ) : ℝ :=
  (T1 - T0 - ρ * J * L / τ) * (exp (τ * J * L * s / k) * (τ * J * L / k) * (τ * J * L / k)) /
    (exp (τ * J * L / k) - 1)

/-- The stated first derivative is the derivative of the profile. -/
theorem thomsonProfile_hasDerivAt (T0 T1 L k ρ τ J s : ℝ) :
    HasDerivAt (fun s => thomsonProfile T0 T1 L k ρ τ J s)
      (thomsonProfileDeriv T0 T1 L k ρ τ J s) s := by
  have hin : HasDerivAt (fun s : ℝ => τ * J * L * s / k) (τ * J * L * 1 / k) s :=
    ((hasDerivAt_id s).const_mul (τ * J * L)).div_const k
  have h : HasDerivAt (fun s : ℝ => T0 + ρ * J / τ * L * s +
      (T1 - T0 - ρ * J * L / τ) * (exp (τ * J * L * s / k) - 1) / (exp (τ * J * L / k) - 1))
      _ s :=
    (((hasDerivAt_id s).const_mul (ρ * J / τ * L)).const_add T0).add
      (((hin.exp.sub_const 1).const_mul (T1 - T0 - ρ * J * L / τ)).div_const
        (exp (τ * J * L / k) - 1))
  exact h.congr_deriv (by unfold thomsonProfileDeriv; ring)

/-- The stated second derivative is the derivative of the first. -/
theorem thomsonProfileDeriv_hasDerivAt (T0 T1 L k ρ τ J s : ℝ) :
    HasDerivAt (fun s => thomsonProfileDeriv T0 T1 L k ρ τ J s)
      (thomsonProfileDeriv2 T0 T1 L k ρ τ J s) s := by
  have hin : HasDerivAt (fun s : ℝ => τ * J * L * s / k) (τ * J * L * 1 / k) s :=
    ((hasDerivAt_id s).const_mul (τ * J * L)).div_const k
  have h : HasDerivAt (fun s : ℝ => ρ * J / τ * L +
      (T1 - T0 - ρ * J * L / τ) * (exp (τ * J * L * s / k) * (τ * J * L / k)) /
        (exp (τ * J * L / k) - 1)) _ s :=
    ((((hin.exp.mul_const (τ * J * L / k)).const_mul (T1 - T0 - ρ * J * L / τ)).div_const
      (exp (τ * J * L / k) - 1))).const_add (ρ * J / τ * L)
  exact h.congr_deriv (by unfold thomsonProfileDeriv2; ring)

/-- **The profile solves the energy balance.** In the position `x = L s` the balance
`k T″ − τ J T′ + ρ J² = 0` reads `k T_ss/L² − τ J T_s/L + ρ J² = 0`. -/
theorem thomson_energy_balance {L k τ : ℝ} (T0 T1 ρ J s : ℝ) (hL : L ≠ 0) (hk : k ≠ 0)
    (hτ : τ ≠ 0) :
    k * thomsonProfileDeriv2 T0 T1 L k ρ τ J s / L ^ 2 -
      τ * J * thomsonProfileDeriv T0 T1 L k ρ τ J s / L + ρ * J ^ 2 = 0 := by
  unfold thomsonProfileDeriv2 thomsonProfileDeriv
  have e1 : k * ((T1 - T0 - ρ * J * L / τ) *
      (exp (τ * J * L * s / k) * (τ * J * L / k) * (τ * J * L / k)) /
      (exp (τ * J * L / k) - 1)) / L ^ 2 =
      τ * J * ((T1 - T0 - ρ * J * L / τ) * (exp (τ * J * L * s / k) * (τ * J * L / k)) /
      (exp (τ * J * L / k) - 1)) / L := by
    field_simp
  have e2 : τ * J * (ρ * J / τ * L) / L = ρ * J ^ 2 := by
    field_simp
  rw [e1]
  linear_combination -e2

/-- The profile takes the value `T₀` at `s = 0`. -/
theorem thomsonProfile_zero (T0 T1 L k ρ τ J : ℝ) : thomsonProfile T0 T1 L k ρ τ J 0 = T0 := by
  simp [thomsonProfile]

/-- The profile takes the value `T₁` at `s = 1` (for `τ J L/k ≠ 0`, so that the closed form
is not `0/0`). -/
theorem thomsonProfile_one {L k τ J : ℝ} (T0 T1 ρ : ℝ) (hL : L ≠ 0) (hk : k ≠ 0)
    (hτ : τ ≠ 0) (hJ : J ≠ 0) : thomsonProfile T0 T1 L k ρ τ J 1 = T1 := by
  have hx : τ * J * L / k ≠ 0 := by positivity
  have hE : exp (τ * J * L / k) - 1 ≠ 0 := by
    intro h
    exact hx (exp_eq_one_iff _ |>.mp (sub_eq_zero.mp h))
  have hfrac : (T1 - T0 - ρ * J * L / τ) * (exp (τ * J * L * 1 / k) - 1) /
      (exp (τ * J * L / k) - 1) = T1 - T0 - ρ * J * L / τ := by
    rw [mul_one]
    exact mul_div_cancel_right₀ _ hE
  unfold thomsonProfile
  rw [hfrac]
  ring

end Stoodfast.Fields.Thermoelectrics.Devices

#print axioms Stoodfast.Fields.Thermoelectrics.Devices.bipolar_tendsto_few_electrons
#print axioms Stoodfast.Fields.Thermoelectrics.Devices.engineeringZT_const
#print axioms Stoodfast.Fields.Thermoelectrics.Devices.ettingshausen_cold_root
#print axioms Stoodfast.Fields.Thermoelectrics.Devices.ettingshausen_cold_unique
#print axioms Stoodfast.Fields.Thermoelectrics.Devices.tegPower_le_matched
#print axioms Stoodfast.Fields.Thermoelectrics.Devices.tegEfficiency_tendsto_carnot
#print axioms Stoodfast.Fields.Thermoelectrics.Devices.tecCOP_tendsto_carnot
#print axioms Stoodfast.Fields.Thermoelectrics.Devices.compatibility_tendsto_poor
#print axioms Stoodfast.Fields.Thermoelectrics.Devices.npAreaRatio_minimises
#print axioms Stoodfast.Fields.Thermoelectrics.Devices.thermocoupleEMF_eq_integral_seebeck
#print axioms Stoodfast.Fields.Thermoelectrics.Devices.thomson_energy_balance
