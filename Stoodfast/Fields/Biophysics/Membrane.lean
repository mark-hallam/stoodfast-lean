/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Fields.Chemistry.Asymptotics

/-!
# Fields · biophysics · membranes, channels and receptors

The Goldman–Hodgkin–Katz current and voltage equations, the Hille conductance of a pore
with access resistance, and the Berg–Purcell capture rate of a cell with receptor patches.

## Main results

* `ghkCurrent_reversal`, `ghkCurrent_nernst`: the GHK current of one ion vanishes at, and
  only at, the Nernst potential `(RT/zF) ln(c_o/c_i)`;
  `ghkCurrent_depolarised`: `I/(P z² F² V c_i/(RT)) → 1` as `V → ∞`.
* `ghkVoltage_of_zero_current`: if the GHK currents of K⁺, Na⁺ and Cl⁻ sum to zero at a
  non-zero voltage, that voltage is the GHK voltage equation;
  `ghkVoltage_potassium`, `ghkVoltage_chloride`: the single-ion Nernst cases.
* `hille_resistance`: the resistance is the pore resistance plus two access resistances
  `ρ/(4a)`; `hille_short`: at `L = 0` the conductance is `2a/ρ`; `hille_long`:
  `g/(π a²/(ρ L)) → 1` as `L → ∞`.
* `bergPurcell_inv`: `1/J = 1/(4π D a c) + 1/(4 D c N s)` (the two diffusive resistances
  add); `bergPurcell_many`: `J → 4π D a c` as `N → ∞`; `bergPurcell_few`:
  `J/(4 D c N s) → 1` as `N → 0`.

## Assumptions

The GHK current equation (Nernst–Planck with a uniform field) is taken as the definition of
each ion's current; the voltage equation is derived from it. The Hille and Berg–Purcell
expressions are taken as definitions and decomposed.

## Not proved

The constant-field solution of the Nernst–Planck equation; the access resistance of a disk;
the Berg–Purcell interpolation itself; the vanishing-voltage limit of the GHK current.
-/

noncomputable section

namespace Stoodfast.Fields.Biophysics.Membrane

open Real Filter Topology Stoodfast.Fields.Chemistry.Asymptotics

/-! ## Goldman–Hodgkin–Katz current -/

/-- GHK current density of one ion species (the spec's exact form),
`I = P z² F² V/(RT) · (c_i − c_o e^{−zFV/RT})/(1 − e^{−zFV/RT})`. -/
def ghkCurrent (R T F P z V ci co : ℝ) : ℝ :=
  P * z ^ 2 * F ^ 2 * V / (R * T) * (ci - co * exp (-z * F * V / (R * T))) /
    (1 - exp (-z * F * V / (R * T)))

/-- **At the Nernst potential the current vanishes.** -/
theorem ghkCurrent_nernst {R T F z ci co : ℝ} (P : ℝ) (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0)
    (hz : z ≠ 0) (hci : 0 < ci) (hco : 0 < co) :
    ghkCurrent R T F P z (R * T / (z * F) * log (co / ci)) ci co = 0 := by
  unfold ghkCurrent
  have he : -z * F * (R * T / (z * F) * log (co / ci)) / (R * T) = log (ci / co) := by
    rw [Real.log_div hco.ne' hci.ne', Real.log_div hci.ne' hco.ne']
    field_simp
    ring
  rw [he, exp_log (by positivity)]
  have : ci - co * (ci / co) = 0 := by
    field_simp
    ring
  rw [this]
  simp

/-- **Reversal potential.** If the GHK current of an ion vanishes at a non-zero voltage, that
voltage is the Nernst potential `(RT/zF) ln(c_o/c_i)`. -/
theorem ghkCurrent_reversal {R T F P z V ci co : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0)
    (hP : P ≠ 0) (hz : z ≠ 0) (hV : V ≠ 0) (hci : 0 < ci) (hco : 0 < co)
    (h : ghkCurrent R T F P z V ci co = 0) : V = R * T / (z * F) * log (co / ci) := by
  unfold ghkCurrent at h
  have hu : -z * F * V / (R * T) ≠ 0 := by
    apply div_ne_zero _ (mul_ne_zero hR hT)
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz) hF) hV
  have hden : 1 - exp (-z * F * V / (R * T)) ≠ 0 := by
    intro h0
    apply hu
    have : exp (-z * F * V / (R * T)) = 1 := by linarith
    exact Real.exp_eq_one_iff _ |>.mp this
  have hpre : P * z ^ 2 * F ^ 2 * V / (R * T) ≠ 0 := by
    apply div_ne_zero _ (mul_ne_zero hR hT)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP (pow_ne_zero 2 hz)) (pow_ne_zero 2 hF)) hV
  have hnum : ci - co * exp (-z * F * V / (R * T)) = 0 := by
    rcases div_eq_zero_iff.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hpre
      · exact h2
    · exact absurd h1 hden
  have hexp : exp (-z * F * V / (R * T)) = ci / co := by
    rw [eq_div_iff hco.ne']
    linarith
  have hlog : -z * F * V / (R * T) = log (ci / co) := by
    rw [← hexp, log_exp]
  rw [Real.log_div hco.ne' hci.ne']
  rw [Real.log_div hci.ne' hco.ne'] at hlog
  have hlog' : log co - log ci = z * F * V / (R * T) := by
    have : -z * F * V / (R * T) = -(z * F * V / (R * T)) := by ring
    linarith
  rw [hlog']
  field_simp

/-- **Strong depolarisation** (spec `limits[0]`): for `zF/(RT) > 0` and `c_i > 0`,
`I/(P z² F² V c_i/(RT)) → 1` as `V → ∞`. Only the inside concentration drives the current. -/
theorem ghkCurrent_depolarised {R T F P z ci : ℝ} (co : ℝ) (hR : 0 < R) (hT : 0 < T)
    (hF : 0 < F) (hP : P ≠ 0) (hz : 0 < z) (hci : 0 < ci) :
    Tendsto (fun V => ghkCurrent R T F P z V ci co / (P * z ^ 2 * F ^ 2 * V * ci / (R * T)))
      atTop (𝓝 1) := by
  have hk : 0 < z * F / (R * T) := by positivity
  have hE : Tendsto (fun V : ℝ => exp (-(z * F / (R * T) * V))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
  have hnum := (tendsto_const_nhds (x := ci)).sub (hE.const_mul co)
  have hden := ((tendsto_const_nhds (x := (1 : ℝ))).sub hE).const_mul ci
  have hq := hnum.div hden (by simp [hci.ne'])
  have hval : (ci - co * 0) / (ci * (1 - 0)) = 1 := by
    rw [mul_zero, sub_zero, sub_zero, mul_one, div_self hci.ne']
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with V hV
  rw [Pi.div_apply]
  unfold ghkCurrent
  have harg : -z * F * V / (R * T) = -(z * F / (R * T) * V) := by ring
  rw [harg]
  have hlt : exp (-(z * F / (R * T) * V)) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -(z * F / (R * T) * V) < 0 by
      have : 0 < z * F / (R * T) * V := by positivity
      linarith)
    rwa [exp_zero] at h
  have h1 : 1 - exp (-(z * F / (R * T) * V)) ≠ 0 := by linarith
  field_simp

/-! ## Goldman–Hodgkin–Katz voltage -/

/-- GHK voltage equation for K⁺, Na⁺ and Cl⁻ (the spec's exact form). -/
def ghkVoltage (R T F PK PNa PCl Ko Ki Nao Nai Clo Cli : ℝ) : ℝ :=
  R * T / F * log ((PK * Ko + PNa * Nao + PCl * Cli) / (PK * Ki + PNa * Nai + PCl * Clo))

/-- **Derivation from zero net current.** If the GHK currents of K⁺ and Na⁺ (valence `+1`)
and Cl⁻ (valence `−1`) sum to zero at a non-zero membrane voltage `V`, then `V` is given by
the GHK voltage equation. -/
theorem ghkVoltage_of_zero_current {R T F PK PNa PCl Ko Ki Nao Nai Clo Cli V : ℝ}
    (hR : R ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hV : V ≠ 0)
    (hin : 0 < PK * Ki + PNa * Nai + PCl * Clo) (hout : 0 < PK * Ko + PNa * Nao + PCl * Cli)
    (h : ghkCurrent R T F PK 1 V Ki Ko + ghkCurrent R T F PNa 1 V Nai Nao +
      ghkCurrent R T F PCl (-1) V Cli Clo = 0) :
    V = ghkVoltage R T F PK PNa PCl Ko Ki Nao Nai Clo Cli := by
  unfold ghkCurrent at h
  have e1 : -(1 : ℝ) * F * V / (R * T) = -(F * V / (R * T)) := by ring
  have e2 : -(-1 : ℝ) * F * V / (R * T) = F * V / (R * T) := by ring
  rw [e1, e2] at h
  have hu : F * V / (R * T) ≠ 0 := div_ne_zero (mul_ne_zero hF hV) (mul_ne_zero hR hT)
  have hEpos : 0 < exp (-(F * V / (R * T))) := exp_pos _
  have hE1 : exp (-(F * V / (R * T))) ≠ 1 := by
    intro h0
    exact hu (neg_eq_zero.mp ((Real.exp_eq_one_iff _).mp h0))
  have hinv : exp (F * V / (R * T)) = (exp (-(F * V / (R * T))))⁻¹ := by
    rw [exp_neg, inv_inv]
  rw [hinv] at h
  generalize hEdef : exp (-(F * V / (R * T))) = E at h hEpos hE1
  have h1 : 1 - E ≠ 0 := sub_ne_zero.mpr (Ne.symm hE1)
  have h2 : 1 - E⁻¹ ≠ 0 := by
    intro h0
    apply hE1
    have : E⁻¹ = 1 := by linarith
    exact inv_eq_one.mp this
  have hsum : PK * 1 ^ 2 * F ^ 2 * V / (R * T) * (Ki - Ko * E) / (1 - E) +
      PNa * 1 ^ 2 * F ^ 2 * V / (R * T) * (Nai - Nao * E) / (1 - E) +
      PCl * (-1) ^ 2 * F ^ 2 * V / (R * T) * (Cli - Clo * E⁻¹) / (1 - E⁻¹) =
      F ^ 2 * V / (R * T) / (1 - E) *
        ((PK * Ki + PNa * Nai + PCl * Clo) - E * (PK * Ko + PNa * Nao + PCl * Cli)) := by
    have h3 : (Cli - Clo * E⁻¹) / (1 - E⁻¹) = (Clo - Cli * E) / (1 - E) := by
      rw [div_eq_div_iff h2 h1]
      field_simp
      ring
    rw [mul_div_assoc _ (Cli - Clo * E⁻¹), h3]
    field_simp
    ring
  rw [hsum] at h
  have hpre : F ^ 2 * V / (R * T) / (1 - E) ≠ 0 :=
    div_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hF) hV) (mul_ne_zero hR hT)) h1
  have hkey : PK * Ki + PNa * Nai + PCl * Clo = E * (PK * Ko + PNa * Nao + PCl * Cli) := by
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hpre
    · linarith
  have hEq : E = (PK * Ki + PNa * Nai + PCl * Clo) / (PK * Ko + PNa * Nao + PCl * Cli) := by
    rw [eq_div_iff hout.ne']
    linarith
  have hlog : -(F * V / (R * T)) = log E := by rw [← hEdef, log_exp]
  rw [hEq, Real.log_div hin.ne' hout.ne'] at hlog
  have hlog' : log ((PK * Ko + PNa * Nao + PCl * Cli) / (PK * Ki + PNa * Nai + PCl * Clo)) =
      F * V / (R * T) := by
    rw [Real.log_div hout.ne' hin.ne']
    linarith
  unfold ghkVoltage
  rw [hlog']
  field_simp

/-- **Potassium-only membrane** (spec `limits[0]`, exact at `P_Na = P_Cl = 0`): the Nernst
potential of K⁺. -/
theorem ghkVoltage_potassium {PK : ℝ} (R T F Ko Ki Nao Nai Clo Cli : ℝ) (hPK : PK ≠ 0) :
    ghkVoltage R T F PK 0 0 Ko Ki Nao Nai Clo Cli = R * T / F * log (Ko / Ki) := by
  unfold ghkVoltage
  simp only [zero_mul, add_zero]
  rw [mul_div_mul_left _ _ hPK]

/-- **Chloride-only membrane** (spec `limits[2]`, exact at `P_K = P_Na = 0`): the Nernst
potential of Cl⁻, `−(RT/F) ln(Cl_o/Cl_i)`. -/
theorem ghkVoltage_chloride {PCl Clo Cli : ℝ} (R T F Ko Ki Nao Nai : ℝ) (hP : PCl ≠ 0)
    (ho : 0 < Clo) (hi : 0 < Cli) :
    ghkVoltage R T F 0 0 PCl Ko Ki Nao Nai Clo Cli = -(R * T / F) * log (Clo / Cli) := by
  unfold ghkVoltage
  simp only [zero_mul, zero_add]
  rw [mul_div_mul_left _ _ hP, Real.log_div hi.ne' ho.ne', Real.log_div ho.ne' hi.ne']
  ring

/-! ## Hille conductance with access resistance -/

/-- Conductance of a cylindrical pore with access resistance (the spec's exact form),
`g = 1/(ρ L/(π a²) + ρ/(2a))`. -/
def hille (ρ L a : ℝ) : ℝ := 1 / (ρ * L / (π * a ^ 2) + ρ / (2 * a))

/-- **Resistances in series.** `1/g` is the pore resistance `ρ L/(π a²)` plus two disk
access resistances `ρ/(4a)`, one at each mouth. -/
theorem hille_resistance (ρ L a : ℝ) :
    1 / hille ρ L a = ρ * L / (π * a ^ 2) + 2 * (ρ / (4 * a)) := by
  unfold hille
  rw [one_div_one_div]
  ring

/-- **Vanishingly short pore** (spec `limits[1]`, exact at `L = 0`): `g = 2a/ρ`. -/
theorem hille_short (ρ a : ℝ) : hille ρ 0 a = 2 * a / ρ := by
  unfold hille
  rw [mul_zero, zero_div, zero_add, one_div_div]

/-- **Long pore** (spec `limits[0]`): `g/(π a²/(ρ L)) → 1` as `L → ∞`. -/
theorem hille_long {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) :
    Tendsto (fun L => hille ρ L a / (π * a ^ 2 / (ρ * L))) atTop (𝓝 1) := by
  have hk : 0 < ρ / (π * a ^ 2) := by positivity
  refine (tendsto_mul_div_mul_add_atTop hk (ρ / (2 * a))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  unfold hille
  field_simp

/-! ## Berg–Purcell capture rate -/

/-- Berg–Purcell capture rate of a sphere with `N` absorbing disks (the spec's exact form),
`J = 4π D a c N s/(N s + π a)`. -/
def bergPurcell (D a c N s : ℝ) : ℝ := 4 * π * D * a * c * N * s / (N * s + π * a)

/-- **Diffusive resistances add.** `1/J = 1/(4π D a c) + 1/(4 D c N s)`: the fully absorbing
sphere in series with `N` independent disks. -/
theorem bergPurcell_inv {D a c N s : ℝ} (hD : 0 < D) (ha : 0 < a) (hc : 0 < c) (hN : 0 < N)
    (hs : 0 < s) :
    1 / bergPurcell D a c N s = 1 / (4 * π * D * a * c) + 1 / (4 * D * c * N * s) := by
  unfold bergPurcell
  have h1 : 0 < N * s + π * a := by positivity
  field_simp

/-- **Many receptors** (spec `limits[0]`): `J → 4π D a c` as `N → ∞`. -/
theorem bergPurcell_many {s : ℝ} (D a c : ℝ) (hs : 0 < s) :
    Tendsto (fun N => bergPurcell D a c N s) atTop (𝓝 (4 * π * D * a * c)) := by
  have h := (tendsto_mul_div_mul_add_atTop hs (π * a)).const_mul (4 * π * D * a * c)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards with N
  unfold bergPurcell
  rw [mul_comm s N]
  ring

/-- **Few receptors** (spec `limits[1]`): `J/(4 D c N s) → 1` as `N → 0⁺`. -/
theorem bergPurcell_few {D a c s : ℝ} (hD : 0 < D) (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) :
    Tendsto (fun N => bergPurcell D a c N s / (4 * D * c * N * s)) (𝓝[>] 0) (𝓝 1) := by
  have hpa : 0 < π * a := by positivity
  have hcont : ContinuousAt (fun N : ℝ => N * s + π * a) 0 := by fun_prop
  have hne : (0 : ℝ) * s + π * a ≠ 0 := by simp [hpa.ne']
  have hc' : ContinuousAt (fun N : ℝ => π * a / (N * s + π * a)) 0 :=
    continuousAt_const.div hcont hne
  have ht : Tendsto (fun N : ℝ => π * a / (N * s + π * a)) (𝓝 0) (𝓝 1) := by
    convert hc'.tendsto using 2
    simp [hpa.ne']
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with N hN
  have hN' : 0 < N := hN
  unfold bergPurcell
  rw [div_div, eq_comm, div_eq_div_iff (by positivity) (by positivity)]
  ring

end Stoodfast.Fields.Biophysics.Membrane

#print axioms Stoodfast.Fields.Biophysics.Membrane.ghkCurrent_reversal
#print axioms Stoodfast.Fields.Biophysics.Membrane.ghkCurrent_nernst
#print axioms Stoodfast.Fields.Biophysics.Membrane.ghkCurrent_depolarised
#print axioms Stoodfast.Fields.Biophysics.Membrane.ghkVoltage_of_zero_current
#print axioms Stoodfast.Fields.Biophysics.Membrane.hille_resistance
#print axioms Stoodfast.Fields.Biophysics.Membrane.hille_long
#print axioms Stoodfast.Fields.Biophysics.Membrane.bergPurcell_inv
#print axioms Stoodfast.Fields.Biophysics.Membrane.bergPurcell_many
#print axioms Stoodfast.Fields.Biophysics.Membrane.bergPurcell_few
