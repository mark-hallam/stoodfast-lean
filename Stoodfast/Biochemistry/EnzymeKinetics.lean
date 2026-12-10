/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Feasibility.Biochemistry

/-!
# Biochemistry layer · enzyme kinetics: inhibition and the Lineweaver–Burk plot

This file extends the Michaelis–Menten derivation of `Stoodfast/Feasibility/Biochemistry.lean`
(which it imports and reuses: `Km`, `Vmax`, `rate`, `michaelis_menten`) to enzymes in the
presence of a reversible inhibitor `I`. Every mechanism below is a list of elementary steps
whose rates come from the physics layer's law of mass action
(`Stoodfast.Physics.Kinetics.massActionRate`); nothing is assumed about the answer.

**Competitive inhibition** (`I` binds only the free enzyme):
`E + S ⇌ ES → E + P`, `E + I ⇌ EI`. At an instant when both complexes are stationary,

  `v = V_max [S] / (K_M (1 + [I]/K_i) + [S])`,  `K_i = k₋ᵢ / kᵢ`.

**Mixed inhibition** (`I` binds the free enzyme with `K_i` and the complex with `K_i'`):
`E + S ⇌ ES → E + P`, `E + I ⇌ EI`, `ES + I ⇌ ESI`. At an instant when `ES`, `EI`, `ESI` are
stationary,

  `v = V_max [S] / (K_M (1 + [I]/K_i) + [S] (1 + [I]/K_i'))`.

**Non-competitive inhibition** is the special case `K_i = K_i'`:
`v = (V_max / (1 + [I]/K_i)) · [S] / (K_M + [S])`; **uncompetitive inhibition** is the case
`kᵢ = 0` (no `EI`): `v = V_max [S] / (K_M + [S] (1 + [I]/K_i'))`.

**Lineweaver–Burk**: `1/v = (K_M/V_max)(1/[S]) + 1/V_max`; competitive inhibition multiplies
the slope by `1 + [I]/K_i` and leaves the intercept; non-competitive inhibition multiplies
both by `1 + [I]/K_i` and leaves the `1/[S]`-intercept `−1/K_M`.

## Main definitions

* `Ki`: the inhibitor dissociation constant `K_i = k₋ᵢ / kᵢ`.
* `CompetitiveMechanism`: competitive inhibition under mass action.
* `MixedMechanism`: mixed inhibition under mass action.

## Main results

* `CompetitiveMechanism.enzyme_conserved`, `MixedMechanism.enzyme_conserved`: total enzyme
  (free plus all complexes) is constant, derived from the rate equations.
* `competitive_rate`, `mixed_rate`, `noncompetitive_rate`, `uncompetitive_rate`: the four
  rate laws, exactly, at any instant at which the enzyme complexes are stationary.
* `competitive_apparent_Km`: competitive inhibition is Michaelis–Menten with
  `K_M^app = K_M (1 + [I]/K_i)`.
* `competitive_no_inhibitor`: with no free inhibitor it is exactly Michaelis–Menten.
* `lineweaver_burk`, `lb_competitive`, `lb_noncompetitive`, `lb_x_intercept`: the
  double-reciprocal identities.

## Assumptions

The listed mechanisms are elementary and obey mass action (ideal, dilute,
well mixed); the stationarity of the complexes at the instant considered (the quasi-steady-
state hypothesis of Briggs and Haldane, a hypothesis here, not a theorem).

## Not proved

How close a real time course stays to the quasi-steady state; that a
real enzyme follows any of these mechanisms; inhibition with `ESI` turning over.

## References

* I. H. Segel, *Enzyme Kinetics* (Wiley, 1975), ch. 3 (simple inhibition systems:
  competitive, non-competitive, mixed) (chapter to check).
* A. Cornish-Bowden, *Fundamentals of Enzyme Kinetics*, 4th ed. (Wiley-Blackwell, 2012),
  ch. 6 (reversible inhibition) (chapter to check).
* H. Lineweaver and D. Burk, *J. Am. Chem. Soc.* 56, 658 (1934) — the double-reciprocal plot.
-/

noncomputable section

namespace Stoodfast.Biochemistry

open Stoodfast.Physics.Kinetics Stoodfast.Feasibility.Biochemistry

/-- Inhibitor dissociation constant `K_i = k₋ᵢ / kᵢ` of `E + I ⇌ EI`. -/
def Ki (ki kmi : ℝ) : ℝ := kmi / ki

/-! ## Competitive inhibition -/

/-- **Competitive inhibition** under mass action (Segel 1975, ch. 3): `E + S ⇌ ES → E + P`
(`k₁`, `k₋₁`, `k₂`) and `E + I ⇌ EI` (`kᵢ`, `k₋ᵢ`). `E S C P X I` are the concentrations of
free enzyme, substrate, `ES`, product, `EI` and free inhibitor. -/
structure CompetitiveMechanism (k₁ km₁ k₂ ki kmi : ℝ) (E S C P X I : ℝ → ℝ) : Prop where
  /-- Free enzyme: `d[E]/dt = −k₁[E][S] + k₋₁[ES] + k₂[ES] − kᵢ[E][I] + k₋ᵢ[EI]`. -/
  dE : ∀ t, HasDerivAt E (-(massActionRate k₁ [E t, S t]) + massActionRate km₁ [C t] +
    massActionRate k₂ [C t] - massActionRate ki [E t, I t] + massActionRate kmi [X t]) t
  /-- Substrate: `d[S]/dt = −k₁[E][S] + k₋₁[ES]`. -/
  dS : ∀ t, HasDerivAt S (-(massActionRate k₁ [E t, S t]) + massActionRate km₁ [C t]) t
  /-- Complex: `d[ES]/dt = k₁[E][S] − k₋₁[ES] − k₂[ES]`. -/
  dC : ∀ t, HasDerivAt C
    (massActionRate k₁ [E t, S t] - massActionRate km₁ [C t] - massActionRate k₂ [C t]) t
  /-- Product: `d[P]/dt = k₂[ES]`. -/
  dP : ∀ t, HasDerivAt P (massActionRate k₂ [C t]) t
  /-- Enzyme–inhibitor complex: `d[EI]/dt = kᵢ[E][I] − k₋ᵢ[EI]`. -/
  dX : ∀ t, HasDerivAt X (massActionRate ki [E t, I t] - massActionRate kmi [X t]) t
  /-- Free inhibitor: `d[I]/dt = −kᵢ[E][I] + k₋ᵢ[EI]`. -/
  dI : ∀ t, HasDerivAt I (-(massActionRate ki [E t, I t]) + massActionRate kmi [X t]) t

variable {k₁ km₁ k₂ ki kmi kj kmj : ℝ} {E S C P X Y I : ℝ → ℝ}

/-- **Enzyme is conserved** under competitive inhibition: `[E] + [ES] + [EI]` is constant. -/
theorem CompetitiveMechanism.enzyme_conserved
    (h : CompetitiveMechanism k₁ km₁ k₂ ki kmi E S C P X I) (t : ℝ) :
    E t + C t + X t = E 0 + C 0 + X 0 := by
  have hd : ∀ s, HasDerivAt (fun s => E s + C s + X s) 0 s := by
    intro s
    convert ((h.dE s).add (h.dC s)).add (h.dX s) using 1
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Competitive inhibition rate law**, derived from mass action. At an instant when `ES` and
`EI` are stationary, with total enzyme `E₀ = [E] + [ES] + [EI]`,
`d[P]/dt = V_max [S] / (K_M (1 + [I]/K_i) + [S])`. -/
theorem competitive_rate (h : CompetitiveMechanism k₁ km₁ k₂ ki kmi E S C P X I) (t : ℝ)
    (hk₁ : k₁ ≠ 0) (hkmi : kmi ≠ 0)
    (hden : Km k₁ km₁ k₂ * (1 + I t / Ki ki kmi) + S t ≠ 0)
    (hssC : deriv C t = 0) (hssX : deriv X t = 0) :
    deriv P t = Vmax k₂ (E 0 + C 0 + X 0) * S t /
      (Km k₁ km₁ k₂ * (1 + I t / Ki ki kmi) + S t) := by
  have h1 := (h.dC t).deriv
  have h2 := (h.dX t).deriv
  rw [hssC] at h1; rw [hssX] at h2
  simp only [massActionRate_two, massActionRate_one] at h1 h2
  have hE := h.enzyme_conserved t
  set E₀ := E 0 + C 0 + X 0
  have key : C t * ((km₁ + k₂) * (kmi + I t * ki) + S t * k₁ * kmi) = E₀ * S t * k₁ * kmi := by
    linear_combination (kmi + I t * ki) * h1 - (k₁ * S t) * h2 + (k₁ * S t * kmi) * hE
  have hC : C t = E₀ * S t / (Km k₁ km₁ k₂ * (1 + I t / Ki ki kmi) + S t) := by
    rw [eq_div_iff hden]
    have e : Km k₁ km₁ k₂ * (1 + I t / Ki ki kmi) + S t =
        ((km₁ + k₂) * (kmi + I t * ki) + S t * k₁ * kmi) / (k₁ * kmi) := by
      simp only [Km, Ki]; field_simp
    rw [e, mul_div_assoc', div_eq_iff (mul_ne_zero hk₁ hkmi), key]; ring
  rw [(h.dP t).deriv, massActionRate_one, hC, Vmax, mul_div_assoc, mul_div_assoc, mul_assoc]

/-- Competitive inhibition is Michaelis–Menten with an **apparent** Michaelis constant
`K_M^app = K_M (1 + [I]/K_i)` and unchanged `V_max`. -/
theorem competitive_apparent_Km (Vm K Kᵢ i s : ℝ) :
    Vm * s / (K * (1 + i / Kᵢ) + s) = rate Vm (K * (1 + i / Kᵢ)) s := rfl

/-- With no free inhibitor the competitive law is exactly Michaelis–Menten. -/
theorem competitive_no_inhibitor (Vm K Kᵢ s : ℝ) :
    Vm * s / (K * (1 + 0 / Kᵢ) + s) = rate Vm K s := by
  simp [rate]

/-! ## Mixed and non-competitive inhibition -/

/-- **Mixed inhibition** under mass action (Segel 1975, ch. 3): `E + S ⇌ ES → E + P`,
`E + I ⇌ EI` (`kᵢ`, `k₋ᵢ`) and `ES + I ⇌ ESI` (`kⱼ`, `k₋ⱼ`). `X = [EI]`, `Y = [ESI]`; the
`ESI` complex does not turn over. -/
structure MixedMechanism (k₁ km₁ k₂ ki kmi kj kmj : ℝ) (E S C P X Y I : ℝ → ℝ) : Prop where
  /-- Free enzyme: `d[E]/dt = −k₁[E][S] + k₋₁[ES] + k₂[ES] − kᵢ[E][I] + k₋ᵢ[EI]`. -/
  dE : ∀ t, HasDerivAt E (-(massActionRate k₁ [E t, S t]) + massActionRate km₁ [C t] +
    massActionRate k₂ [C t] - massActionRate ki [E t, I t] + massActionRate kmi [X t]) t
  /-- Substrate: `d[S]/dt = −k₁[E][S] + k₋₁[ES]`. -/
  dS : ∀ t, HasDerivAt S (-(massActionRate k₁ [E t, S t]) + massActionRate km₁ [C t]) t
  /-- Complex: `d[ES]/dt = k₁[E][S] − k₋₁[ES] − k₂[ES] − kⱼ[ES][I] + k₋ⱼ[ESI]`. -/
  dC : ∀ t, HasDerivAt C (massActionRate k₁ [E t, S t] - massActionRate km₁ [C t] -
    massActionRate k₂ [C t] - massActionRate kj [C t, I t] + massActionRate kmj [Y t]) t
  /-- Product: `d[P]/dt = k₂[ES]`. -/
  dP : ∀ t, HasDerivAt P (massActionRate k₂ [C t]) t
  /-- Enzyme–inhibitor complex: `d[EI]/dt = kᵢ[E][I] − k₋ᵢ[EI]`. -/
  dX : ∀ t, HasDerivAt X (massActionRate ki [E t, I t] - massActionRate kmi [X t]) t
  /-- Ternary complex: `d[ESI]/dt = kⱼ[ES][I] − k₋ⱼ[ESI]`. -/
  dY : ∀ t, HasDerivAt Y (massActionRate kj [C t, I t] - massActionRate kmj [Y t]) t
  /-- Free inhibitor: `d[I]/dt = −kᵢ[E][I] + k₋ᵢ[EI] − kⱼ[ES][I] + k₋ⱼ[ESI]`. -/
  dI : ∀ t, HasDerivAt I (-(massActionRate ki [E t, I t]) + massActionRate kmi [X t] -
    massActionRate kj [C t, I t] + massActionRate kmj [Y t]) t

/-- **Enzyme is conserved** under mixed inhibition: `[E] + [ES] + [EI] + [ESI]` is constant. -/
theorem MixedMechanism.enzyme_conserved
    (h : MixedMechanism k₁ km₁ k₂ ki kmi kj kmj E S C P X Y I) (t : ℝ) :
    E t + C t + X t + Y t = E 0 + C 0 + X 0 + Y 0 := by
  have hd : ∀ s, HasDerivAt (fun s => E s + C s + X s + Y s) 0 s := by
    intro s
    convert (((h.dE s).add (h.dC s)).add (h.dX s)).add (h.dY s) using 1
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Mixed inhibition rate law**, derived from mass action. At an instant when `ES`, `EI` and
`ESI` are stationary, with total enzyme `E₀`,
`d[P]/dt = V_max [S] / (K_M (1 + [I]/K_i) + [S] (1 + [I]/K_i'))`. -/
theorem mixed_rate (h : MixedMechanism k₁ km₁ k₂ ki kmi kj kmj E S C P X Y I) (t : ℝ)
    (hk₁ : k₁ ≠ 0) (hkmi : kmi ≠ 0) (hkmj : kmj ≠ 0)
    (hden : Km k₁ km₁ k₂ * (1 + I t / Ki ki kmi) + S t * (1 + I t / Ki kj kmj) ≠ 0)
    (hssC : deriv C t = 0) (hssX : deriv X t = 0) (hssY : deriv Y t = 0) :
    deriv P t = Vmax k₂ (E 0 + C 0 + X 0 + Y 0) * S t /
      (Km k₁ km₁ k₂ * (1 + I t / Ki ki kmi) + S t * (1 + I t / Ki kj kmj)) := by
  have h1 := (h.dC t).deriv
  have h2 := (h.dX t).deriv
  have h3 := (h.dY t).deriv
  rw [hssC] at h1; rw [hssX] at h2; rw [hssY] at h3
  simp only [massActionRate_two, massActionRate_one] at h1 h2 h3
  have hE := h.enzyme_conserved t
  set E₀ := E 0 + C 0 + X 0 + Y 0
  have key : C t * ((km₁ + k₂) * (kmi + I t * ki) * kmj + S t * k₁ * kmi * (kmj + I t * kj)) =
      E₀ * S t * k₁ * kmi * kmj := by
    linear_combination ((kmi + I t * ki) * kmj) * h1 - (k₁ * S t * kmj) * h2 +
      ((kmi + I t * ki) * kmj - k₁ * S t * kmi) * h3 + (k₁ * S t * kmi * kmj) * hE
  have hC : C t = E₀ * S t /
      (Km k₁ km₁ k₂ * (1 + I t / Ki ki kmi) + S t * (1 + I t / Ki kj kmj)) := by
    rw [eq_div_iff hden]
    have e : Km k₁ km₁ k₂ * (1 + I t / Ki ki kmi) + S t * (1 + I t / Ki kj kmj) =
        ((km₁ + k₂) * (kmi + I t * ki) * kmj + S t * k₁ * kmi * (kmj + I t * kj)) /
          (k₁ * kmi * kmj) := by
      simp only [Km, Ki]; field_simp
    rw [e, mul_div_assoc', div_eq_iff (mul_ne_zero (mul_ne_zero hk₁ hkmi) hkmj), key]; ring
  rw [(h.dP t).deriv, massActionRate_one, hC, Vmax, mul_div_assoc, mul_div_assoc, mul_assoc]

/-- **Non-competitive inhibition** (equal dissociation constants for `EI` and `ESI`):
`d[P]/dt = (V_max / (1 + [I]/K_i)) [S] / (K_M + [S])` — Michaelis–Menten with `V_max` scaled
down and `K_M` unchanged. -/
theorem noncompetitive_rate (h : MixedMechanism k₁ km₁ k₂ ki kmi ki kmi E S C P X Y I) (t : ℝ)
    (hk₁ : k₁ ≠ 0) (hkmi : kmi ≠ 0) (hI : 1 + I t / Ki ki kmi ≠ 0)
    (hKS : Km k₁ km₁ k₂ + S t ≠ 0)
    (hssC : deriv C t = 0) (hssX : deriv X t = 0) (hssY : deriv Y t = 0) :
    deriv P t = rate (Vmax k₂ (E 0 + C 0 + X 0 + Y 0) / (1 + I t / Ki ki kmi))
      (Km k₁ km₁ k₂) (S t) := by
  have hden : Km k₁ km₁ k₂ * (1 + I t / Ki ki kmi) + S t * (1 + I t / Ki ki kmi) ≠ 0 := by
    rw [← add_mul]; exact mul_ne_zero hKS hI
  rw [mixed_rate h t hk₁ hkmi hkmi hden hssC hssX hssY, rate]
  field_simp

/-- **Uncompetitive inhibition** (the inhibitor binds only the complex, `kᵢ = 0`):
`d[P]/dt = V_max [S] / (K_M + [S] (1 + [I]/K_i'))`. -/
theorem uncompetitive_rate (h : MixedMechanism k₁ km₁ k₂ 0 kmi kj kmj E S C P X Y I) (t : ℝ)
    (hk₁ : k₁ ≠ 0) (hkmi : kmi ≠ 0) (hkmj : kmj ≠ 0)
    (hden : Km k₁ km₁ k₂ + S t * (1 + I t / Ki kj kmj) ≠ 0)
    (hssC : deriv C t = 0) (hssX : deriv X t = 0) (hssY : deriv Y t = 0) :
    deriv P t = Vmax k₂ (E 0 + C 0 + X 0 + Y 0) * S t /
      (Km k₁ km₁ k₂ + S t * (1 + I t / Ki kj kmj)) := by
  have h0 : I t / Ki 0 kmi = 0 := by simp [Ki]
  have hden' : Km k₁ km₁ k₂ * (1 + I t / Ki 0 kmi) + S t * (1 + I t / Ki kj kmj) ≠ 0 := by
    rwa [h0, add_zero, mul_one]
  rw [mixed_rate h t hk₁ hkmi hkmj hden' hssC hssX hssY, h0, add_zero, mul_one]

/-! ## Lineweaver–Burk (double-reciprocal) form -/

/-- **Lineweaver–Burk identity**: `1/v = (K_M/V_max)(1/[S]) + 1/V_max`. -/
theorem lineweaver_burk (Vm K s : ℝ) (hV : Vm ≠ 0) (hs : s ≠ 0) (hKs : K + s ≠ 0) :
    1 / rate Vm K s = K / Vm * (1 / s) + 1 / Vm := by
  simp only [rate]
  field_simp

/-- **Competitive inhibition in the double-reciprocal plot**: the slope is multiplied by
`1 + [I]/K_i`, the `1/v`-intercept `1/V_max` is unchanged. -/
theorem lb_competitive (Vm K Kᵢ i s : ℝ) (hV : Vm ≠ 0) (hs : s ≠ 0)
    (hKs : K * (1 + i / Kᵢ) + s ≠ 0) :
    1 / (Vm * s / (K * (1 + i / Kᵢ) + s)) = (K / Vm) * (1 + i / Kᵢ) * (1 / s) + 1 / Vm := by
  rw [competitive_apparent_Km, lineweaver_burk Vm _ s hV hs hKs]
  ring

/-- **Non-competitive inhibition in the double-reciprocal plot**: slope and intercept are
both multiplied by `1 + [I]/K_i`. -/
theorem lb_noncompetitive (Vm K Kᵢ i s : ℝ) (hV : Vm ≠ 0) (hs : s ≠ 0) (hKs : K + s ≠ 0)
    (hI : 1 + i / Kᵢ ≠ 0) :
    1 / rate (Vm / (1 + i / Kᵢ)) K s = (1 + i / Kᵢ) * (K / Vm * (1 / s) + 1 / Vm) := by
  rw [lineweaver_burk _ K s (div_ne_zero hV hI) hs hKs]
  field_simp

/-- The double-reciprocal line `1/v = (K/V)(1/s) + 1/V` crosses `1/v = 0` at `1/s = −1/K`
(for any slope factor, so the same point for non-competitive inhibition). -/
theorem lb_x_intercept (Vm K c : ℝ) (hK : K ≠ 0) (hV : Vm ≠ 0) :
    c * (K / Vm * (-1 / K) + 1 / Vm) = 0 := by
  field_simp; ring

/-! ## Units -/

open Dim

/-- `K_i = k₋ᵢ / kᵢ` is a concentration: (1/time) over (1/(concentration · time)). -/
theorem dim_Ki : T⁻¹ / (concentration⁻¹ * T⁻¹) = concentration := by dim_eq

/-- `[I]/K_i` is dimensionless. -/
theorem dim_I_over_Ki : concentration / concentration = 1 := by dim_eq

end Stoodfast.Biochemistry

end

#print axioms Stoodfast.Biochemistry.CompetitiveMechanism.enzyme_conserved
#print axioms Stoodfast.Biochemistry.competitive_rate
#print axioms Stoodfast.Biochemistry.mixed_rate
#print axioms Stoodfast.Biochemistry.noncompetitive_rate
#print axioms Stoodfast.Biochemistry.uncompetitive_rate
#print axioms Stoodfast.Biochemistry.lineweaver_burk
#print axioms Stoodfast.Biochemistry.lb_competitive
#print axioms Stoodfast.Biochemistry.lb_noncompetitive
