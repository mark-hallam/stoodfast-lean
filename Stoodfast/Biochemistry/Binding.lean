/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction

/-!
# Biochemistry layer · ligand binding at equilibrium: single site and the Hill equation

**Single site.** A protein `P` binds a ligand `L` in one elementary step `P + L ⇌ PL`
(association `k_on`, dissociation `k_off`). By the law of mass action
(`Stoodfast.Physics.Kinetics.massActionRate`) the complex obeys
`d[PL]/dt = k_on [P][L] − k_off [PL]`. When the complex is stationary the fraction of protein
with ligand bound is

  `θ = [PL] / ([P] + [PL]) = [L] / (K_d + [L])`,  `K_d = k_off / k_on`.

**Hill equation (all-or-none model).** If `n` ligands bind in one concerted step
`P + n L ⇌ PLₙ` with no partly liganded intermediates (A. V. Hill's idealisation), mass action
gives `d[PLₙ]/dt = k_on [P][L]ⁿ − k_off [PLₙ]`, and at stationarity

  `θ = [L]ⁿ / (K_d + [L]ⁿ) = [L]ⁿ / (K_{0.5}ⁿ + [L]ⁿ)`,  `K_{0.5} = K_d^{1/n}`,

with the Hill plot `ln(θ/(1 − θ)) = n ln[L] − ln K_d`, a straight line of slope `n` in `ln[L]`.

## Main definitions

* `Kd`: the dissociation constant `K_d = k_off / k_on`.
* `Binding`: single-site binding `P + L ⇌ PL` under mass action.
* `Hill`: all-or-none binding `P + n L ⇌ PLₙ` under mass action.

## Main results

* `Binding.protein_conserved`, `Binding.ligand_conserved`: `[P] + [PL]` and `[L] + [PL]` are
  constant (derived from the rate equations).
* `fraction_bound`: at any instant at which the complex is stationary,
  `θ = [L]/(K_d + [L])`.
* `fraction_bound_half`: `θ = 1/2` at `[L] = K_d`.
* `Hill.protein_conserved`, `Hill.ligand_conserved`: `[P] + [PLₙ]` and `[L] + n[PLₙ]`
  are constant.
* `hill_fraction`, `hill_fraction_K`: the Hill equation in both forms at stationarity.
* `hill_one`: with `n = 1` the Hill equation is the single-site law.
* `hill_half`: `θ = 1/2` at `[L] = K_{0.5}`.
* `hill_logit`, `hill_plot_slope`: the Hill plot is a line of slope `n`.

## Assumptions

Each mechanism is elementary and obeys mass action (ideal, dilute, well
mixed); stationarity of the complex at the instant considered. The Hill mechanism's single
`(n+1)`-molecular step is an idealisation (the all-or-none limit of strong cooperativity).

## Not proved

That a real protein binds all-or-none; sequential or allosteric models
(Adair, Monod–Wyman–Changeux, Koshland–Némethy–Filmer); the approach to equilibrium.

## References

* A. V. Hill, *J. Physiol.* 40 (Proc. Physiol. Soc.), iv–vii (1910) — the Hill equation for
  oxygen binding by haemoglobin.
* J. N. Weiss, *FASEB J.* 11, 835 (1997) — the Hill equation as the all-or-none limit of
  cooperative binding.
* J. M. Berg, J. L. Tymoczko, G. J. Gatto and L. Stryer, *Biochemistry*, 8th ed.
  (W. H. Freeman, 2015), section 7.2 (fraction bound, Hill plot) (section to check).
-/

noncomputable section

namespace Stoodfast.Biochemistry

open Real Stoodfast.Physics.Kinetics

/-- Mass-action rate of a step in which one `P` meets `n` copies of `L`: `k [P][L]ⁿ`. -/
theorem massActionRate_cons_replicate (k a b : ℝ) (n : ℕ) :
    massActionRate k (a :: List.replicate n b) = k * (a * b ^ n) := by
  simp [massActionRate, List.prod_cons, List.prod_replicate]

/-- Dissociation constant `K_d = k_off / k_on`. -/
def Kd (kon koff : ℝ) : ℝ := koff / kon

/-! ## Single binding site -/

/-- **Single-site binding** `P + L ⇌ PL` under mass action. `P L B` are the concentrations of
free protein, free ligand and complex. -/
structure Binding (kon koff : ℝ) (P L B : ℝ → ℝ) : Prop where
  /-- Free protein: `d[P]/dt = −k_on [P][L] + k_off [PL]`. -/
  dP : ∀ t, HasDerivAt P (-(massActionRate kon [P t, L t]) + massActionRate koff [B t]) t
  /-- Free ligand: `d[L]/dt = −k_on [P][L] + k_off [PL]`. -/
  dL : ∀ t, HasDerivAt L (-(massActionRate kon [P t, L t]) + massActionRate koff [B t]) t
  /-- Complex: `d[PL]/dt = k_on [P][L] − k_off [PL]`. -/
  dB : ∀ t, HasDerivAt B (massActionRate kon [P t, L t] - massActionRate koff [B t]) t

variable {kon koff : ℝ} {P L B : ℝ → ℝ}

/-- Total protein `[P] + [PL]` is constant. -/
theorem Binding.protein_conserved (h : Binding kon koff P L B) (t : ℝ) :
    P t + B t = P 0 + B 0 := by
  have hd : ∀ s, HasDerivAt (fun s => P s + B s) 0 s := fun s => by
    convert (h.dP s).add (h.dB s) using 1; ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- Total ligand `[L] + [PL]` is constant. -/
theorem Binding.ligand_conserved (h : Binding kon koff P L B) (t : ℝ) :
    L t + B t = L 0 + B 0 := by
  have hd : ∀ s, HasDerivAt (fun s => L s + B s) 0 s := fun s => by
    convert (h.dL s).add (h.dB s) using 1; ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Fraction bound at equilibrium**, derived from mass action: if `d[PL]/dt = 0` at `t`,
then `[PL]/([P] + [PL]) = [L]/(K_d + [L])`. -/
theorem fraction_bound (h : Binding kon koff P L B) (t : ℝ) (hon : kon ≠ 0)
    (hPB : P t + B t ≠ 0) (hKL : Kd kon koff + L t ≠ 0) (hss : deriv B t = 0) :
    B t / (P t + B t) = L t / (Kd kon koff + L t) := by
  have h1 := (h.dB t).deriv
  rw [hss] at h1
  simp only [massActionRate_two, massActionRate_one] at h1
  rw [div_eq_div_iff hPB hKL]
  simp only [Kd]
  field_simp
  linear_combination h1

/-- Half of the protein is bound when `[L] = K_d`. -/
theorem fraction_bound_half (K : ℝ) (hK : K ≠ 0) : K / (K + K) = 1 / 2 := by
  field_simp; ring

/-! ## The Hill equation (all-or-none binding of `n` ligands) -/

/-- **All-or-none binding** `P + n L ⇌ PLₙ` under mass action (Hill 1910): the forward step's
rate is `k_on [P][L]ⁿ` (`massActionRate` of the list `[P, L, …, L]`). `B = [PLₙ]`. -/
structure Hill (n : ℕ) (kon koff : ℝ) (P L B : ℝ → ℝ) : Prop where
  /-- Free protein: `d[P]/dt = −k_on [P][L]ⁿ + k_off [PLₙ]`. -/
  dP : ∀ t, HasDerivAt P
    (-(massActionRate kon (P t :: List.replicate n (L t))) + massActionRate koff [B t]) t
  /-- Free ligand: `d[L]/dt = n (−k_on [P][L]ⁿ + k_off [PLₙ])`. -/
  dL : ∀ t, HasDerivAt L
    (n * (-(massActionRate kon (P t :: List.replicate n (L t))) + massActionRate koff [B t])) t
  /-- Complex: `d[PLₙ]/dt = k_on [P][L]ⁿ − k_off [PLₙ]`. -/
  dB : ∀ t, HasDerivAt B
    (massActionRate kon (P t :: List.replicate n (L t)) - massActionRate koff [B t]) t

variable {n : ℕ}

/-- Total protein `[P] + [PLₙ]` is constant. -/
theorem Hill.protein_conserved (h : Hill n kon koff P L B) (t : ℝ) :
    P t + B t = P 0 + B 0 := by
  have hd : ∀ s, HasDerivAt (fun s => P s + B s) 0 s := fun s => by
    convert (h.dP s).add (h.dB s) using 1; ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- Total ligand `[L] + n [PLₙ]` is constant. -/
theorem Hill.ligand_conserved (h : Hill n kon koff P L B) (t : ℝ) :
    L t + n * B t = L 0 + n * B 0 := by
  have hd : ∀ s, HasDerivAt (fun s => L s + n * B s) 0 s := fun s => by
    convert (h.dL s).add ((h.dB s).const_mul (n : ℝ)) using 1; ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Hill equation**, derived from mass action for all-or-none binding: if `d[PLₙ]/dt = 0`
at `t`, then `θ = [PLₙ]/([P] + [PLₙ]) = [L]ⁿ/(K_d + [L]ⁿ)`. -/
theorem hill_fraction (h : Hill n kon koff P L B) (t : ℝ) (hon : kon ≠ 0)
    (hPB : P t + B t ≠ 0) (hKL : Kd kon koff + L t ^ n ≠ 0) (hss : deriv B t = 0) :
    B t / (P t + B t) = L t ^ n / (Kd kon koff + L t ^ n) := by
  have h1 := (h.dB t).deriv
  rw [hss] at h1
  simp only [massActionRate_cons_replicate, massActionRate_one] at h1
  rw [div_eq_div_iff hPB hKL]
  simp only [Kd]
  field_simp
  linear_combination h1

/-- The Hill equation with the half-saturation constant `K_{0.5} = K_d^{1/n}`:
`θ = [L]ⁿ/(K_{0.5}ⁿ + [L]ⁿ)` (for `K_d > 0`, `n ≥ 1`). -/
theorem hill_fraction_K (h : Hill n kon koff P L B) (t : ℝ) (hn : n ≠ 0) (hon : kon ≠ 0)
    (hKd : 0 < Kd kon koff) (hPB : P t + B t ≠ 0) (hL : 0 ≤ L t) (hss : deriv B t = 0) :
    B t / (P t + B t) = L t ^ n / ((Kd kon koff ^ (1 / (n : ℝ))) ^ n + L t ^ n) := by
  have hK : (Kd kon koff ^ (1 / (n : ℝ))) ^ n = Kd kon koff := by
    rw [← rpow_natCast, ← rpow_mul hKd.le, one_div, inv_mul_cancel₀ (by exact_mod_cast hn),
      rpow_one]
  rw [hK]
  exact hill_fraction h t hon hPB (by positivity) hss

/-- With one ligand (`n = 1`) the Hill equation is the single-site law. -/
theorem hill_one (K x : ℝ) : x ^ 1 / (K + x ^ 1) = x / (K + x) := by simp

/-- Half saturation at `[L] = K_{0.5}`. -/
theorem hill_half (K : ℝ) (n : ℕ) (hK : 0 < K) : K ^ n / (K ^ n + K ^ n) = 1 / 2 := by
  have : K ^ n ≠ 0 := by positivity
  field_simp; ring

/-- The **Hill plot**: with `θ = xⁿ/(K_d + xⁿ)`, `ln(θ/(1 − θ)) = n ln x − ln K_d`
(for `x > 0`, `K_d > 0`). -/
theorem hill_logit (K x : ℝ) (n : ℕ) (hK : 0 < K) (hx : 0 < x) :
    log ((x ^ n / (K + x ^ n)) / (1 - x ^ n / (K + x ^ n))) = n * log x - log K := by
  have hxn : 0 < x ^ n := pow_pos hx n
  have hden : K + x ^ n ≠ 0 := by positivity
  have : (x ^ n / (K + x ^ n)) / (1 - x ^ n / (K + x ^ n)) = x ^ n / K := by
    have := hK.ne'
    field_simp; ring_nf; field_simp
  rw [this, log_div hxn.ne' hK.ne', log_pow]

/-- The Hill plot has slope `n`: as a function of `u = ln x`, `ln(θ/(1 − θ))` has derivative
`n` everywhere. -/
theorem hill_plot_slope (K : ℝ) (n : ℕ) (hK : 0 < K) (u : ℝ) :
    HasDerivAt (fun u => log ((exp u ^ n / (K + exp u ^ n)) / (1 - exp u ^ n / (K + exp u ^ n))))
      n u := by
  have he : ∀ v, log ((exp v ^ n / (K + exp v ^ n)) / (1 - exp v ^ n / (K + exp v ^ n))) =
      n * v - log K := fun v => by rw [hill_logit K (exp v) n hK (exp_pos v), log_exp]
  simp only [he]
  simpa using ((hasDerivAt_id' u).const_mul (n : ℝ)).sub_const (log K)

/-! ## Units -/

open Dim

/-- `K_d = k_off/k_on` is a concentration. -/
theorem dim_Kd : T⁻¹ / (concentration⁻¹ * T⁻¹) = concentration := by dim_eq

/-- For `n` ligands the all-or-none `K_d` has dimension concentrationⁿ (here `n = 2`). -/
theorem dim_Kd_two : T⁻¹ / (concentration ^ (-2 : ℤ) * T⁻¹) = concentration ^ (2 : ℤ) := by
  dim_eq

end Stoodfast.Biochemistry

end

#print axioms Stoodfast.Biochemistry.fraction_bound
#print axioms Stoodfast.Biochemistry.Hill.ligand_conserved
#print axioms Stoodfast.Biochemistry.hill_fraction
#print axioms Stoodfast.Biochemistry.hill_fraction_K
#print axioms Stoodfast.Biochemistry.hill_logit
#print axioms Stoodfast.Biochemistry.hill_plot_slope
