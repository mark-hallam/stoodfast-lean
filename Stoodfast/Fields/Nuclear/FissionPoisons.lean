/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.ODE.FirstOrderLinear
import Stoodfast.Physics.ODE.Conservation

/-!
# Fields · nuclear · fission-product poisons: xenon-135 and samarium-149

The two strong neutron absorbers that build up in a running reactor each sit at the end of a
short decay chain (iodine-135 → xenon-135, promethium-149 → samarium-149). The balance
equations are first-order and linear, so the library's ODE layer gives every result here.

Specs covered: `equilibrium-xenon-concentration`, `equilibrium-samarium-concentration`,
`samarium-buildup-after-shutdown`, `xenon-peak-after-shutdown`.

## Main results

* `xenon_equilibrium`: zero net rates of iodine and xenon force
  `N_Xe = (y_I + y_Xe) Σ_f φ/(λ_Xe + σ_Xe φ)`.
* `xenonEq_high_flux`, `xenonEq_no_burnout`: the burnout-saturation limit `→ (y_I + y_Xe) Σ_f/σ_Xe`
  as `φ → ∞`, and the decay-removal form at `σ_Xe φ = 0`.
* `samarium_equilibrium`: zero net rates of promethium and samarium force
  `N_Sm = γ Σ_f/σ_Sm`, whatever the (non-zero) flux.
* `samarium_shutdown_unique`: after shutdown (`P' = −λ P`, `S' = λ P`) from the operating
  equilibrium, `S(t) = γ Σ_f/σ + γ Σ_f φ/λ (1 − e^{−λ t})`.
* `samariumShutdown_tendsto`, `samariumShutdown_hasDerivAt_zero`: the long-time asymptote and
  the initial linear rise.
* `xenonAfter_hasDerivAt`: the post-shutdown xenon curve solves `X' = λ_I I − λ_X X`.
* `xenon_peak`: at the spec's time the xenon derivative vanishes (`λ_I I = λ_X X`).
* `xenonPeak_spec`: with the equilibrium inventories the peak time is the spec's expression.

## Assumptions

One-group point balance equations with constant yields, cross-sections and flux; flux drops
to zero instantly at shutdown; short-lived precursors lumped into the iodine and promethium
yields (as the specs state).

## Not proved

That the stationary point of the xenon curve is its maximum (it is when the logarithm's
argument exceeds one); spatial effects and xenon oscillations.
-/

noncomputable section

namespace Stoodfast.Fields.Nuclear.FissionPoisons

open Real Filter Topology

/-! ## Equilibrium xenon-135 -/

/-- The spec's equilibrium xenon-135 number density
`(y_I + y_Xe) Σ_f φ/(λ_Xe + σ_Xe φ)`. -/
def xenonEq (yI yXe Sf phi lamXe sigXe : ℝ) : ℝ :=
  (yI + yXe) * Sf * phi / (lamXe + sigXe * phi)

/-- **Derived from the steady balances.** If iodine production balances iodine decay and
xenon production (direct yield plus iodine decay) balances xenon decay plus burnout, the
xenon density is the spec's expression. -/
theorem xenon_equilibrium {yI yXe Sf phi lamI lamXe sigXe NI NXe : ℝ}
    (hI : yI * Sf * phi - lamI * NI = 0)
    (hX : yXe * Sf * phi + lamI * NI - lamXe * NXe - sigXe * phi * NXe = 0)
    (hpos : lamXe + sigXe * phi ≠ 0) : NXe = xenonEq yI yXe Sf phi lamXe sigXe := by
  rw [xenonEq, eq_div_iff hpos]
  linear_combination -hI - hX

/-- **High flux** (spec `limits[1]`): the density saturates at `(y_I + y_Xe) Σ_f/σ_Xe`. -/
theorem xenonEq_high_flux {sigXe : ℝ} (yI yXe Sf lamXe : ℝ) (hs : 0 < sigXe) :
    Tendsto (fun phi => xenonEq yI yXe Sf phi lamXe sigXe) atTop
      (𝓝 ((yI + yXe) * Sf / sigXe)) := by
  have h0 : Tendsto (fun phi : ℝ => lamXe / phi) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (tendsto_const_nhds (x := (yI + yXe) * Sf)).div
    (h0.add (tendsto_const_nhds (x := sigXe))) (by simpa using hs.ne')
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-lamXe / sigXe)]
    with phi hphi hphi2
  have h1 : lamXe + sigXe * phi ≠ 0 := by
    rw [div_lt_iff₀ hs] at hphi2
    linarith
  have h2 : lamXe / phi + sigXe ≠ 0 := by
    have : lamXe / phi + sigXe = (lamXe + sigXe * phi) / phi := by
      field_simp
    rw [this]
    exact div_ne_zero h1 hphi.ne'
  simp only [Pi.div_apply, xenonEq]
  rw [div_eq_div_iff h2 h1]
  field_simp

/-- **Low flux** (spec `limits[0]`): with no burnout term (`σ_Xe φ = 0`) the expression is
exactly the decay-removal form `(y_I + y_Xe) Σ_f φ/λ_Xe`. -/
theorem xenonEq_no_burnout (yI yXe Sf phi lamXe : ℝ) :
    xenonEq yI yXe Sf phi lamXe 0 = (yI + yXe) * Sf * phi / lamXe := by
  simp [xenonEq]

/-! ## Samarium-149: equilibrium and build-up after shutdown -/

/-- **Derived from the steady balances.** If promethium production balances its decay and
promethium decay balances samarium burnout, then `N_Sm = γ Σ_f/σ_Sm`, independent of the
flux (spec `equilibrium-samarium-concentration`). -/
theorem samarium_equilibrium {gam Sf phi lam sig NPm NSm : ℝ}
    (hP : gam * Sf * phi - lam * NPm = 0) (hS : lam * NPm - sig * phi * NSm = 0)
    (hphi : phi ≠ 0) (hsig : sig ≠ 0) : NSm = gam * Sf / sig := by
  rw [eq_div_iff hsig]
  have : phi * (NSm * sig - gam * Sf) = 0 := by linear_combination -hP - hS
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hphi
  · linarith

/-- The spec's samarium-149 density a time `t` after shutdown,
`γ Σ_f/σ_S + γ Σ_f φ/λ (1 − e^{−λ t})`. -/
def samariumShutdown (t phi Sf gam sigS lam : ℝ) : ℝ :=
  gam * Sf / sigS + gam * Sf * phi / lam * (1 - exp (-lam * t))

/-- **Derived, with uniqueness.** After shutdown promethium only decays (`P' = −λ P`) and
samarium only grows (`S' = λ P`). Starting from the operating equilibrium
`P(0) = γ Σ_f φ/λ`, `S(0) = γ Σ_f/σ_S`, the samarium density is the spec's expression. The
proof is the first-order uniqueness theorem for `P` and conservation of `P + S`. -/
theorem samarium_shutdown_unique {phi Sf gam sigS lam : ℝ} {P S : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (-lam * P t) t) (hS : ∀ t, HasDerivAt S (lam * P t) t)
    (hP0 : P 0 = gam * Sf * phi / lam) (hS0 : S 0 = gam * Sf / sigS) (t : ℝ) :
    S t = samariumShutdown t phi Sf gam sigS lam := by
  have h1 := Physics.ODE.const_coeff_unique hP 0 t
  have h2 := Physics.ODE.add_const_of_hasDerivAt hS hP (fun s => by ring) 0 t
  rw [sub_zero] at h1
  rw [samariumShutdown, ← hP0, ← hS0]
  linear_combination h2 - h1

/-- **Long after shutdown** (spec `limits[0]`): all promethium has become samarium. -/
theorem samariumShutdown_tendsto {lam : ℝ} (phi Sf gam sigS : ℝ) (hl : 0 < lam) :
    Tendsto (fun t => samariumShutdown t phi Sf gam sigS lam) atTop
      (𝓝 (gam * Sf / sigS + gam * Sf * phi / lam)) := by
  have e : Tendsto (fun t : ℝ => exp (-lam * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have := (((tendsto_const_nhds (x := (1 : ℝ))).sub e).const_mul
    (gam * Sf * phi / lam)).const_add (gam * Sf / sigS)
  rw [sub_zero, mul_one] at this
  exact this

/-- **Just after shutdown** (spec `limits[1]`): the density starts at the operating
equilibrium `γ Σ_f/σ_S` and rises with slope `γ Σ_f φ`. -/
theorem samariumShutdown_hasDerivAt_zero {lam : ℝ} (phi Sf gam sigS : ℝ) (hl : lam ≠ 0) :
    samariumShutdown 0 phi Sf gam sigS lam = gam * Sf / sigS ∧
      HasDerivAt (fun t => samariumShutdown t phi Sf gam sigS lam) (gam * Sf * phi) 0 := by
  refine ⟨by simp [samariumShutdown], ?_⟩
  have e := ((((hasDerivAt_id' (0 : ℝ)).const_mul (-lam)).exp.const_sub 1).const_mul
    (gam * Sf * phi / lam)).const_add (gam * Sf / sigS)
  refine e.congr_deriv ?_
  simp only [mul_zero, exp_zero]
  field_simp

/-! ## Xenon-135 peak after shutdown -/

/-- Xenon-135 after shutdown from inventories `I₀`, `X₀`:
`X(t) = X₀ e^{−λ_X t} + λ_I I₀/(λ_I − λ_X) (e^{−λ_X t} − e^{−λ_I t})`. -/
def xenonAfter (I0 X0 lamI lamX t : ℝ) : ℝ :=
  X0 * exp (-lamX * t) + lamI * I0 / (lamI - lamX) * (exp (-lamX * t) - exp (-lamI * t))

/-- The post-shutdown xenon curve solves `X' = λ_I I − λ_X X` with `I = I₀ e^{−λ_I t}`. -/
theorem xenonAfter_hasDerivAt {lamI lamX : ℝ} (I0 X0 t : ℝ) (h : lamI ≠ lamX) :
    HasDerivAt (xenonAfter I0 X0 lamI lamX)
      (lamI * (I0 * exp (-lamI * t)) - lamX * xenonAfter I0 X0 lamI lamX t) t := by
  have a1 : lamI - lamX ≠ 0 := sub_ne_zero.mpr h
  have e1 := ((hasDerivAt_id' t).const_mul (-lamX)).exp
  have e2 := ((hasDerivAt_id' t).const_mul (-lamI)).exp
  refine ((e1.const_mul X0).add ((e1.sub e2).const_mul (lamI * I0 / (lamI - lamX)))).congr_deriv ?_
  simp only [xenonAfter]
  have key : lamI * (I0 * exp (-lamI * t)) =
      lamI * I0 / (lamI - lamX) * ((lamI - lamX) * exp (-lamI * t)) := by
    rw [div_mul_eq_mul_div, eq_div_iff a1]
    ring
  rw [key]
  ring

/-- The peak time in terms of the shutdown inventories,
`ln((λ_I/λ_X)/(1 + X₀(λ_I − λ_X)/(λ_I I₀)))/(λ_I − λ_X)`. -/
def xenonPeakTime (I0 X0 lamI lamX : ℝ) : ℝ :=
  log ((lamI / lamX) / (1 + X0 * (lamI - lamX) / (lamI * I0))) / (lamI - lamX)

/-- **Stationary point.** At the peak time the xenon production by iodine decay equals the
xenon decay, `λ_I I(t) = λ_X X(t)`, so by `xenonAfter_hasDerivAt` the derivative of the xenon
curve is zero there. Needs the logarithm's argument to be positive. -/
theorem xenon_peak {I0 X0 lamI lamX : ℝ} (hI : lamI ≠ 0) (hX : lamX ≠ 0) (h : lamI ≠ lamX)
    (hI0 : I0 ≠ 0)
    (harg : 0 < (lamI / lamX) / (1 + X0 * (lamI - lamX) / (lamI * I0))) :
    lamI * (I0 * exp (-lamI * xenonPeakTime I0 X0 lamI lamX)) =
      lamX * xenonAfter I0 X0 lamI lamX (xenonPeakTime I0 X0 lamI lamX) := by
  have a1 : lamI - lamX ≠ 0 := sub_ne_zero.mpr h
  set D : ℝ := 1 + X0 * (lamI - lamX) / (lamI * I0) with hD
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, div_zero] at harg
    exact lt_irrefl _ harg
  set tp : ℝ := xenonPeakTime I0 X0 lamI lamX with htp
  have hE : exp ((lamI - lamX) * tp) = (lamI / lamX) / D := by
    rw [htp, xenonPeakTime, mul_div_cancel₀ _ a1, exp_log harg]
  have hx : exp (-lamX * tp) = exp (-lamI * tp) * ((lamI / lamX) / D) := by
    rw [← hE, ← exp_add]
    congr 1
    ring
  have hXD : X0 = (D - 1) * (lamI * I0) / (lamI - lamX) := by
    rw [hD]
    field_simp
    ring
  simp only [xenonAfter]
  rw [hx, hXD]
  field_simp
  ring

/-- With the operating-equilibrium inventories `I₀ = γ_I Σ_f φ/λ_I` and
`X₀ = (γ_I + γ_X) Σ_f φ/(λ_X + σ_X φ)`, the peak time is the spec's expression (in which
`Σ_f` has cancelled). -/
theorem xenonPeak_spec {phi sigX gamI gamX lamI lamX Sf : ℝ} (hI : lamI ≠ 0)
    (hg : gamI ≠ 0) (hS : Sf ≠ 0) (hphi : phi ≠ 0) :
    xenonPeakTime (gamI * Sf * phi / lamI) ((gamI + gamX) * Sf * phi / (lamX + sigX * phi))
        lamI lamX =
      log ((lamI / lamX) / (1 + (gamI + gamX) * (lamI - lamX) / (gamI * (lamX + sigX * phi)))) /
        (lamI - lamX) := by
  have key : (gamI + gamX) * Sf * phi / (lamX + sigX * phi) * (lamI - lamX) /
      (lamI * (gamI * Sf * phi / lamI)) =
      (gamI + gamX) * (lamI - lamX) / (gamI * (lamX + sigX * phi)) := by
    field_simp
  rw [xenonPeakTime, key]

end Stoodfast.Fields.Nuclear.FissionPoisons

end

#print axioms Stoodfast.Fields.Nuclear.FissionPoisons.xenon_equilibrium
#print axioms Stoodfast.Fields.Nuclear.FissionPoisons.xenonEq_high_flux
#print axioms Stoodfast.Fields.Nuclear.FissionPoisons.samarium_equilibrium
#print axioms Stoodfast.Fields.Nuclear.FissionPoisons.samarium_shutdown_unique
#print axioms Stoodfast.Fields.Nuclear.FissionPoisons.samariumShutdown_tendsto
#print axioms Stoodfast.Fields.Nuclear.FissionPoisons.xenonAfter_hasDerivAt
#print axioms Stoodfast.Fields.Nuclear.FissionPoisons.xenon_peak
#print axioms Stoodfast.Fields.Nuclear.FissionPoisons.xenonPeak_spec
