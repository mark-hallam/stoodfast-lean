# Feasibility: laminar flow through a concentric annulus

File: `Stoodfast/Feasibility/Fluids.lean` (namespace `Stoodfast.Feasibility.Fluids`).
Spec: `fluids/annular-poiseuille-flow`.

## Result: worked

All required parts and both optional parts (uniqueness, narrow-gap limit) compile with no
`sorry`, no `admit`, no new axioms. `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound`.

## Theorems proved

| Theorem | Plain-English meaning |
|---|---|
| `profile_hasDerivAt` | The textbook velocity profile has the expected slope at every radius `r ≠ 0`. |
| `profile_solves_ode` | The profile satisfies `(1/r) d/dr (r du/dr) = −G/μ` at every `r > 0` (stated with Mathlib's `deriv`). |
| `profile_noSlip` | The profile is zero on the inner wall and the outer wall. |
| `profile_solves_firstOrder` | The same ODE fact in derivative-pair form on `[Ri, Ro]`. |
| `solution_unique` | Any two solutions of the ODE on `[Ri, Ro]` with the same wall values are identical there. |
| `flowRate_profile` | `∫_{Ri}^{Ro} 2π r u(r) dr` for the profile equals `π G/(8μ)(Ro⁴ − Ri⁴ − (Ro² − Ri²)²/ln(Ro/Ri))`. |
| `annulus_flowRate_eq` (main) | Every no-slip solution of the ODE carries exactly that flow rate. |
| `log_remainder_tendsto`, `narrowGap_aux` | Helper limits: third-order Taylor remainder of `−ln(1 − ε)`. |
| `narrowGap_limit` | As `Ri → Ro⁻`, exact flow rate / slot formula `G π (Ro + Ri)(Ro − Ri)³/(12μ)` → 1. |
| `dim_flowRate` | `G/μ · length⁴` has dimension volume / time. |
| `dim_correction`, `radius_ratio_dimensionless` | The log correction term has dimension length⁴; `Ro/Ri` is a pure number. |
| `dim_profile`, `dim_ode` | The profile has dimension of velocity; both sides of the ODE agree in dimension. |

Sign convention checked: `u(r) = G/(4μ)[Ro² − r² + (Ro² − Ri²) ln(r/Ro)/ln(Ro/Ri)]` with
`G = −dp/dz > 0`; it vanishes at `Ri` because `ln(Ri/Ro) = −ln(Ro/Ri)`.

## Modelling assumptions (definitions / hypotheses, never axioms)

- The reduction of Navier–Stokes to the ODE (steady, fully developed, axisymmetric, no swirl,
  Newtonian, constant `G`) is the definition `AxialMomentumAt` / `SolvesAxialMomentum`.
- `0 < Ri < Ro`, `μ ≠ 0`. Uniqueness uses derivative-pair solutions with two-sided derivatives
  on the closed interval `[Ri, Ro]`.

## Effort

About 10 minutes wall-clock (plus reading the specs and the units foundation), 6 compile
iterations (each about 20 s). Fixes were routine: `convert` goal shapes, redundant `ring` calls,
`Pi.div_apply` unfolding.

## Limits found / not proved

- The derivation of the ODE from the full Navier–Stokes equations is not formalised.
- The spec's numerical known value (Shah and London table) is not checked.
- Citations give section numbers; the Lamb article number and Bird, Stewart and Lightfoot
  equation number are still "to trace", as in the spec.

## Mathlib gaps

None blocking. Useful lemmas: `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
`constant_of_has_deriv_right_zero`, `Real.abs_log_sub_add_sum_range_le` (log Taylor bound),
`squeeze_zero_norm'`. There is no ready-made asymptotic-expansion tactic, so the narrow-gap
limit was done by hand with an explicit Taylor remainder bound.
