# Feasibility: heat capacity of an Einstein solid

File: `Stoodfast/Feasibility/Materials.lean` (namespace `Stoodfast.Feasibility.Materials`).
Spec: `materials/einstein-solid-heat-capacity`.

## Result: worked

All five requested parts are proved, including the optional Dulong–Petit limit. No
`sorry`, no `admit`, no new axioms; `#print axioms` on every main theorem shows only
`propext`, `Classical.choice`, `Quot.sound`. The final `lake env lean` run gives no errors
and no warnings.

## Theorems proved

| Theorem | Plain-English meaning |
|---|---|
| `hasSum_partitionFunction`, `partitionFunction_eq` | Summing `exp(−βEₙ)` over all oscillator levels `Eₙ = (n+½)ħω` is a geometric series equal to `e^{−βħω/2}/(1 − e^{−βħω})`. |
| `meanEnergy_eq` | The mean energy, defined as `−∂ ln Z/∂β`, is `ħω(½ + 1/(e^{βħω} − 1))`. This uses the derivative of ln Z, not the weighted average. |
| `hasDerivAt_molarEnergy`, `heatCapacity_eq` | Differentiating the energy of `3N_A` oscillators with respect to T gives exactly `3R x² eˣ/(eˣ−1)²`, with `R = N_A k` and `x = Θ_E/T = ħω/(kT)`. |
| `heatCapacity_eq_SI` | The same result with the exact SI values of `N_A` and `k`, and with `R` the exact SI gas constant. |
| `dulong_petit`, `heatCapacity_tendsto` | As T → ∞ the heat capacity tends to 3R (the Dulong–Petit law). |
| `dim_x`, `dim_hbarω_over_kT`, `dim_cv`, `cvQ_val` | `Θ_E/T` and `ħω/(kT)` have no units. The formula has units of J K⁻¹ mol⁻¹. A version written with unit-carrying quantities type-checks and has the same value. |

The chain of definitions follows the textbook: energy levels, then partition function,
then `U = −∂ ln Z/∂β`, then `3N_A` oscillators at `β = 1/(kT)`, then `C_V = ∂U/∂T`. The
closed form is a theorem at the end of that chain. It is not assumed.

## Effort

About 15 minutes wall-clock and 4 compile iterations, each about 30–40 s. The first
iteration had 2 errors: a `rw` hit the wrong `neg_mul`, and a `norm_num` rewrite in the
limit was wrong. The second had 1 error: `Pi.div_apply` needed unfolding. The fourth
iteration was a cosmetic change (the factor 3 moved into the quantity form).

## Limits found

- Positivity hypotheses (`ħω > 0`, `k > 0`, `T > 0`) are needed and carried explicitly.
- `C_V = ∂U/∂T` is taken as the definition at fixed ω (constant volume). The model does
  not derive any link to thermodynamic `C_V` beyond that definition.
- Not proved: the low-temperature asymptotic form `3R x² e^{−x}`, the numerical table
  value at `x = 1`, and the Boltzmann-average form of the mean energy. The last is easy
  but was not needed.
- Sources are cited in the module docstring. The exact Kittel and Reif section numbers
  are marked "to check".

## Mathlib gaps

None blocking. Everything used is standard: `hasSum_geometric_of_lt_one`,
`HasDerivAt.log/exp/div`, `Filter.EventuallyEq.deriv_eq`,
`HasDerivAt.tendsto_slope_zero`, `Tendsto.div_atTop`. It would help to have a
ready-made lemma that `(eˣ − 1)/x → 1`; here it was derived from the derivative of exp
at 0.
