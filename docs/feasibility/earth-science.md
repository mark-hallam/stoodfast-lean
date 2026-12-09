# Feasibility: barometric formula with a linear lapse rate

File: `Stoodfast/Feasibility/EarthScience.lean` (namespace `Stoodfast.Feasibility.EarthScience`).
Spec: `geophysics/barometric-pressure-lapse-rate`.

## Result: worked

Existence, uniqueness, the optional isothermal limit and the units checks all compile with no
`sorry`, no `admit`, no new axioms. `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound`.

## Theorems proved

| Theorem | Plain-English meaning |
|---|---|
| `pressure_hasDerivAt` | For `h < T0/L`, the formula's slope is `−p M g /(R (T0 − L h))`. |
| `pressure_solves_hydrostatic` (main) | The formula obeys hydrostatic balance `dp/dh = −ρ g` with ideal-gas density `ρ = p M/(R T(h))`, `T(h) = T0 − L h`, below `T0/L`, and `p(0) = p0`. |
| `pressure_unique` (main) | Any pressure profile obeying that balance on `[0, H]` (`H < T0/L`) with `p(0) = p0` equals the formula there. |
| `pressure_tendsto_isothermal` | As the lapse rate `L → 0⁺`, the formula tends to `p0 exp(−g M h /(R T0))`. |
| `standardAtmosphere_solves` | The existence theorem with the exact SI values of standard gravity `g_n` and the gas constant `R`. |
| `exponent_dimensionless` | `g M /(R L)` is a pure number. |
| `lapse_term_dimensionless` | `L h / T0` is a pure number. |
| `dim_density`, `dim_hydrostatic` | Ideal-gas density has dimension kg m⁻³; both sides of `dp/dh = −ρ g` agree in dimension. |

## Modelling assumptions (definitions / hypotheses, never axioms)

- Hydrostatic balance, ideal-gas density and linear temperature are the definitions
  `Hydrostatic`, `idealGasDensity`, `temperature`.
- `T0, L, R > 0` (and `g, M > 0` for the isothermal limit). Constant gravity, geopotential
  height, a single gas of fixed molar mass.
- Uniqueness assumes a two-sided derivative at every point of `[0, H]`, including `h = 0`.
- Existence holds for every `h < T0/L` (this includes the spec's range `0 ≤ h < T0/L`).

## Effort

About 5 minutes wall-clock, 3 compile iterations (each about 20 s). Fixes: a `show` to unfold
the definition before `convert`, and a name clash between the local `pressure` and
`Dim.pressure`.

## Limits found / not proved

- The small-height (linear) limit and the 1976 Standard Atmosphere table values are not checked.
- Layers above 11 km (other lapse rates, the isothermal layer as its own ODE) are not covered.
- Citations give sections; exact equation numbers in the 1976 Standard Atmosphere and in
  Wallace and Hobbs are still to be traced.

## Mathlib gaps

None. Key lemmas: `HasDerivAt.rpow_const`, `Real.rpow_sub_one`, `Real.rpow_neg`,
`constant_of_has_deriv_right_zero`, `Real.tendsto_one_add_div_rpow_exp` (the `(1 + t/x)^x → eᵗ`
limit), `tendsto_inv_nhdsGT_zero`.
