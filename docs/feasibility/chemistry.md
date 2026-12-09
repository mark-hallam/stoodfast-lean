# Feasibility: van 't Hoff equation (chemistry)

File: `Stoodfast/Feasibility/Chemistry.lean`. Spec: `chemistry/vant-hoff-equilibrium-constant`.

## Result: worked

| Theorem | Plain-English meaning |
|---|---|
| `gibbs_helmholtz_vant_hoff` | General law: `d ln K/dT = ΔH°(T)/(RT²)` for any enthalpy and entropy obeying the heat-capacity relations. |
| `kirchhoff_H`, `kirchhoff_S` | With constant `ΔCp`, the closed-form enthalpy and entropy obey those relations. |
| `vant_hoff_integrated` | The spec's closed form for `ln K₂ − ln K₁`. |
| `spec_integral_eq` | The integral written in the spec's `exact` field equals that closed form. |
| `vant_hoff_constant_enthalpy` | The everyday form when `ΔCp = 0`. |
| `vant_hoff_differential_constant_Cp` | The general law holds for the constant-`ΔCp` model. |
| `dim_*` | `ΔH/(RT)`, `ΔCp/R`, `ΔS/R` are dimensionless. |

## Effort
About 15 minutes, 3 compile rounds.

## Limits
Constant `ΔCp` is a modelling hypothesis. Activities and the standard-state convention behind
`K` are not formalised (K is defined through `ΔG° = −RT ln K`).

## Sources
P. Atkins, J. de Paula, J. Keeler, *Atkins' Physical Chemistry*, 11th ed. (OUP, 2018):
Topics 2C (Kirchhoff), 3B (entropy and temperature), 3D (Gibbs energy), 6A (ΔG° = −RT ln K).
Equation numbers to check against the printed edition.
