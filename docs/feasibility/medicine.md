# Feasibility: one-compartment pharmacokinetics (medicine)

File: `Stoodfast/Feasibility/Medicine.lean`. No Stoodfast spec exists yet for medicine; the
standard intravenous-bolus model was used.

## Result: worked (as a fitted model: consistency, not truth)

| Theorem | Plain-English meaning |
|---|---|
| `conc_solves` | `C(t) = (D/V) e^{−kt}` solves `V dC/dt = −CL·C`, `C(0) = D/V`. |
| `conc_unique` | It is the only solution. |
| `conc_half_life` | The concentration halves every `ln 2 / k`. |
| `auc_eq` | Area under the curve `∫₀^∞ C dt = D / CL`. |
| `mass_balance` | Total drug eliminated over all time equals the dose. |
| `dim_k`, `dim_kt`, `dim_c0`, `dim_auc` | Units: `k` is 1/time, `kt` is a pure number, AUC is concentration × time. |

## Effort
About 10 minutes, 2 compile rounds.

## Limit
The model is fitted to patients, not derived from physics. Lean proves it is consistent and
that the textbook formulas follow from it; it cannot prove a body behaves like one tank.

## Sources
M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*, 4th ed. (2011),
Ch. 3; M. Gibaldi and D. Perrier, *Pharmacokinetics*, 2nd ed. (1982), Ch. 1.
