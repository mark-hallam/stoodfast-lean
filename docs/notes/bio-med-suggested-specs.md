# Suggested biochemistry, biology and medicine specs

The ledger (library/specs/) has one biophysics spec (freely-jointed-chain-extension, already
linked) and no medicine, pharmacology, biochemistry or population-biology specs. The Lean
theorems below already state and prove each formula, so a spec written for any of them could
be linked at once. Suggested ids are only proposals.

| Suggested spec id | Formula | Lean theorem (kind it would get) |
|---|---|---|
| michaelis-menten-rate | `v = Vmax S/(Km + S)`, `Km = (k-1 + k2)/k1` | `Stoodfast.Feasibility.Biochemistry.michaelis_menten` (derived) |
| competitive-inhibition-rate | `v = Vmax S/(Km (1 + I/Ki) + S)` | `Stoodfast.Biochemistry.competitive_rate` (derived) |
| mixed-inhibition-rate | `v = Vmax S/(Km (1 + I/Ki) + S (1 + I/Ki'))` | `Stoodfast.Biochemistry.mixed_rate` (derived); `noncompetitive_rate`, `uncompetitive_rate` as special cases |
| lineweaver-burk | `1/v = (Km/Vmax)(1/S) + 1/Vmax` | `Stoodfast.Biochemistry.lineweaver_burk` (identity) |
| single-site-fraction-bound | `theta = L/(Kd + L)` | `Stoodfast.Biochemistry.fraction_bound` (derived) |
| hill-equation | `theta = L^n/(K^n + L^n)` | `Stoodfast.Biochemistry.hill_fraction_K` (derived, all-or-none model); `hill_logit` (Hill plot, identity) |
| henderson-hasselbalch | `pH = pKa + log10(A/HA)` | `Stoodfast.Biochemistry.henderson_hasselbalch` (derived) |
| nernst-membrane-potential | `V = (R T/(z F)) ln(c_out/c_in)` | `Stoodfast.Biochemistry.membrane_nernst` (derived from the Boltzmann distribution) |
| ghk-current-equation | `I = P z^2 (F^2 V/(R T)) (c_in - c_out e^(-u))/(1 - e^(-u))`, `u = z F V/(R T)` | `Stoodfast.Biochemistry.ghk_flux` with `ghk_current_eq` (derived from constant-field Nernst-Planck) |
| ghk-voltage-equation | `V = (R T/F) ln((PK Ko + PNa Nao + PCl Cli)/(PK Ki + PNa Nai + PCl Clo))` | `Stoodfast.Biochemistry.ghk_voltage` (derived from zero GHK current) |
| hardy-weinberg | genotype frequencies `p^2, 2pq, q^2` | `Stoodfast.Biochemistry.hw2_fixed`, `hardy_weinberg_fixed` (n alleles) (derived) |
| one-compartment-iv-bolus | `C = (D/V) exp(-(CL/V) t)`, `AUC = D/CL` | `Stoodfast.Feasibility.Medicine.conc_unique`, `auc_eq` (solves-model) |
| two-compartment-iv-bolus | `C = A e^(-alpha t) + B e^(-beta t)` with the hybrid constants | `Stoodfast.Medicine.twoComp_unique`, `conc_biexp`, `auc_twoComp` (solves-model) |
| oral-absorption-bateman | `C = F D ka/(V (ka - k)) (e^(-k t) - e^(-ka t))`, `t_max = ln(ka/k)/(ka - k)`, `AUC = F D/CL` | `Stoodfast.Medicine.oral_unique`, `oral_tmax`, `oral_cmax`, `oral_auc` (solves-model) |
| accumulation-factor | `R = 1/(1 - e^(-k tau))`; average plateau `D/(CL tau)` | `Stoodfast.Medicine.multiDose_tendsto`, `steady_average` (limits / identity) |
| sir-threshold | `I'(0) > 0` iff `R0 S0/N > 1`, `R0 = beta N/gamma`; invariant `S + I - (gamma/beta) ln S` | `Stoodfast.Medicine.sir_threshold`, `sir_conserved` (derived) |
| logistic-growth | `N = K N0/(N0 + (K - N0) e^(-r t))` | `Stoodfast.Medicine.logistic_unique`, `logistic_tendsto` (solves-model) |

Every model above is an idealised or fitted model; a spec should say so in its notes. Lean
proves the formula follows from (or uniquely solves) the stated model, not that patients,
enzymes or populations obey it.
