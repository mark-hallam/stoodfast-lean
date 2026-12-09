# Layer test: Michaelis–Menten through the chemistry layer

Files: `Stoodfast/Chemistry/Kinetics.lean` (shared layer), `Stoodfast/Feasibility/Biochemistry.lean`.

## Result: worked

| Theorem | Plain-English meaning |
|---|---|
| `Chemistry.firstOrder_solves`, `firstOrder_unique` | A first-order step decays as `A₀ e^{−kt}`, and nothing else solves it. |
| `enzyme_conserved` | Free enzyme plus complex is constant, proved from the mass-action equations. |
| `substrate_conserved` | Substrate plus complex plus product is constant. |
| `complex_steady_state` | When the complex is steady, `[ES] = E₀[S]/(K_M + [S])`. |
| `michaelis_menten` | At such an instant the product forms at `V_max[S]/(K_M + [S])`. |
| `half_max_at_Km`, `rate_lt_Vmax` | Half of `V_max` at `[S] = K_M`; never reaches `V_max`. |
| `dim_Km`, `dim_Vmax` | `K_M` is a concentration; `V_max` is concentration per time. |
| `Medicine.conc_via_chemistry` | The pharmacokinetic curve, reusing `firstOrder_unique`. |

## Effort
About 10 minutes, 1 compile round (biochemistry); about 5 minutes, 2 rounds (medicine reuse).

## Limits
The steady-state (Briggs–Haldane) assumption is an approximation. The law is proved at instants
where `d[ES]/dt = 0`; the error in between is not bounded here. Mass action itself is exact
only for elementary steps in ideal, well-mixed solutions.

## Sources
Michaelis and Menten, *Biochem. Z.* 49, 333 (1913); Briggs and Haldane, *Biochem. J.* 19, 338
(1925); Berg et al., *Biochemistry*, 8th ed. (2015), §8.4; Atkins' *Physical Chemistry*, 11th
ed., Topics 17A and 17E. Section numbers to check against the printed editions.
