
## Kinetics and electrochemistry (fragment `docs/links/kinetics-electrochem.json`)

* **shoup-szabo-microdisk-current, short-time limit.** The ratio of the Shoup–Szabo current to
  the Cottrell current tends to `2 · 0.8862/√π = 0.99997…`, not to 1
  (`Stoodfast.Chemistry.ShoupSzabo.spec_shoup_szabo_short_time`). This agrees with the spec's
  own note (0.8862 rounds √π/2) and is within its tolerance; the stated limit form is exact
  only to about 3e-5.
* **debye-length-electrolyte, both "limits".** Both stated limits are the Bjerrum-length form,
  which is an exact identity for all inputs (`Stoodfast.Chemistry.Electrolyte.spec_debye_bjerrum_form`),
  not a limit; the "very dilute" entry tests the same identity at another point.
* **levich-rotating-disk-current, first "limit".** Newman's finite-Schmidt-number formula is an
  independent correlation, not a limit of the spec's exact expression, so it cannot be proved
  as one; the second limit (the Gamma-function closed form) is an exact identity
  (`Stoodfast.Chemistry.Levich.spec_levich_closed_form`).
* **second-order-unequal-concentrations, pseudo-first-order limit.** Proved as `A0 → 0⁺` with
  `B0` fixed (`Stoodfast.Chemistry.SecondOrderKinetics.spec_second_order_pseudo_first_order`).
  Read literally as "B0 → ∞ with A0 fixed" the ratio `(1 − X)/exp(−k B0 t)` tends to
  `exp(k A0 t)`, not 1 (algebra, not formalised); the limit is about `A0/B0 → 0` at fixed `k B0 t`.
* **butler-volmer-overpotential.** The spec's starting guess `2 asinh(j/(2 j0))/(α_a + α_c)` is
  the exact root when `α_a = α_c` (`Stoodfast.Chemistry.ButlerVolmer.bv_symmetric_root`), and
  the root is unique for any `α_a, α_c > 0` (`spec_bv_unique_root`), so the `root(...)` form is
  well defined.

## Thermodynamics and chemistry through it (fragment `docs/links/thermo-chem.json`)

* **nernst-electrode-potential, "high temperature slope" limit.** The stated form
  `E_standard - R*T*log(Q)/(n*F)` is the exact expression rearranged, an identity for all
  inputs (`Stoodfast.Chemistry.nernst_slope_form`), not a limit.
* **vant-hoff-equilibrium-constant, clausius-clapeyron-vapour-pressure.** The `dCp -> 0`
  entries are exact identities at `dCp = 0` and limits by continuity; both are proved
  (`Stoodfast.Chemistry.vantHoffK_const_enthalpy`, `tendsto_vantHoffK_dCp`;
  `Stoodfast.Physics.Thermo.vapourPressureCC_const_latent`, `tendsto_vapourPressureCC_dCp`).
  The Clausius–Clapeyron "temperature very close to the reference" entry is proved as
  `p − p0(1 + L0(T − T0)/(R T0²)) = o(T − T0)` (`vapourPressureCC_near_ref`).
* **adiabatic-flame-temperature, "small heat release" limit.** Proved as the ratio of the
  temperature rises, `(T_ad − T0)/(q/(a + b T0)) → 1` as `q → 0⁺`
  (`Stoodfast.Chemistry.tendsto_flame_small_q`); the residual's root is unique for
  `a > 0`, `b ≥ 0`, so the `root(...)` form is well defined.
* **van-der-waals-compressibility.** The cubic has exactly one real root when
  `T > 8a/(27Rb)` (`Stoodfast.Physics.Thermo.vdwRoot_existsUnique`); below the critical
  temperature it can have three, and then `root(..., 1 + b*p/(R*T))` depends on the solver.
  The spec's input note ("temperature kept above the largest critical temperature") is the
  needed hypothesis.
* **freezing-point-depression vs boiling-point-elevation.** The two dilute-limit forms are
  written differently: freezing uses `(1 - x)`, boiling uses `log(x)`. Both are proved as
  ratio limits (`freezing_dilute`, `boiling_dilute`); they agree to first order.

## Superconductivity, condensed matter, optics and nuclear (fragments `docs/links/bcs-condensed.json`, `docs/links/optics-nuclear.json`)

* **bcs-gap, bcs-critical-field.** No error found. The cancellation-free summand is exactly
  `1/m − 1/√(m²+y)` (`Stoodfast.Physics.BCS.gapTerm_eq_sub`), so the first-review objection
  recorded in the spec is unfounded. Both stated limits hold as genuine limits (ratios → 1):
  `gap_ginzburgLandau`, `gap_zeroTemperature`, `criticalField_nearTc`,
  `criticalField_zeroTemperature`. The `at` points (`y = 4000`, `y = 1e6`, `y = 1e-8`) are
  numerical stand-ins for `y → ∞` and `y → 0⁺`.
* **fabry-perot-airy-transmission, "antiresonance at high reflectance".** The form
  `(1−R)²/(1+R)²` is the exact value at `δ = π` for every `R` (`airy_antiresonance`), not a
  high-reflectance limit.
* **strehl-ratio-defocus, "large defocus envelope".** `16 sin²(u/4)/u²` equals the exact
  expression identically (`strehl_envelope`); it is an identity, not a limit.
* **thin-film-reflectance, thick-lens-focal-length (ball lens), prism-minimum-deviation
  (symmetric passage).** Exact identities at the stated points (`filmReflectance_zero_thickness`,
  `filmReflectance_quarter_wave`, `focal_ball`, `deviation_symmetric`), not limits.
* **directional-coupler-power-transfer, "strong mismatch".** As a plain ratio `P / ((2κ/Δβ)² sin²(Δβ z/2))`
  the limit `Δβ → ∞` does not exist at fixed `z` (the denominator has zeros arbitrarily far out
  where the numerator does not vanish). What holds is that the error divided by the amplitude
  `(2κ/Δβ)²` tends to 0 (`coupler_mismatch`).
* **gaussian-fiber-coupling-efficiency, "small misalignment".** Proved for each term separately
  (`coupling_offset_small` with `θ = 0`, `coupling_tilt_small` with `d = 0`); the joint
  two-variable statement is not formalised. The spec's form uses `θ` where the exact expression
  has `sin θ` (equal to leading order).
* **alpha-decay-half-life-gamow.** The ratio of the exact half-life to either stated form tends
  to 1 trivially (both exponents agree at the end point); the substantive content is the bracket
  asymptotics `bracket_thin` and `bracket_top`, which are proved.
* **stoner-wohlfarth-switching-field.** Proved that the astroid conditions `E' = E'' = 0` hold
  at the spec's field (`astroid`), not that it is the smallest such field.
* **kronig-penney-band-edges, "strong barriers".** The stated value `3π²ħ²/(2 m_e a²)` is the
  limit as `x → 2π⁻`, equivalently `P → ∞` (`bandGap_strong`, `barrierStrength_tendsto`); the
  `at` point `x = 6.27` is a numerical stand-in.

## Fluids, electromagnetism, geophysics (continuum and electromagnetism roots)

No spec in this area was found wrong. Notes on how stated limits were formalised:

* **isentropic-stagnation-pressure.** "Zero Mach" is an exact identity at `M = 0`
  (`Stoodfast.Fields.Fluids.Compressible.stagnationPressure_zero`), not a limit. For "low Mach
  pressure increment" the plain ratio `p₀ / (p (1 + γM²/2)) → 1` is trivially true; the
  substantive statement proved is the increment, `(p₀ − p)/(p γ M²/2) → 1`
  (`stagnationPressure_lowMach`).
* **schottky-thermionic-emission, "weak barrier lowering".** Likewise proved as the first-order
  increment `(J − J_RD)/(J_RD Δ/(kT)) → 1` (`Stoodfast.Fields.EM.Emission.schottky_firstOrder`).
* **washburn-capillary-rise-gravity, "late time".** Proved as: the difference between the exact
  time and the logarithmic form tends to 0 as `x → 1⁻` (`Stoodfast.Fields.Fluids.Viscous.washburn_late`);
  the difference is exactly `16 μ γ cos θ/(ρ² g² r³) (1 − x)`.
* **colebrook-friction-factor, area-mach-relation.** The specs use `root(..., guess)`; Lean shows
  the root is unique on the relevant range (`Correlations.colebrook_existsUnique` for
  `0 < r < 3.7`, `AreaMach.areaMach_existsUnique` for `AR > 1`, `x > 0`), so the initial guess
  does not affect the value there.
* **paschen-breakdown-voltage.** The spec's expression depends on `p` and `d` only through
  `p d`; the limits were proved in `d` at fixed `p` (`paschen_left`, `paschen_large`).
* **fresnel-absorbing-reflectance, degenerate point.** At `n = k = 0`, `θ = 0` the spec's
  expression evaluates to `1/2` (a `0/0` factor in the `R_p/R_s` ratio), not the normal-incidence
  value `1`; the normal-incidence identity is proved for `n > 0`
  (`Stoodfast.Fields.Optics.Fresnel.reflectance_normal`), which covers the spec's range.
* **sellmeier-refractive-index, second entry.** The "transparency window" Cauchy form is a
  first-order approximation in `λᵢ/λ` and `λ/λ₃` jointly, not a limit of one variable; only
  the static limit is proved.
