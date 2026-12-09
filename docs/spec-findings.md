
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
