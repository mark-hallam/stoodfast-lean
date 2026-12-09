# Feasibility: force to extend a freely jointed chain

File: `Stoodfast/Feasibility/Biology.lean` (namespace `Stoodfast.Feasibility.Biology`).
Spec: `biophysics/freely-jointed-chain-extension`.

## Result: worked

Parts (a), (b), (c) and (e) are fully proved, including the full strict monotonicity and
bijectivity of the Langevin function. Part (d), which was optional, is partly proved: the
upper bound `L(y) < y/3` is proved, but not the asymptotic equivalence. No `sorry`, no
`admit`, no new axioms; `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound`. The final `lake env lean` run gives no errors and no warnings.

## Theorems proved

| Theorem | Plain-English meaning |
|---|---|
| `integral_exp_mul` | `∫_{-1}^{1} e^{yt} dt = 2 sinh(y)/y` for y ≠ 0. Proved with the fundamental theorem of calculus. |
| `segmentZ_eq` | One segment's orientation partition function is `4π sinh(y)/y` with `y = βfb`. |
| `meanExtension_eq` | The mean extension, defined as `(1/β) ∂ ln Z_N/∂f` with `Z_N = z^N`, equals `N b L(βfb)`. |
| `langevin_pos`, `langevin_lt_one` | `0 < L(y) < 1` for every y > 0. |
| `langevin_strictMonoOn` | L is strictly increasing on (0, ∞). Its derivative `1/y² − 1/sinh² y` is positive. |
| `langevin_surjOn`, `langevin_bijOn` | L maps (0, ∞) one-to-one onto (0, 1). So the inverse Langevin function in the spec is well defined. This is the key well-posedness fact. |
| `invLangevin_spec`, `invLangevin_unique` | The inverse exists, is positive, and is the only solution. |
| `meanExtension_fjcForce` | The spec's force `f = (kT/b) L⁻¹(u)` gives a mean extension of exactly `N b u`. |
| `force_unique` | It is the only positive force that does so (for N ≥ 1). |
| `langevin_lt_third`, `langevin_le_self` | `L(y) < y/3` (and `≤ y`) for y > 0. So L(y) → 0 as y → 0, and the exact force is never below the Gaussian-spring force `3kTu/b`. |
| `dim_fb_over_kT`, `dim_kT_over_b` | `fb/(kT)` has no units, and `kT/b` is a force. |

## Effort

About 20 minutes wall-clock and 5 compile iterations, each about 30–40 s. Errors were
routine: a lemma-name guess (`left_mem_Ici`), a `set` variable hiding `exp y` from a
hypothesis, `convert` producing an extra function-equality goal, and `positivity`
swallowed by a nested `by`.

## Limits found

- The sphere integral `∫ … dΩ` is not formalised as a surface integral. The definition
  writes `dΩ = dφ d(cos θ)` and does the φ integral (2π) by hand. Formalising the
  change of variables on the sphere would be a separate and larger job.
- The fixed-force ensemble is assumed. Equivalence with the fixed-extension ensemble
  (true for long chains) is not proved.
- `meanExtension_eq` needs f ≠ 0. At f = 0 the closed form has a removable singularity;
  the mean extension is 0 there, but this is not proved.
- Not proved: the sharp small-extension law `L(y) ~ y/3`, which needs a matching lower
  bound such as `L(y) ≥ y/3 − y³/45`; the near-full-extension law `f ≈ kT/(b(1−u))`; and
  the numerical value at u = 0.5.
- Source citations (Langevin 1905; Kuhn & Grün 1942; Rubinstein & Colby 2003; Treloar
  1975) are in the docstring. Section and page details are marked "to check".

## Mathlib gaps

- Mathlib has no `Real.coth` or Langevin function, so `cosh y / sinh y − 1/y` is written
  out by hand.
- Mathlib has no inequality lemmas `tanh y < y` or `cosh y − 1 < y sinh y`. Each was
  proved with a short "zero at 0, positive derivative" argument
  (`strictMonoOn_of_deriv_pos`). A general helper for that pattern (`pos_of_deriv_pos`
  in the file) would be useful upstream.
- `self_lt_sinh_iff`, `add_one_lt_exp`, `intermediate_value_Icc` and
  `Function.invFunOn_pos` were all available.
