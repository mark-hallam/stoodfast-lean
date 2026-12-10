# Draft post for the Lean community Zulip (NOT POSTED)

Status: draft for the owner to read, edit and decide on. Nothing has been posted.

**Suggested place:** the `#Physlib` channel (the physics library's home, where units and
statistical mechanics are discussed), new topic "Stoodfast: formulas of science on Mathlib,
asking for review". If the owner prefers a maths audience for the general lemmas only,
post a shorter version in `#mathlib4` pointing at `docs/upstream-candidates.md` instead.

Before posting: check the numbers against the current `docs/links.json`, make sure the
documentation site is live (or drop that link), and confirm the AI-assistance paragraph
matches how the owner wants to describe his own review of the statements.

---

**Stoodfast: formulas of science proved on Mathlib, asking for review**

Hello all. I would be grateful for a review of a Lean 4 library I have been building,
Stoodfast Lean: https://github.com/mark-hallam/stoodfast-lean (Apache 2.0, Lean
v4.36.0 and Mathlib v4.36.0).

It proves formulas from physics, chemistry, materials science, biochemistry and medicine
from cited textbook definitions, in layers: units and SI constants, then physics
(statistical mechanics, thermodynamics, kinetics, mechanics, electromagnetism), then the
fields that build on it. Each formula is linked to its theorems in `docs/links.json`, with a
label saying how strong the link is: derived from a lower layer, proved to solve a stated
model, an identity, its limiting cases only, or a units check only. API documentation:
https://mark-hallam.github.io/stoodfast-lean/ .

Some parts that may be of general interest:

* the complete Fermi–Dirac integrals `F_j(η) = ∫₀^∞ x^j/(1 + e^(x−η)) dx`, with convergence,
  `dF_j/dη = j F_{j−1}`, both limits and a second-order Sommerfeld expansion;
* `∫₀^∞ t^p eᵗ/(eᵗ − 1)² dt = p! ζ(p)` for natural `p ≥ 2`;
* the integrating-factor solution of `y' = g y` on an open connected set, with no Lipschitz
  or non-vanishing hypothesis;
* a linear-algebra form of the Buckingham π theorem over SI dimensions with rational
  exponents.

`docs/upstream-candidates.md` lists the lemmas that might belong in Mathlib or Physlib, with
the nearest existing results I found. I would value advice on whether any are wanted, and in
what form.

How it is built: most of the Lean code was written by AI agents (Claude) working under my
direction, with my review of the statements. Modelling assumptions are definitions and
hypotheses, never axioms; CI builds with no `sorry` and checks that every linked theorem uses
only `propext`, `Classical.choice` and `Quot.sound`. Because a correct proof of a wrong
statement is worthless, the review I would value most is of the **statements**: does a
definition say what the cited source says, and is any theorem weaker or stronger than its
docstring claims? Style comments against Mathlib conventions are very welcome too.

Thank you for any time you can give it.
