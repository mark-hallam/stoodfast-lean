/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Biology (population genetics) · the Hardy–Weinberg equilibrium

One gene with `n` alleles in a diploid population. Write `G i j` for the frequency of the
*ordered* genotype `(i, j)` (so a heterozygote `{i, j}`, `i ≠ j`, has frequency
`G i j + G j i`, and an unordered table is recovered by symmetry). The frequency of allele `i`
among the gametes is `pᵢ = Σⱼ G i j` (each individual passes on either of its two alleles with
probability ½; for a symmetric table this is `G i i + ½ Σ_{j ≠ i} 2 G i j`).

**Random mating** (random union of gametes, no selection, mutation, migration or drift, an
infinite population, non-overlapping generations): an offspring receives two independent
gametes, so the next generation's ordered genotype frequencies are `G' i j = pᵢ pⱼ`.

**Hardy–Weinberg law.** Allele frequencies do not change (`p' = p`), and after one generation
the genotype frequencies are `pᵢ²` (homozygotes) and `2 pᵢ pⱼ` (heterozygotes) and stay there:
they are a fixed point of random mating. With two alleles: `p²`, `2pq`, `q²`.

## Main definitions

* `alleleFreq`: allele frequency among the gametes, `pᵢ = Σⱼ G i j`.
* `randomMating`: random union of gametes, `G' i j = pᵢ pⱼ`.

## Main results

* `alleleFreq_randomMating`: random mating preserves allele frequencies (when the genotype
  frequencies sum to 1).
* `total_randomMating`: the new frequencies sum to 1.
* `hardy_weinberg_fixed`: one generation of random mating reaches a fixed point:
  `randomMating (randomMating G) = randomMating G`.
* `hardy_weinberg_symm`: the result is symmetric, so heterozygote `{i, j}` has frequency
  `2 pᵢ pⱼ`.
* Two alleles: `hw2_next` (`(p², 2pq, q²)` from any `(x, y, z)`), `hw2_allele`
  (`p` preserved), `hw2_fixed` (fixed point), `hw2_sum`.

## Assumptions

The idealised random-mating model above (as a definition).

## Not proved

That any real population mates at random; finite-population drift,
selection, mutation, migration; sex-linked genes; the approach in overlapping generations.

## References

* G. H. Hardy, *Science* 28, 49 (1908); W. Weinberg, *Jahresh. Ver. vaterl. Naturkd. Württ.*
  64, 368 (1908).
* D. L. Hartl and A. G. Clark, *Principles of Population Genetics*, 4th ed. (Sinauer, 2007),
  ch. 2 (to check).
-/

noncomputable section

namespace Stoodfast.Biochemistry

open Finset

variable {n : ℕ}

/-- Allele frequency among the gametes, `pᵢ = Σⱼ G i j`, from ordered genotype frequencies. -/
def alleleFreq (G : Fin n → Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, G i j

/-- **Random mating** (random union of gametes): `G' i j = pᵢ pⱼ` (Hardy 1908). -/
def randomMating (G : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => alleleFreq G i * alleleFreq G j

/-- The allele frequencies sum to the total genotype frequency, `Σᵢ pᵢ = Σᵢ Σⱼ G i j`. -/
theorem sum_alleleFreq (G : Fin n → Fin n → ℝ) : ∑ i, alleleFreq G i = ∑ i, ∑ j, G i j := rfl

/-- The offspring genotype frequencies sum to 1 when the parents' do. -/
theorem total_randomMating {G : Fin n → Fin n → ℝ} (hG : ∑ i, ∑ j, G i j = 1) :
    ∑ i, ∑ j, randomMating G i j = 1 := by
  simp only [randomMating, ← mul_sum, ← sum_mul]
  rw [sum_alleleFreq, hG, one_mul]

/-- **Allele frequencies are preserved** by random mating. -/
theorem alleleFreq_randomMating {G : Fin n → Fin n → ℝ} (hG : ∑ i, ∑ j, G i j = 1) :
    alleleFreq (randomMating G) = alleleFreq G := by
  funext i
  simp only [alleleFreq, randomMating, ← mul_sum]
  have : ∑ j, ∑ k, G j k = 1 := hG
  rw [this, mul_one]

/-- **Hardy–Weinberg law**: after one generation of random mating the genotype frequencies are
a fixed point of random mating. -/
theorem hardy_weinberg_fixed {G : Fin n → Fin n → ℝ} (hG : ∑ i, ∑ j, G i j = 1) :
    randomMating (randomMating G) = randomMating G := by
  funext i j
  simp only [randomMating]
  rw [alleleFreq_randomMating hG]

/-- The equilibrium table is symmetric, so the heterozygote `{i, j}` (`i ≠ j`) has frequency
`G' i j + G' j i = 2 pᵢ pⱼ` and the homozygote `i` has `pᵢ²`. -/
theorem hardy_weinberg_symm (G : Fin n → Fin n → ℝ) (i j : Fin n) :
    randomMating G i j + randomMating G j i = 2 * alleleFreq G i * alleleFreq G j ∧
      randomMating G i i = alleleFreq G i ^ 2 := by
  simp only [randomMating]; constructor <;> ring

/-! ## Two alleles -/

/-- Two alleles `A`, `a`: genotype frequencies `(x, y, z)` of `AA`, `Aa`, `aa`; the next
generation under random mating is `(p², 2pq, q²)` with `p = x + y/2`, `q = z + y/2`. -/
def hw2 (g : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let p := g.1 + g.2.1 / 2
  let q := g.2.2 + g.2.1 / 2
  (p ^ 2, 2 * p * q, q ^ 2)

/-- The two-allele step agrees with the general one: with the ordered table
`G = [[x, y/2], [y/2, z]]`, `randomMating` gives `p²`, `pq + qp = 2pq`, `q²`. -/
theorem hw2_next (x y z : ℝ) :
    let G : Fin 2 → Fin 2 → ℝ := ![![x, y / 2], ![y / 2, z]]
    hw2 (x, y, z) = (randomMating G 0 0, randomMating G 0 1 + randomMating G 1 0,
      randomMating G 1 1) := by
  intro G
  simp only [hw2, randomMating, alleleFreq, Fin.sum_univ_two, G]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The frequencies stay normalised. -/
theorem hw2_sum {x y z : ℝ} (h : x + y + z = 1) :
    (hw2 (x, y, z)).1 + (hw2 (x, y, z)).2.1 + (hw2 (x, y, z)).2.2 = 1 := by
  simp only [hw2]
  have : x + y / 2 + (z + y / 2) = 1 := by linarith
  nlinarith [this]

/-- The allele frequency `p = x + y/2` is preserved. -/
theorem hw2_allele {x y z : ℝ} (h : x + y + z = 1) :
    (hw2 (x, y, z)).1 + (hw2 (x, y, z)).2.1 / 2 = x + y / 2 := by
  simp only [hw2]
  have hq : z + y / 2 = 1 - (x + y / 2) := by linarith
  rw [hq]; ring

/-- **Hardy–Weinberg (two alleles)**: `(p², 2pq, q²)` is reached in one generation and is a
fixed point. -/
theorem hw2_fixed {x y z : ℝ} (h : x + y + z = 1) : hw2 (hw2 (x, y, z)) = hw2 (x, y, z) := by
  have hq : z + y / 2 = 1 - (x + y / 2) := by linarith
  simp only [hw2, hq, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

end Stoodfast.Biochemistry

end

#print axioms Stoodfast.Biochemistry.alleleFreq_randomMating
#print axioms Stoodfast.Biochemistry.hardy_weinberg_fixed
#print axioms Stoodfast.Biochemistry.hw2_next
#print axioms Stoodfast.Biochemistry.hw2_fixed
