/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.Basic
import BV.GMT.HausdorffDensityVitali

/-!
# Points of positive `(n-1)`-density of `|Eu|`

`Θ^ε_u = {x ∈ Ω : limsup_{r ↓ 0} |Eu|(B_r(x)) / r^{n-1} > ε}`. On subsets of `Θ^ε_u` the
measure `ℋ^{n-1}` is bounded by `|Eu| / ε` (Federer 2.10.19, with a non-sharp constant).

## Main declarations

* `densitySetEps`, `densitySet_eq_iUnion`.
* `hausdorffMeasure_le_of_subset_densitySetEps`: `ε ℋ^{n-1}(Z) ≤ 8^{n-1} |Eu|(Z)` for
  `Z ⊆ Θ^ε_u`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n}

/-- `Θ^ε_u`: the points of `Ω` where the upper `(n-1)`-density of `|Eu|` exceeds `ε`. -/
def densitySetEps (Ω : Set (E n)) (u : E n → E n) (ε : ℝ≥0∞) : Set (E n) :=
  {x ∈ Ω | ε < limsup (fun r : ℝ => strainMeasure Ω u (ball x r) / ENNReal.ofReal (r ^ (n - 1)))
    (𝓝[>] 0)}

/-- `Θ_u = ⋃_k Θ^{1/(k+1)}_u`. -/
theorem densitySet_eq_iUnion :
    densitySet Ω u = ⋃ k : ℕ, densitySetEps Ω u ((k : ℝ≥0∞) + 1)⁻¹ := by
  ext x
  simp only [densitySet, densitySetEps, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hx, hpos⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    refine ⟨k, hx, lt_of_le_of_lt ?_ hk⟩
    exact ENNReal.inv_le_inv.2 le_self_add
  · rintro ⟨k, hx, hk⟩
    exact ⟨hx, pos_of_gt hk⟩

/-- **`ℋ^{n-1} ≤ |Eu| / ε` on `Θ^ε_u`.** -/
theorem hausdorffMeasure_le_of_subset_densitySetEps (hn : 1 ≤ n) (hu : InBD Ω u) {ε : ℝ≥0∞}
    {Z : Set (E n)} (hZ : Z ⊆ densitySetEps Ω u ε) :
    ε * μH[(n : ℝ) - 1] Z ≤ 8 ^ (n - 1) * strainMeasure Ω u Z := by
  set μ := strainMeasure Ω u
  have : IsFiniteMeasure μ := ⟨hu.2.2⟩
  have hk : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by push_cast [Nat.cast_sub hn]; ring
  have h2 : (2 : ℝ≥0∞) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ (n - 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have key := BV.HausdorffDensity.hausdorffMeasure_mul_le_vitali μ (n - 1) Z (ε / 2 ^ (n - 1))
      fun x hx ↦ by
    have hfr := frequently_lt_of_lt_limsup (by isBoundedDefault) (hZ hx).2
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    refine (hfr.and_eventually hpos).mono fun r ⟨hr, hr0⟩ ↦ ?_
    have hle : ε * ENNReal.ofReal (r ^ (n - 1)) ≤ μ (ball x r) := ENNReal.mul_le_of_le_div hr.le
    calc ε / 2 ^ (n - 1) * ENNReal.ofReal (2 * r) ^ (n - 1)
        = ε * ENNReal.ofReal (r ^ (n - 1)) := by
          rw [ENNReal.ofReal_mul zero_le_two, mul_pow, ENNReal.ofReal_pow hr0.le,
            ENNReal.ofReal_ofNat, ← mul_assoc, ENNReal.div_mul_cancel h2 h2']
      _ ≤ μ (ball x r) := hle
      _ ≤ μ (closedBall x r) := measure_mono ball_subset_closedBall
  rw [← hk]
  calc ε * μH[((n - 1 : ℕ) : ℝ)] Z
      = 2 ^ (n - 1) * (ε / 2 ^ (n - 1) * μH[((n - 1 : ℕ) : ℝ)] Z) := by
        rw [← mul_assoc, ENNReal.mul_div_cancel h2 h2']
    _ ≤ 2 ^ (n - 1) * (4 ^ (n - 1) * μ Z) := by gcongr
    _ = 8 ^ (n - 1) * μ Z := by
        rw [← mul_assoc, ← mul_pow]; norm_num

end BD
