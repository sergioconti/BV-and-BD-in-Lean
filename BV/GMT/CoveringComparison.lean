/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Comparison of measures from ball densities

If `ν₁(B̄_r(y)) ≤ c ν₂(B̄_r(y))` for arbitrarily small `r`, for every `y ∈ B`, then `ν₁ B ≤ c ν₂ B`.
No absolute continuity is assumed; the Besicovitch covering is applied to `ν₁ + ν₂`.

## Main declarations

* `measure_le_mul_of_frequently_le`: the statement above.
* `mul_measure_le_of_frequently_le`: the reverse inequality.
* `measure_le_mul_measure_of_frequently_le`: the version `ν₁ B ≤ c ν₂ U` for an open `U ⊇ B`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace BV

theorem measure_le_mul_measure_of_frequently_le (ν₁ ν₂ : Measure E) [IsLocallyFiniteMeasure ν₁]
    [IsLocallyFiniteMeasure ν₂] (B U : Set E) (hU : IsOpen U) (hBU : B ⊆ U) (c : ℝ≥0∞)
    (h : ∀ y ∈ B, ∃ᶠ r in 𝓝[>] (0 : ℝ), ν₁ (closedBall y r) ≤ c * ν₂ (closedBall y r)) :
    ν₁ B ≤ c * ν₂ U := by
  have hR : ∀ y : E, ∃ R : ℝ, 0 < R ∧ (y ∈ U → closedBall y R ⊆ U) := by
    intro y
    by_cases hy : y ∈ U
    · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU y hy
      exact ⟨ε / 2, by positivity, fun _ ↦ (closedBall_subset_ball (by linarith)).trans hεU⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hy⟩
  choose R hRpos hRU using hR
  have hf : ∀ x ∈ B, ∀ δ > 0,
      ({r | ν₁ (closedBall x r) ≤ c * ν₂ (closedBall x r)} ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨r, hr1, hr2⟩ := ((h x hx).and_eventually (Ioo_mem_nhdsGT hδ)).exists
    exact ⟨r, hr1, hr2⟩
  obtain ⟨t, r, ht, htB, hr, hnull, hdisj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae (ν₁ + ν₂)
      (fun x ↦ {r | ν₁ (closedBall x r) ≤ c * ν₂ (closedBall x r)}) B hf R (fun x _ ↦ hRpos x)
  have hmeas : ∀ x ∈ t, MeasurableSet (closedBall x (r x)) := fun x _ ↦ measurableSet_closedBall
  have hsub : (⋃ x ∈ t, closedBall x (r x)) ⊆ U := by
    refine iUnion₂_subset fun x hx ↦ ?_
    exact (closedBall_subset_closedBall (hr x hx).2.2.le).trans (hRU x (hBU (htB hx)))
  have h1 : ν₁ (B \ ⋃ x ∈ t, closedBall x (r x)) = 0 :=
    le_antisymm ((Measure.le_add_right le_rfl) _ |>.trans hnull.le) bot_le
  calc ν₁ B ≤ ν₁ ((B \ ⋃ x ∈ t, closedBall x (r x)) ∪ ⋃ x ∈ t, closedBall x (r x)) :=
        measure_mono (fun y hy ↦ by
          by_cases hy' : y ∈ ⋃ x ∈ t, closedBall x (r x)
          · exact Or.inr hy'
          · exact Or.inl ⟨hy, hy'⟩)
    _ ≤ ν₁ (B \ ⋃ x ∈ t, closedBall x (r x)) + ν₁ (⋃ x ∈ t, closedBall x (r x)) :=
        measure_union_le _ _
    _ = ν₁ (⋃ x ∈ t, closedBall x (r x)) := by rw [h1, zero_add]
    _ ≤ ∑' x : t, ν₁ (closedBall x (r x)) := measure_biUnion_le ν₁ ht _
    _ ≤ ∑' x : t, c * ν₂ (closedBall x (r x)) :=
        tsum_le_tsum fun x ↦ (hr x x.2).1
    _ = c * ∑' x : t, ν₂ (closedBall x (r x)) := ENNReal.tsum_mul_left
    _ = c * ν₂ (⋃ x ∈ t, closedBall x (r x)) := by
        rw [measure_biUnion ht hdisj hmeas]
    _ ≤ c * ν₂ U := by gcongr

theorem measure_le_mul_of_frequently_le (ν₁ ν₂ : Measure E) [IsLocallyFiniteMeasure ν₁]
    [IsLocallyFiniteMeasure ν₂] (B : Set E) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (h : ∀ y ∈ B, ∃ᶠ r in 𝓝[>] (0 : ℝ), ν₁ (closedBall y r) ≤ c * ν₂ (closedBall y r)) :
    ν₁ B ≤ c * ν₂ B := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using measure_le_mul_measure_of_frequently_le ν₁ ν₂ B univ isOpen_univ
      (subset_univ _) 0 h
  · rw [Set.measure_eq_iInf_isOpen B ν₂, ENNReal.mul_iInf_of_ne hc0 hc]
    refine le_iInf fun U ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hc0 hc]
    refine le_iInf fun hBU ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hc0 hc]
    exact le_iInf fun hU ↦ measure_le_mul_measure_of_frequently_le ν₁ ν₂ B U hU hBU c h

/-- The reverse inequality: if `c ν₂(B̄_r(y)) ≤ ν₁(B̄_r(y))` frequently for all `y ∈ B`, then
`c ν₂ B ≤ ν₁ B`. -/
theorem mul_measure_le_of_frequently_le (ν₁ ν₂ : Measure E) [IsLocallyFiniteMeasure ν₁]
    [IsLocallyFiniteMeasure ν₂] (B : Set E) (c : ℝ≥0∞) (hc : c ≠ 0) (hc' : c ≠ ∞)
    (h : ∀ y ∈ B, ∃ᶠ r in 𝓝[>] (0 : ℝ), c * ν₂ (closedBall y r) ≤ ν₁ (closedBall y r)) :
    c * ν₂ B ≤ ν₁ B := by
  have h' : ∀ y ∈ B, ∃ᶠ r in 𝓝[>] (0 : ℝ),
      ν₂ (closedBall y r) ≤ c⁻¹ * ν₁ (closedBall y r) := by
    intro y hy
    refine (h y hy).mono fun r hr ↦ ?_
    calc ν₂ (closedBall y r) = c⁻¹ * (c * ν₂ (closedBall y r)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc hc', one_mul]
      _ ≤ c⁻¹ * ν₁ (closedBall y r) := by gcongr
  have := measure_le_mul_of_frequently_le ν₂ ν₁ B c⁻¹ (ENNReal.inv_ne_top.2 hc) h'
  calc c * ν₂ B ≤ c * (c⁻¹ * ν₁ B) := by gcongr
    _ = ν₁ B := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc hc', one_mul]

end BV
