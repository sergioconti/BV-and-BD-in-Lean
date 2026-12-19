/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Upper bound for Hausdorff measure by Haar measure

For a finite-dimensional real normed space `E` of dimension `n` with an additive Haar measure `μ`:
`μH[n] ≤ 2ⁿ / μ(B₁) · μ`. (This is Step 2 of the comparison of Hausdorff and Lebesgue measure; the
covering by disjoint small balls is provided by Vitali's theorem.)

## Main declarations

* `HausdorffUpper.hausdorffMeasure_le_smul`: `μH[n] F ≤ 2ⁿ / μ(B₁) · μ F`.
-/

open MeasureTheory Measure Metric Set Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace BV

namespace HausdorffUpper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem ediam_closedBall_le (x : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Metric.ediam (closedBall x ρ) ≤ ENNReal.ofReal (2 * ρ) := by
  refine Metric.ediam_le fun y hy z hz ↦ ?_
  calc edist y z ≤ edist y x + edist x z := edist_triangle _ _ _
    _ ≤ ENNReal.ofReal ρ + ENNReal.ofReal ρ := by
        gcongr
        · rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (mem_closedBall.1 hy)
        · rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal (mem_closedBall.1 hz)
    _ = ENNReal.ofReal (2 * ρ) := by
        rw [← ENNReal.ofReal_add hρ hρ]; ring_nf

/-- The constant `2ⁿ / μ(B₁)`. -/
def constU : ℝ≥0∞ := (2 : ℝ≥0∞) ^ finrank ℝ E * (μ (ball 0 1))⁻¹

theorem measure_ball_ne : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'

theorem measure_ball_ne_top : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne

/-- A single closed ball contributes `(ediam)^n ≤ constU * μ`. -/
theorem ediam_rpow_le (x : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Metric.ediam (closedBall x ρ) ^ (finrank ℝ E : ℝ) ≤ constU μ * μ (closedBall x ρ) := by
  have h1 : Metric.ediam (closedBall x ρ) ^ (finrank ℝ E : ℝ) ≤
      ENNReal.ofReal (2 * ρ) ^ (finrank ℝ E : ℝ) :=
    ENNReal.rpow_le_rpow (ediam_closedBall_le x hρ) (by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.rpow_natCast, addHaar_closedBall μ x hρ, constU, mul_assoc, ← mul_assoc
    (μ (ball 0 1))⁻¹, mul_comm (μ (ball 0 1))⁻¹, mul_assoc, ENNReal.inv_mul_cancel
    (measure_ball_ne μ) (measure_ball_ne_top μ), mul_one, ← ENNReal.ofReal_pow (by positivity),
    mul_pow, ENNReal.ofReal_mul (by positivity)]
  simp

/-- The `r`-premeasure of the Hausdorff measure of dimension `d`. -/
def preH (d : ℝ) (r : ℝ≥0∞) : OuterMeasure E :=
  OuterMeasure.mkMetric'.pre (fun s : Set E ↦ Metric.ediam s ^ d) r

/-- Fine Vitali cover of an open set by small closed balls, up to a `μ`-null set. -/
theorem exists_disjoint_balls {U : Set E} (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : Set (E × ℝ), u.Countable ∧ (∀ a ∈ u, closedBall a.1 a.2 ⊆ U ∧ 0 < a.2 ∧ a.2 ≤ δ) ∧
      u.PairwiseDisjoint (fun a ↦ closedBall a.1 a.2) ∧
      μ (U \ ⋃ a ∈ u, closedBall a.1 a.2) = 0 := by
  set t : Set (E × ℝ) := {a | closedBall a.1 a.2 ⊆ U ∧ 0 < a.2 ∧ a.2 ≤ δ} with ht
  have hC : ∀ a ∈ t,
      μ (closedBall a.1 (3 * a.2)) ≤ (3 ^ finrank ℝ E : ℝ≥0) * μ (closedBall a.1 a.2) := by
    intro a ha
    have h0 : 0 ≤ a.2 := ha.2.1.le
    rw [addHaar_closedBall μ _ (by positivity), addHaar_closedBall μ _ h0, mul_pow,
      ENNReal.ofReal_mul (by positivity)]
    simp [mul_assoc]
  obtain ⟨u, hut, hu, hdisj, hnull⟩ := Vitali.exists_disjoint_covering_ae μ U t (3 ^ finrank ℝ E)
    (fun a ↦ a.2) (fun a ↦ a.1) (fun a ↦ closedBall a.1 a.2) (fun a _ ↦ subset_rfl) hC
    (fun a ha ↦ by rw [interior_closedBall _ ha.2.1.ne']; exact ⟨a.1, mem_ball_self ha.2.1⟩)
    (fun a _ ↦ isClosed_closedBall) (by
      intro x hx ε hε
      obtain ⟨ε₀, hε₀, hsub⟩ := Metric.isOpen_iff.1 hU x hx
      refine ⟨(x, min (min ε δ) (ε₀ / 2)), ⟨?_, ?_, ?_⟩, ?_, rfl⟩
      · refine (closedBall_subset_ball ?_).trans hsub
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_min (lt_min hε hδ) (by linarith)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_left _ _).trans (min_le_left _ _))
  exact ⟨u, hu, fun a ha ↦ hut ha, hdisj, hnull⟩

theorem preH_open_le {U : Set E} (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ) :
    preH (finrank ℝ E : ℝ) (ENNReal.ofReal δ) U ≤ constU μ * μ U := by
  obtain ⟨u, hu, hu1, hdisj, hnull⟩ := exists_disjoint_balls μ hU (half_pos hδ)
  set N : Set E := U \ ⋃ a ∈ u, closedBall a.1 a.2 with hN
  have hH0 : μH[finrank ℝ E] N = 0 :=
    absolutelyContinuous_isAddHaarMeasure (μH[finrank ℝ E] : Measure E) μ hnull
  have hpreN : preH (finrank ℝ E : ℝ) (ENNReal.ofReal δ) N = 0 := by
    refine le_antisymm ?_ bot_le
    calc preH (finrank ℝ E : ℝ) (ENNReal.ofReal δ) N
        ≤ OuterMeasure.mkMetric (fun r : ℝ≥0∞ ↦ r ^ (finrank ℝ E : ℝ)) N := by
          unfold OuterMeasure.mkMetric OuterMeasure.mkMetric' preH
          simp only [OuterMeasure.iSup_apply]
          exact le_iSup₂_of_le (ENNReal.ofReal δ) (by simpa using hδ) le_rfl
      _ = μH[finrank ℝ E] N := by
          rw [Measure.hausdorffMeasure, ← Measure.coe_toOuterMeasure,
            Measure.mkMetric_toOuterMeasure]
      _ = 0 := hH0
  have hcover : U ⊆ N ∪ ⋃ a ∈ u, closedBall a.1 a.2 := by
    intro y hy
    by_cases h : y ∈ ⋃ a ∈ u, closedBall a.1 a.2
    · exact Or.inr h
    · exact Or.inl ⟨hy, h⟩
  have hball : ∀ a ∈ u, preH (finrank ℝ E : ℝ) (ENNReal.ofReal δ) (closedBall a.1 a.2) ≤
      constU μ * μ (closedBall a.1 a.2) := by
    intro a ha
    obtain ⟨-, h0, h1⟩ := hu1 a ha
    refine (OuterMeasure.mkMetric'.pre_le ?_).trans (ediam_rpow_le μ a.1 h0.le)
    refine (ediam_closedBall_le a.1 h0.le).trans (ENNReal.ofReal_le_ofReal ?_)
    linarith
  calc preH (finrank ℝ E : ℝ) (ENNReal.ofReal δ) U
      ≤ preH (finrank ℝ E : ℝ) (ENNReal.ofReal δ) (N ∪ ⋃ a ∈ u, closedBall a.1 a.2) :=
        measure_mono hcover
    _ ≤ preH (finrank ℝ E : ℝ) (ENNReal.ofReal δ) N +
        preH (finrank ℝ E : ℝ) (ENNReal.ofReal δ) (⋃ a ∈ u, closedBall a.1 a.2) :=
        measure_union_le _ _
    _ ≤ 0 + ∑' a : u, preH (finrank ℝ E : ℝ) (ENNReal.ofReal δ) (closedBall a.1.1 a.1.2) := by
        rw [hpreN]; gcongr; exact measure_biUnion_le _ hu _
    _ ≤ 0 + ∑' a : u, constU μ * μ (closedBall a.1.1 a.1.2) := by
        gcongr with a; exact hball a.1 a.2
    _ = constU μ * μ (⋃ a ∈ u, closedBall a.1 a.2) := by
        rw [zero_add, ENNReal.tsum_mul_left, measure_biUnion hu hdisj
          (fun a _ ↦ isClosed_closedBall.measurableSet)]
    _ ≤ constU μ * μ U := by
        gcongr
        exact iUnion₂_subset fun a ha ↦ (hu1 a ha).1

theorem hausdorffMeasure_open_le {U : Set E} (hU : IsOpen U) :
    μH[finrank ℝ E] U ≤ constU μ * μ U := by
  have h1 : μH[finrank ℝ E] U = OuterMeasure.mkMetric (fun r : ℝ≥0∞ ↦ r ^ (finrank ℝ E : ℝ)) U := by
    rw [Measure.hausdorffMeasure, ← Measure.coe_toOuterMeasure, Measure.mkMetric_toOuterMeasure]
  rw [h1]
  unfold OuterMeasure.mkMetric
  rw [OuterMeasure.mkMetric'.eq_iSup_nat, OuterMeasure.iSup_apply]
  refine iSup_le fun k ↦ ?_
  refine (OuterMeasure.mkMetric'.mono_pre_nat _ (Nat.le_succ k) U).trans ?_
  have : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
    simp
  have h2 := preH_open_le μ hU (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  rw [← this] at h2
  exact h2

/-- **Hausdorff measure is bounded by `2ⁿ/μ(B₁)` times Haar measure.** -/
theorem hausdorffMeasure_le_smul (F : Set E) :
    μH[finrank ℝ E] F ≤ (2 : ℝ≥0∞) ^ finrank ℝ E * (μ (ball 0 1))⁻¹ * μ F := by
  change μH[finrank ℝ E] F ≤ constU μ * μ F
  have hc0 : constU μ ≠ 0 := by
    unfold constU
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (ENNReal.inv_ne_zero.2 (measure_ball_ne_top μ))
  have hct : constU μ ≠ ∞ := by
    unfold constU
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.2 (measure_ball_ne μ))
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have hb' : μ F < b / constU μ := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct), mul_comm]; exact hb
  obtain ⟨U, hFU, hUo, hUb⟩ := Set.exists_isOpen_lt_of_lt F _ hb'
  have hUb' : constU μ * μ U < b := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct), mul_comm] at hUb; exact hUb
  exact ((measure_mono hFU).trans (hausdorffMeasure_open_le μ hUo)).trans hUb'.le

end HausdorffUpper

end BV
