/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.HausdorffUpper
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Hausdorff measure and lower density bounds

If `μ` is a locally finite measure and `μ(B̄_r(x)) ≥ t (2r)^k` for arbitrarily small `r`, at every
point `x ∈ Z`, then `t · μH[k](Z) ≤ μ(Z)` (Mattila, Thm 6.9(2)). The covering is given by
Besicovitch's theorem for the s-finite measure `μ + μH[k]⌞Z`, so that the uncovered set is null for
both measures.

## Main declarations

* `HausdorffDensity.hausdorffMeasure_mul_le_of_density`: `t · μH[k](Z) ≤ μ(Z)`.
-/

open MeasureTheory Measure Metric Set Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace BV

namespace HausdorffDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `δ`-premeasure estimate, for an open set `U ⊇ Z`. -/
theorem pre_mul_le_of_density (μ : Measure E) [IsLocallyFiniteMeasure μ] (k : ℕ) (Z : Set E)
    (hσ : SigmaFinite (μH[k].restrict Z)) (t : ℝ≥0∞)
    (h : ∀ x ∈ Z, ∃ᶠ r in 𝓝[>] (0 : ℝ), t * ENNReal.ofReal (2 * r) ^ k ≤ μ (closedBall x r))
    {U : Set E} (hU : IsOpen U) (hZU : Z ⊆ U) {δ : ℝ} (hδ : 0 < δ) :
    t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) Z ≤ μ U := by
  set ν : Measure E := μ + μH[k].restrict Z with hν
  have : SFinite ν := inferInstance
  have hex : ∀ x ∈ Z, ∃ ε > 0, ball x ε ⊆ U := fun x hx ↦ Metric.isOpen_iff.1 hU x (hZU hx)
  choose! ε hε hεU using hex
  set R : E → ℝ := fun x ↦ min (δ / 2) (ε x / 2) with hR
  have hRpos : ∀ x ∈ Z, 0 < R x := fun x hx ↦ lt_min (by linarith) (by linarith [hε x hx])
  obtain ⟨T, r, hTc, hTZ, hTr, hTnull, hTdisj⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae
    ν (fun x ↦ {r | t * ENNReal.ofReal (2 * r) ^ k ≤ μ (closedBall x r)}) Z
    (fun x hx δ' hδ' ↦ ((h x hx).and_eventually (Ioo_mem_nhdsGT hδ')).exists.imp
      fun r hr ↦ ⟨hr.1, hr.2.1, hr.2.2⟩) R hRpos
  set N : Set E := Z \ ⋃ x ∈ T, closedBall x (r x) with hN
  have hνN : ν N = 0 := hTnull
  have hH0 : μH[k] N = 0 := by
    have h1 : (μH[k].restrict Z) N = 0 :=
      le_antisymm ((Measure.le_add_left le_rfl : μH[k].restrict Z ≤ ν) N |>.trans hνN.le) bot_le
    refine le_antisymm ?_ bot_le
    calc μH[k] N = μH[k] (N ∩ Z) := by rw [inter_eq_left.2 sdiff_subset]
      _ ≤ (μH[k].restrict Z) N := Measure.le_restrict_apply _ _
      _ = 0 := h1
  have hpreN : HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) N = 0 := by
    refine le_antisymm ?_ bot_le
    calc HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) N
        ≤ OuterMeasure.mkMetric (fun r : ℝ≥0∞ ↦ r ^ (k : ℝ)) N := by
          unfold OuterMeasure.mkMetric OuterMeasure.mkMetric' HausdorffUpper.preH
          simp only [OuterMeasure.iSup_apply]
          exact le_iSup₂_of_le (ENNReal.ofReal δ) (by simpa using hδ) le_rfl
      _ = μH[k] N := by
          rw [Measure.hausdorffMeasure, ← Measure.coe_toOuterMeasure,
            Measure.mkMetric_toOuterMeasure]
      _ = 0 := hH0
  have hcover : Z ⊆ N ∪ ⋃ x ∈ T, closedBall x (r x) := by
    intro y hy
    by_cases hy' : y ∈ ⋃ x ∈ T, closedBall x (r x)
    · exact Or.inr hy'
    · exact Or.inl ⟨hy, hy'⟩
  have hball : ∀ x ∈ T, t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) (closedBall x (r x)) ≤
      μ (closedBall x (r x)) := by
    intro x hx
    obtain ⟨hrf, hr0, hrR⟩ := hTr x hx
    have hxZ := hTZ hx
    have hrδ : 2 * r x ≤ δ := by
      have := hrR.le.trans (min_le_left (δ / 2) (ε x / 2)); linarith
    have h1 : HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) (closedBall x (r x)) ≤
        ENNReal.ofReal (2 * r x) ^ k := by
      refine (OuterMeasure.mkMetric'.pre_le ?_).trans ?_
      · exact (HausdorffUpper.ediam_closedBall_le x hr0.le).trans (ENNReal.ofReal_le_ofReal hrδ)
      · rw [← ENNReal.rpow_natCast]
        exact ENNReal.rpow_le_rpow (HausdorffUpper.ediam_closedBall_le x hr0.le) (by positivity)
    exact (by gcongr : t * _ ≤ t * _).trans hrf
  have hsub : (⋃ x ∈ T, closedBall x (r x)) ⊆ U := by
    refine iUnion₂_subset fun x hx ↦ ?_
    obtain ⟨-, hr0, hrR⟩ := hTr x hx
    have hxZ := hTZ hx
    refine (closedBall_subset_ball ?_).trans (hεU x hxZ)
    have := hrR.trans_le (min_le_right (δ / 2) (ε x / 2)); linarith
  calc t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) Z
      ≤ t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) (N ∪ ⋃ x ∈ T, closedBall x (r x)) := by
        gcongr
    _ ≤ t * (HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) N +
        HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) (⋃ x ∈ T, closedBall x (r x))) := by
        gcongr; exact measure_union_le _ _
    _ ≤ t * (0 + ∑' x : T, HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ)
          (closedBall x.1 (r x.1))) := by
        rw [hpreN]; gcongr; exact measure_biUnion_le _ hTc _
    _ = ∑' x : T, t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) (closedBall x.1 (r x.1)) := by
        rw [zero_add, ENNReal.tsum_mul_left]
    _ ≤ ∑' x : T, μ (closedBall x.1 (r x.1)) := by
        gcongr with x; exact hball x.1 x.2
    _ = μ (⋃ x ∈ T, closedBall x (r x)) := by
        rw [measure_biUnion hTc hTdisj (fun x _ ↦ isClosed_closedBall.measurableSet)]
    _ ≤ μ U := measure_mono hsub

/-- **Lower density bound implies a Hausdorff measure bound** (Mattila 6.9(2)). -/
theorem hausdorffMeasure_mul_le_of_density (μ : Measure E) [IsLocallyFiniteMeasure μ] (k : ℕ)
    (Z : Set E) (hσ : SigmaFinite (μH[k].restrict Z)) (t : ℝ≥0∞) (_ht : t ≠ ∞)
    (h : ∀ x ∈ Z, ∃ᶠ r in 𝓝[>] (0 : ℝ), t * ENNReal.ofReal (2 * r) ^ k ≤ μ (closedBall x r)) :
    t * μH[k] Z ≤ μ Z := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have h1 : μH[k] Z = OuterMeasure.mkMetric (fun r : ℝ≥0∞ ↦ r ^ (k : ℝ)) Z := by
    rw [Measure.hausdorffMeasure, ← Measure.coe_toOuterMeasure, Measure.mkMetric_toOuterMeasure]
  have key : ∀ δ : ℝ, 0 < δ → t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) Z ≤ μ Z := by
    intro δ hδ
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨U, hZU, hUo, hUb⟩ := Set.exists_isOpen_lt_of_lt Z _ hb
    exact (pre_mul_le_of_density μ k Z hσ t h hUo hZU hδ).trans hUb.le
  rw [h1]
  unfold OuterMeasure.mkMetric
  rw [OuterMeasure.mkMetric'.eq_iSup_nat, OuterMeasure.iSup_apply, ENNReal.mul_iSup]
  refine iSup_le fun j ↦ ?_
  refine (mul_le_mul' le_rfl (OuterMeasure.mkMetric'.mono_pre_nat _ (Nat.le_succ j) Z)).trans ?_
  have : ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
    simp
  have h2 := key (1 / ((j : ℝ) + 1)) (by positivity)
  rw [← this] at h2
  exact h2

end HausdorffDensity

end BV
