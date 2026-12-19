/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Vector.Basic
import BV.GMT.ApproxJump

/-!
# Approximate limits of vector-valued functions

`HasApproxLimitVec u x z` means `⨍_{B_r(x)} ‖u - z‖ → 0`. For locally integrable `u` this holds iff
every component `⟪b_i, u⟫` has the approximate limit `⟪b_i, z⟫` (`hasApproxLimitVec_iff`); hence the
approximate discontinuity set of `u` is the union of those of its components
(`approxDiscSetVec_eq_iUnion`).

## Main declarations

* `HasApproxLimitVec u x z`, `approxDiscSetVec u`: approximate limits and the approximate
  discontinuity set.
* `hasApproxLimitVec_iff`: approximate limits are computed componentwise.
* `approxDiscSetVec_eq_iUnion`: `S_u` is the union of the `S_{u^i}`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace BV

/-- `z ∈ F` is the approximate limit of `u : E → F` at `x`. -/
def HasApproxLimitVec (u : E → F) (x : E) (z : F) : Prop :=
  Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r, ‖u y - z‖) (𝓝[>] 0) (𝓝 0)

/-- The approximate discontinuity set of a vector-valued function. -/
def approxDiscSetVec (u : E → F) : Set E := {x | ¬ ∃ z, HasApproxLimitVec u x z}

theorem norm_le_sum_abs_inner (w : F) :
    ‖w‖ ≤ ∑ i, |inner ℝ (vbasis F i) w| := by
  conv_lhs => rw [← (vbasis F).sum_repr' w]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, (vbasis F).orthonormal.1 i, mul_one, Real.norm_eq_abs]

theorem abs_inner_le_norm' (i : Fin (Module.finrank ℝ F)) (w : F) :
    |inner ℝ (vbasis F i) w| ≤ ‖w‖ := by
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(vbasis F).orthonormal.1 i, one_mul]

theorem hasApproxLimitVec_iff {u : E → F} (hu : LocallyIntegrable u) {x : E} {z : F} :
    HasApproxLimitVec u x z ↔
      ∀ i, HasApproxLimit (vcomp u i) x (inner ℝ (vbasis F i) z) := by
  have hint : ∀ r : ℝ, IntegrableOn (fun y ↦ u y - z) (closedBall x r) := fun r ↦
    (hu.integrableOn_isCompact (isCompact_closedBall x r)).sub
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hn : ∀ r : ℝ, IntegrableOn (fun y ↦ ‖u y - z‖) (closedBall x r) := fun r ↦ (hint r).norm
  have hc : ∀ (i : Fin (Module.finrank ℝ F)) (r : ℝ),
      IntegrableOn (fun y ↦ |vcomp u i y - inner ℝ (vbasis F i) z|) (closedBall x r) := by
    intro i r
    have := ((innerSL ℝ (vbasis F i)).integrable_comp (hint r)).abs
    refine this.congr (ae_of_all _ fun y ↦ ?_)
    simp [vcomp, inner_sub_right]
  have hcomp : ∀ (i : Fin (Module.finrank ℝ F)) (y : E),
      |vcomp u i y - inner ℝ (vbasis F i) z| = |inner ℝ (vbasis F i) (u y - z)| := by
    intro i y; simp [vcomp, inner_sub_right]
  have hnn : ∀ r : ℝ, 0 ≤ ⨍ y in closedBall x r, ‖u y - z‖ := fun r ↦ by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun y ↦ norm_nonneg _)
  constructor
  · intro h i
    refine squeeze_zero' (Eventually.of_forall fun r ↦ ballAvg_nonneg _ r)
      (Eventually.of_forall fun r ↦ ?_) h
    exact setAverage_mono' (hc i r) (hn r) fun y ↦ by
      rw [hcomp]; exact abs_inner_le_norm' i _
  · intro h
    have hsum : Tendsto (fun r : ℝ ↦ ∑ i, ⨍ y in closedBall x r,
        |vcomp u i y - inner ℝ (vbasis F i) z|) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ) fun i _ ↦ h i
    refine squeeze_zero' (Eventually.of_forall hnn) (Eventually.of_forall fun r ↦ ?_) hsum
    have hS : IntegrableOn (fun y ↦ ∑ i, |vcomp u i y - inner ℝ (vbasis F i) z|)
        (closedBall x r) := integrable_finsetSum _ fun i _ ↦ hc i r
    calc ⨍ y in closedBall x r, ‖u y - z‖
        ≤ ⨍ y in closedBall x r, ∑ i, |vcomp u i y - inner ℝ (vbasis F i) z| :=
          setAverage_mono' (hn r) hS fun y ↦ by
            simp only [hcomp]; exact norm_le_sum_abs_inner _
      _ = ∑ i, ⨍ y in closedBall x r, |vcomp u i y - inner ℝ (vbasis F i) z| := by
          rw [setAverage_eq, integral_finsetSum _ fun i _ ↦ hc i r, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [setAverage_eq]

/-- Approximate discontinuity of a vector-valued function: the union of those of the components. -/
theorem approxDiscSetVec_eq_iUnion {u : E → F} (hu : LocallyIntegrable u) :
    approxDiscSetVec u = ⋃ i, approxDiscSet (vcomp u i) := by
  ext x
  simp only [approxDiscSetVec, approxDiscSet, mem_ofPred_eq, mem_iUnion, not_exists]
  constructor
  · intro H
    by_contra hcon
    push Not at hcon
    choose z hz using hcon
    exact H (∑ i, z i • vbasis F i) (by
      rw [hasApproxLimitVec_iff hu]
      intro i
      simpa [inner_sum, inner_smul_right, orthonormal_iff_ite.1 (vbasis F).orthonormal] using hz i)
  · rintro ⟨i, hi⟩ z hz
    exact hi _ ((hasApproxLimitVec_iff hu).1 hz i)

end BV
