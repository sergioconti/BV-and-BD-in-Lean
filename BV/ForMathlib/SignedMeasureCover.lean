/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Local bounds for signed measures

## Main declarations

* `abs_signedMeasure_le_of_cover`: a bound `|s| ≤ C μ` that holds on the subsets of each member of a
  countable cover holds globally.
-/

open MeasureTheory Set

namespace BV

/-- If `|s(A)| ≤ C μ(A)` for the measurable subsets `A` of `S ∩ U j`, for each `j`, and the `U j`
cover `S`, then `|s(S)| ≤ C μ(S)`. -/
theorem abs_signedMeasure_le_of_cover {X : Type*} [MeasurableSpace X] (s : SignedMeasure X)
    (μ : Measure X) [IsFiniteMeasure μ] {C : ℝ} {S : Set X} (hS : MeasurableSet S)
    {U : ℕ → Set X} (hU : ∀ j, MeasurableSet (U j)) (hcov : S ⊆ ⋃ j, U j)
    (h : ∀ j, ∀ A : Set X, MeasurableSet A → A ⊆ S ∩ U j → |s A| ≤ C * μ.real A) :
    |s S| ≤ C * μ.real S := by
  set A : ℕ → Set X := disjointed fun j ↦ S ∩ U j with hA
  have hAm : ∀ j, MeasurableSet (A j) := MeasurableSet.disjointed fun j ↦ hS.inter (hU j)
  have hAd : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed _
  have hAU : ⋃ j, A j = S := by
    rw [hA, iUnion_disjointed, ← inter_iUnion]
    exact inter_eq_left.2 hcov
  have h1 : HasSum (fun j ↦ s (A j)) (s S) := by
    have := s.m_iUnion hAm hAd
    rwa [hAU] at this
  have h2 : HasSum (fun j ↦ C * μ.real (A j)) (C * μ.real S) := by
    have := μ.toSignedMeasure.hasSum_of_disjoint_iUnion hAm hAd
    rw [hAU] at this
    simp only [Measure.toSignedMeasure_apply_measurable (hAm _),
      Measure.toSignedMeasure_apply_measurable hS] at this
    exact this.mul_left C
  have h3 : ∀ j, ‖s (A j)‖ ≤ C * μ.real (A j) := fun j ↦
    h j (A j) (hAm j) (disjointed_subset _ j)
  exact h1.norm_le_of_bounded h2 h3

end BV
