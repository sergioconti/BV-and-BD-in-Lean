/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# A criterion for `σ`-finiteness

## Main declarations

* `sigmaFinite_of_lintegral_ne_top`: a measure with an integrable a.e. positive function is
  `σ`-finite.
-/

open MeasureTheory Set
open scoped ENNReal

namespace BV

/-- A measure with an integrable a.e. positive function is `σ`-finite. -/
theorem sigmaFinite_of_lintegral_ne_top {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {h : X → ℝ≥0∞} (hm : Measurable h) (hfin : ∫⁻ x, h x ∂ν ≠ ∞) (hpos : ∀ᵐ x ∂ν, h x ≠ 0) :
    SigmaFinite ν := by
  set S : ℕ → Set X := fun k ↦ {x | ((k : ℝ≥0∞) + 1)⁻¹ ≤ h x} ∪ {x | h x = 0}
  refine ⟨⟨⟨S, fun _ ↦ mem_univ _, fun k ↦ ?_, ?_⟩⟩⟩
  · have h0 : ν {x | h x = 0} = 0 := by
      have := ae_iff.1 hpos
      simpa using this
    refine (measure_union_le _ _).trans_lt ?_
    rw [h0, add_zero]
    refine (meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.inv_ne_zero.2 (by finiteness))
      (ENNReal.inv_ne_top.2 (by simp))).trans_lt ?_
    exact ENNReal.div_lt_top hfin (ENNReal.inv_ne_zero.2 (by finiteness))
  · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    by_cases hx : h x = 0
    · exact ⟨0, Or.inr hx⟩
    · obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hx
      exact ⟨k, Or.inl ((ENNReal.inv_le_inv.2 (by simp)).trans hk.le)⟩

end BV
