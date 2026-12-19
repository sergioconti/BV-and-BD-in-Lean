/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Decomposition.CantorPart
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Approximate limits and composition

## Main declarations

* `approxDiscSetIn_eq`: inside `Ω`, extending `f` by zero does not change `S_f`.
* `HasApproxLimit.comp_lipschitz`, `approxDiscSet_comp_subset`: `S_{φ ∘ f} ⊆ S_f` for Lipschitz `φ`.
* `ae_hasApproxLimit_self`, `volume_approxDiscSet_eq_zero`: `f̃ = f` a.e. and `|S_f| = 0`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {Ω : TopologicalSpace.Opens E}

namespace BV

/-- At points of `Ω`, approximate limits only see `f` on `Ω`. -/
theorem hasApproxLimit_indicator_iff (f : E → ℝ) {x : E} (hx : x ∈ (Ω : Set E)) {z : ℝ} :
    HasApproxLimit ((Ω : Set E).indicator f) x z ↔ HasApproxLimit f x z := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with r hr
  refine setAverage_congr_fun measurableSet_closedBall (ae_of_all _ fun y hy ↦ ?_)
  have : y ∈ (Ω : Set E) :=
    hεΩ (lt_of_le_of_lt (mem_closedBall.1 hy) (hr.2.trans (half_lt_self hε)))
  simp [Set.indicator_of_mem this]

/-- Inside `Ω`, the approximate discontinuity set of the zero extension is that of `f`. -/
theorem approxDiscSetIn_eq (f : E → ℝ) :
    approxDiscSetIn Ω f = Subtype.val ⁻¹' approxDiscSet f := by
  ext ⟨x, hx⟩
  simp only [approxDiscSetIn, mem_preimage, approxDiscSet, Set.mem_ofPred_eq,
    hasApproxLimit_indicator_iff f hx]

/-- A Lipschitz function preserves approximate limits. -/
theorem HasApproxLimit.comp_lipschitz {f : E → ℝ} (hf : LocallyIntegrable f) {φ : ℝ → ℝ}
    {K : ℝ≥0} (hφ : LipschitzWith K φ) {x : E} {a : ℝ} (h : HasApproxLimit f x a) :
    HasApproxLimit (φ ∘ f) x (φ a) := by
  unfold HasApproxLimit at h ⊢
  refine squeeze_zero' ?_ ?_ (by simpa using h.const_mul (K : ℝ))
  · exact Eventually.of_forall fun r ↦ ballAvg_nonneg (u := φ ∘ f) (x := x) (φ a) r
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hI := integrableOn_abs_sub (x := x) hf a r
    calc ⨍ y in closedBall x r, |(φ ∘ f) y - φ a|
        ≤ ⨍ y in closedBall x r, (K : ℝ) * |f y - a| := by
          refine setAverage_mono' ?_ (hI.const_mul _) fun y ↦ ?_
          · refine Integrable.mono' (hI.const_mul (K : ℝ)) ?_ (ae_of_all _ fun y ↦ ?_)
            · exact ((hφ.continuous.comp_aestronglyMeasurable
                (hf.integrableOn_isCompact (isCompact_closedBall x r)).1).sub
                aestronglyMeasurable_const).norm
            · rw [Real.norm_eq_abs, abs_abs]
              simpa [Real.dist_eq] using hφ.dist_le_mul (f y) a
          · simpa [Real.dist_eq] using hφ.dist_le_mul (f y) a
      _ = (K : ℝ) * ⨍ y in closedBall x r, |f y - a| := by
          rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]; ring

/-- `S_{φ ∘ f} ⊆ S_f` for Lipschitz `φ`. -/
theorem approxDiscSet_comp_subset {f : E → ℝ} (hf : LocallyIntegrable f) {φ : ℝ → ℝ}
    {K : ℝ≥0} (hφ : LipschitzWith K φ) : approxDiscSet (φ ∘ f) ⊆ approxDiscSet f := by
  intro x hx hfx
  obtain ⟨a, ha⟩ := hfx
  exact hx ⟨φ a, ha.comp_lipschitz hf hφ⟩

/-- Lebesgue differentiation: almost every point is a point of approximate continuity with
approximate limit `f x`. -/
theorem ae_hasApproxLimit_self {f : E → ℝ} (hf : LocallyIntegrable f) :
    ∀ᵐ x, HasApproxLimit f x (f x) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (volume : Measure E) hf 1]
    with x hx
  have := hx (fun _ : ℝ ↦ x) id tendsto_id
    (eventually_nhdsWithin_of_forall fun r hr ↦ by simp [le_of_lt (mem_Ioi.1 hr)])
  simpa [HasApproxLimit, Real.norm_eq_abs] using this

/-- `S_f` is Lebesgue-null. -/
theorem volume_approxDiscSet_eq_zero {f : E → ℝ} (hf : LocallyIntegrable f) :
    volume (approxDiscSet f) = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (ae_hasApproxLimit_self hf))
  exact fun h ↦ hx ⟨f x, h⟩

end BV
