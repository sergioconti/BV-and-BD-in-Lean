/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Perimeter.Coarea.LevelFun

/-!
# The Borel coarea formula on open sets

For `f ∈ BV(Ω)` and `U ≤ Ω` open: `|Df|(U) = ∫ |D(levelFun f t)|(U) dt`.

## Main declarations

* `totalVariation_open_eq_lintegral`: the formula above.
* `ae_totalVariation_levelFun_open`: for a.e. `t` and every open `U ≤ Ω`,
  `|D levelFun f t|(U) = P({f>t}, U)`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- For a.e. `t` and every open `U ≤ Ω`, `|D levelFun f t|(U) = P({f>t}, U)`. -/
theorem ae_totalVariation_levelFun_open {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) :
    ∀ᵐ t : ℝ, ∀ U : Opens E, U ≤ Ω →
      totalVariation Ω (levelFun f t) (Subtype.val ⁻¹' (U : Set E)) =
        perimeter U {x | t < f x} := by
  filter_upwards [ae_memBV_levelFun hf hfi hV] with t ht U hU
  rw [ht.totalVariation_eq_variation_of_le hU, variation_levelFun hf U t]

theorem totalVariation_open_eq_lintegral {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) (U : Opens E) (hU : U ≤ Ω) :
    totalVariation Ω f (Subtype.val ⁻¹' (U : Set E)) =
      ∫⁻ t : ℝ, totalVariation Ω (levelFun f t) (Subtype.val ⁻¹' (U : Set E)) := by
  have hBV : MemBV Ω f := ⟨hfi, lt_top_iff_ne_top.2 hV⟩
  rw [hBV.totalVariation_eq_variation_of_le hU,
    variation_eq_lintegral_perimeter_superlevel (Ω := U) hf (hfi.mono_set hU)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_totalVariation_levelFun_open hf hfi hV] with t ht
  exact (ht U hU).symm

end BV
