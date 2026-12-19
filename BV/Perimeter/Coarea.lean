/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Perimeter.Coarea.Open

/-!
# The Borel coarea formula

For `f ∈ BV(Ω)` measurable and every Borel set `A ⊆ Ω`,
`|Df|(A) = ∫ |D 1_{f>t}|(A) dt`, where `|D 1_{f>t}|` is computed through `levelFun`.
The proof extends the identity from open sets by a Dynkin (π–λ) argument.

This is the main file of the directory `Perimeter/Coarea/`: smooth functions (`Smooth`), layer-cake
identities (`LayerCake`), the coarea formula on open sets (`Basic`, `Open`) and the level-set
functions (`LevelFun`).

## Main declarations

* `totalVariation_eq_lintegral_levelFun`: the Borel coarea formula.
* `aemeasurable_totalVariation_levelFun`: measurability of `t ↦ |D levelFun f t|(A)`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem borelCoarea_key {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) {A : Set Ω} (hA : MeasurableSet A) :
    AEMeasurable (fun t : ℝ ↦ totalVariation Ω (levelFun f t) A) ∧
      ∫⁻ t : ℝ, totalVariation Ω (levelFun f t) A = totalVariation Ω f A := by
  have hopen : ∀ s : Set Ω, IsOpen s →
      AEMeasurable (fun t : ℝ ↦ totalVariation Ω (levelFun f t) s) ∧
        ∫⁻ t : ℝ, totalVariation Ω (levelFun f t) s = totalVariation Ω f s := by
    intro s hs
    let U : Opens E := ⟨Subtype.val '' s, Ω.isOpen.isOpenMap_subtype_val s hs⟩
    have hUle : U ≤ Ω := Subtype.coe_image_subset _ _
    have hUs : Subtype.val ⁻¹' (U : Set E) = s := Subtype.val_injective.preimage_image s
    rw [← hUs]
    refine ⟨?_, (totalVariation_open_eq_lintegral hf hfi hV U hUle).symm⟩
    refine (aemeasurable_perimeter_superlevel hf hfi U hUle).congr ?_
    filter_upwards [ae_totalVariation_levelFun_open hf hfi hV] with t ht
    exact (ht U hUle).symm
  have huniv := hopen univ isOpen_univ
  have hfin : ∫⁻ t : ℝ, totalVariation Ω (levelFun f t) univ ≠ ∞ := by
    rw [huniv.2]; exact measure_ne_top _ _
  revert A
  intro A hA
  refine MeasurableSpace.induction_on_inter (C := fun A _ ↦
    AEMeasurable (fun t : ℝ ↦ totalVariation Ω (levelFun f t) A) ∧
      ∫⁻ t : ℝ, totalVariation Ω (levelFun f t) A = totalVariation Ω f A)
    (BorelSpace.measurable_eq (α := Ω)) isPiSystem_isOpen ?_ ?_ ?_ ?_ A hA
  · simp
  · intro s hs
    exact hopen s hs
  · intro s hsm h
    refine ⟨?_, ?_⟩
    · simp_rw [measure_compl hsm (measure_ne_top _ _)]
      exact huniv.1.sub h.1
    · simp_rw [measure_compl hsm (measure_ne_top _ _)]
      rw [lintegral_sub' h.1 (ne_top_of_le_ne_top hfin (lintegral_mono fun t ↦
        measure_mono (subset_univ s))) (Eventually.of_forall fun t ↦ measure_mono (subset_univ s)),
        huniv.2, h.2]
  · intro g hd hgm h
    refine ⟨?_, ?_⟩
    · simp_rw [measure_iUnion hd hgm]
      exact AEMeasurable.tsum fun i ↦ (h i).1
    · simp_rw [measure_iUnion hd hgm]
      rw [lintegral_tsum fun i ↦ (h i).1]
      exact tsum_congr fun i ↦ (h i).2

/-- The slice measures `t ↦ |D levelFun f t|(A)` are a.e.-measurable for Borel `A ⊆ Ω`. -/
theorem aemeasurable_totalVariation_levelFun {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) {A : Set Ω} (hA : MeasurableSet A) :
    AEMeasurable (fun t : ℝ ↦ totalVariation Ω (levelFun f t) A) :=
  (borelCoarea_key hf hfi hV hA).1

/-- **Borel coarea formula.** -/
theorem totalVariation_eq_lintegral_levelFun {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) {A : Set Ω} (hA : MeasurableSet A) :
    totalVariation Ω f A = ∫⁻ t : ℝ, totalVariation Ω (levelFun f t) A :=
  (borelCoarea_key hf hfi hV hA).2.symm

end BV
