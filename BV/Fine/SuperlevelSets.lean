/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Perimeter.Coarea.LevelFun

/-!
# Superlevel sets of finite perimeter

For `f ∈ BV(Ω)` with `Ω` bounded, a countable dense set of levels `t` such that `1_{f>t} ∈ BV(Ω)`.

## Main declarations

* `exists_countable_dense_good_levels`: the statement above.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem memBV_const_of_volume_ne_top (hΩ : volume (Ω : Set E) ≠ ∞) (c : ℝ) :
    MemBV Ω (fun _ ↦ c) := by
  refine ⟨integrableOn_const hΩ, ?_⟩
  have : variation Ω (fun _ : E ↦ c) = 0 := by
    unfold variation
    refine le_antisymm (iSup₂_le fun φ _ ↦ ?_) bot_le
    rw [show ∫ x, c * TestFunction.divCLM φ x = c * ∫ x, TestFunction.divCLM φ x by
        rw [integral_const_mul],
      integral_divCLM_eq_zero]
    simp
  rw [this]; exact ENNReal.zero_lt_top

theorem memBV_const (hΩ : Bornology.IsBounded (Ω : Set E)) (c : ℝ) :
    MemBV Ω (fun _ ↦ c) :=
  memBV_const_of_volume_ne_top hΩ.measure_lt_top.ne c

theorem memBV_indicator_superlevel_of_levelFun (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ}
    {t : ℝ} (h : MemBV Ω (levelFun f t)) :
    MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) := by
  have := h.add (memBV_const hΩ (if t < 0 then 1 else 0))
  convert this using 1
  ext x
  simp [levelFun, superInd_apply, Set.indicator]

/-- A countable dense set of levels `t` for which `{f > t}` has finite perimeter in `Ω`. -/
theorem exists_countable_dense_good_levels (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ}
    (hf : Measurable f) (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) :
    ∃ T : Set ℝ, T.Countable ∧ Dense T ∧
      ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) := by
  set G : Set ℝ := {t | MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))} with hG
  have hae : ∀ᵐ t : ℝ, t ∈ G := by
    filter_upwards [ae_memBV_levelFun hf hfi hV] with t ht
    exact memBV_indicator_superlevel_of_levelFun hΩ ht
  have hGd : Dense G := by
    intro t
    rw [_root_.mem_closure_iff]
    intro U hU htU
    have hpos : 0 < (volume : Measure ℝ) U := hU.measure_pos _ ⟨t, htU⟩
    by_contra hcon
    have : U ⊆ Gᶜ := fun y hy hyG ↦ hcon ⟨y, hy, hyG⟩
    have h0 : (volume : Measure ℝ) Gᶜ = 0 := ae_iff.1 hae
    exact hpos.ne' (measure_mono_null this h0)
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense G
  refine ⟨Subtype.val '' S, hSc.image _, ?_, fun t ht ↦ ?_⟩
  · have h1 : Subtype.val '' closure S ⊆ closure (Subtype.val '' S) :=
      image_closure_subset_closure_image continuous_subtype_val
    rw [hSd.closure_eq, image_univ, Subtype.range_coe] at h1
    intro t
    have := closure_mono h1 (hGd t)
    rwa [closure_closure] at this
  · obtain ⟨s, -, rfl⟩ := ht; exact s.2

end BV
