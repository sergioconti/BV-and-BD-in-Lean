/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain

/-!
# The diffuse part does not charge `σ`-finite sets

For a bounded `g ∈ BV(Ω)` (`Ω` bounded), `|Dg|` vanishes on `B ∖ S_g` whenever `μH[n-1] ⌞ B` is
`σ`-finite: by the Borel coarea formula and the concentration of the slices on `{α = t}` off the
jump set, only the countably many levels `t` with `μH[n-1](B ∩ {α = t}) > 0` could contribute.

By the same argument `|Df|(f̃⁻¹(N) ∖ S_f) = 0` for every Lebesgue-null `N ⊆ ℝ`: a slice at a level
`t ∉ N` does not charge `f̃⁻¹(N)`. Hence `φ'(f̃)` in the chain rule does not depend on the
representative of `φ'`.

## Main declarations

* `varPush_diff_approxDiscSet_eq_zero`: `|Dg|(B ∖ S_g) = 0` if `μH[n-1] ⌞ B` is `σ`-finite.
* `varPush_preimage_diff_approxDiscSet_eq_zero`: `|Df|(f̃⁻¹(N) ∖ S_f) = 0` if `|N| = 0`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- **`|Dg|` does not charge `σ`-finite sets off `S_g`.** -/
theorem varPush_diff_approxDiscSet_eq_zero (hΩ : Bornology.IsBounded (Ω : Set E)) {g : E → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (hgBV : MemBV Ω g) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {B : Set E} (hB : MeasurableSet B)
    (hσ : SigmaFinite (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict B)) :
    varPush Ω g (B \ approxDiscSet g) = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have := hσ
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hk
  obtain ⟨T, hTc, hTd, hTBV⟩ := exists_countable_dense_good_levels hΩ hg hgBV.1 hgBV.2.ne
  set α := levelAlpha T g with hα
  have hαm : Measurable α := measurable_levelAlpha hTd hM hTc hg
  have hset : approxDiscSet g = {x | levelAlpha T g x < levelBeta T g x} := by
    ext x; exact mem_approxDiscSet_iff hM hTd hg
  have hSig : MeasurableSet {x | levelAlpha T g x < levelBeta T g x} :=
    measurableSet_lt_levelAlpha_levelBeta hTd hM hTc hg
  have hC : MeasurableSet (B \ approxDiscSet g) := by rw [hset]; exact hB.diff hSig
  have hcount : {t : ℝ | 0 < (μH[k].restrict B) {x | α x = t}}.Countable :=
    Measure.countable_meas_level_set_pos hαm
  unfold varPush
  rw [Measure.map_apply measurable_subtype_coe hC,
    totalVariation_eq_lintegral_levelFun hg hgBV.1 hgBV.2.ne (measurable_subtype_coe hC)]
  refine le_antisymm ?_ bot_le
  calc ∫⁻ t, totalVariation Ω (levelFun g t) (Subtype.val ⁻¹' (B \ approxDiscSet g))
      ≤ ∫⁻ _ : ℝ, 0 := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_memBV_levelFun hg hgBV.1 hgBV.2.ne, hcount.ae_notMem volume]
          with t hl ht
        have hEt : MeasurableSet {y : E | t < g y} := measurableSet_lt measurable_const hg
        have hindt := memBV_indicator_superlevel_of_levelFun hΩ hl
        have h0 : μH[k] (B ∩ {x | α x = t}) = 0 := by
          have : (μH[k].restrict B) {x | α x = t} = 0 := by
            by_contra h; exact ht (pos_iff_ne_zero.2 h)
          rwa [Measure.restrict_apply
            (show MeasurableSet {x | α x = t} from hαm (measurableSet_singleton t)),
            inter_comm] at this
        have hsub : (B \ approxDiscSet g) ∩ halfSet Ω {y : E | t < g y} ⊆ B ∩ {x | α x = t} := by
          rintro x ⟨⟨hxB, hxS⟩, hxh⟩
          refine ⟨hxB, ?_⟩
          have h1 := levelAlpha_le_of_half (T := T) hM hTd hxh.2
          have h2 := le_levelBeta_of_half (T := T) hM hTd hxh.2
          have h3 : ¬ levelAlpha T g x < levelBeta T g x := fun h ↦ hxS (by rw [hset]; exact h)
          exact le_antisymm h1 (h2.trans (not_lt.1 h3))
        have hv := varPush_eq_smul_restrict_half hEt hindt hp
        have hz :
            varPush Ω ({y | t < g y}.indicator fun _ ↦ (1 : ℝ)) (B \ approxDiscSet g) = 0 := by
          rw [hv, smul_apply, Measure.restrict_apply hC, measure_mono_null hsub h0,
            smul_zero]
        unfold varPush at hz
        rw [Measure.map_apply measurable_subtype_coe hC] at hz
        rw [totalVariation_levelFun_eq_ind hg hl hindt, hz]
    _ = 0 := lintegral_zero

/-- **`|Df|(f̃⁻¹(N) ∖ S_f) = 0`** for every Lebesgue-null set `N ⊆ ℝ`. -/
theorem varPush_preimage_diff_approxDiscSet_eq_zero (hΩ : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfBV : MemBV Ω f) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {N : Set ℝ} (hN : volume N = 0) :
    varPush Ω f (apLiminf f ⁻¹' N \ approxDiscSet f) = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨T, hTc, hTd, hTBV⟩ := exists_countable_dense_good_levels hΩ hf hfBV.1 hfBV.2.ne
  have hα : levelAlpha T f = apLiminf f := funext (levelAlpha_eq_apLiminf hM hTd)
  have hαm : Measurable (apLiminf f) := hα ▸ measurable_levelAlpha hTd hM hTc hf
  have hset : approxDiscSet f = {x | levelAlpha T f x < levelBeta T f x} := by
    ext x; exact mem_approxDiscSet_iff hM hTd hf
  have hSig : MeasurableSet (approxDiscSet f) := by
    rw [hset]; exact measurableSet_lt_levelAlpha_levelBeta hTd hM hTc hf
  set N' := toMeasurable volume N
  have hN' : volume N' = 0 := by rw [measure_toMeasurable, hN]
  set C := apLiminf f ⁻¹' N' \ approxDiscSet f
  have hC : MeasurableSet C := (hαm (measurableSet_toMeasurable _ _)).diff hSig
  refine measure_mono_null (t := C)
    (sdiff_subset_sdiff_left (preimage_mono (subset_toMeasurable _ _))) ?_
  rw [varPush, Measure.map_apply measurable_subtype_coe hC,
    totalVariation_eq_lintegral_levelFun hf hfBV.1 hfBV.2.ne (measurable_subtype_coe hC)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_memBV_levelFun hf hfBV.1 hfBV.2.ne, measure_eq_zero_iff_ae_notMem.1 hN']
    with t hl ht
  have hEt : MeasurableSet {y : E | t < f y} := measurableSet_lt measurable_const hf
  have hindt := memBV_indicator_superlevel_of_levelFun hΩ hl
  have hempty : C ∩ halfSet Ω {y : E | t < f y} = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x ⟨⟨hxN, hxS⟩, hxh⟩ ↦ ht ?_
    have h1 := levelAlpha_le_of_half (T := T) hM hTd hxh.2
    have h2 := le_levelBeta_of_half (T := T) hM hTd hxh.2
    have h3 : ¬ levelAlpha T f x < levelBeta T f x := fun h ↦ hxS (by rw [hset]; exact h)
    have h4 : apLiminf f x = t := hα ▸ le_antisymm h1 (h2.trans (not_lt.1 h3))
    exact h4 ▸ hxN
  have hz : varPush Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) C = 0 := by
    rw [varPush_eq_smul_restrict_half hEt hindt hp, smul_apply, Measure.restrict_apply hC, hempty,
      measure_empty, smul_zero]
  rw [varPush, Measure.map_apply measurable_subtype_coe hC] at hz
  rw [totalVariation_levelFun_eq_ind hf hl hindt, hz, Pi.zero_apply]

end BV
