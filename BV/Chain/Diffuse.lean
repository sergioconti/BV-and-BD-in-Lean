/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.ForMathlib.PushforwardIntegral
import BV.Fine

/-!
# The chain rule off the jump set

For a bounded `f ∈ BV(Ω)` (`Ω` bounded) and a good level `t`, the slice `D(levelFun f t)` is
carried by the points of density `1/2` of `E_t = {f > t}`. Off the jump set `Σ = {α < β}` such a
point has `α = β = t`. Hence on a Borel `S ⊆ Ω ∖ Σ` the slices sit on the level sets
`{α = t}` of the approximate limit `α`. Integrating in `t` gives the diffuse part of the chain rule:
`∫ h(t) D_v (levelFun f t)(S) dt = ∫_S h(α) ν_f v d|Df|`.

## Main declarations

* `lineDerivMeasure_levelFun_eq_inter_levelAlpha`: concentration of the slices.
* `setIntegral_lineDerivMeasure_levelFun_diffuse`: the case `h = 1_I`.
* `integral_mul_lineDerivMeasure_levelFun_diffuse`: bounded Borel weights `h`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

section

variable (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Measurable f) {M : ℝ}
  (hM : ∀ y, |f y| ≤ M) {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
  {T : Set ℝ} (hTc : T.Countable) (hTd : Dense T)
include hΩ hf hM hp hTc hTd

/-- **Concentration of the slices off the jump set**: for a good level `t` and a Borel
`S ⊆ Ω ∖ {α < β}`, `D_v (levelFun f t)(S) = D_v (levelFun f t)(S ∩ {α = t})`. -/
theorem lineDerivMeasure_levelFun_eq_inter_levelAlpha {t : ℝ} (hl : MemBV Ω (levelFun f t))
    (v : E) {S : Set E} (hS : MeasurableSet S)
    (hSN : S ⊆ (Ω : Set E) \ {x | levelAlpha T f x < levelBeta T f x}) :
    lineDerivMeasure Ω (levelFun f t) v (Subtype.val ⁻¹' S) =
      lineDerivMeasure Ω (levelFun f t) v (Subtype.val ⁻¹' (S ∩ {x | levelAlpha T f x = t})) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hαm : Measurable (levelAlpha T f) := measurable_levelAlpha hTd hM hTc hf
  have hEt : MeasurableSet {y : E | t < f y} := measurableSet_lt measurable_const hf
  have hindt := memBV_indicator_superlevel_of_levelFun hΩ hl
  have hS₁ : MeasurableSet (S ∩ {x | levelAlpha T f x = t}) :=
    hS.inter (hαm (measurableSet_singleton t))
  have hS₂ : MeasurableSet (S \ {x | levelAlpha T f x = t}) :=
    hS.diff (hαm (measurableSet_singleton t))
  -- the remainder `S ∖ {α = t}` does not meet the points of density `1/2`
  have hempty : (S \ {x | levelAlpha T f x = t}) ∩ halfSet Ω {y : E | t < f y} = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x ⟨⟨hxS, hxt⟩, hxh⟩ ↦ ?_
    have h1 := levelAlpha_le_of_half hM hTd hxh.2
    have h2 := le_levelBeta_of_half hM hTd hxh.2
    have h3 := (hSN hxS).2
    exact hxt (le_antisymm h1 (h2.trans (not_lt.1 h3)))
  have hzero : totalVariation Ω (levelFun f t) (Subtype.val ⁻¹' (S \ {x | levelAlpha T f x = t}))
      = 0 := by
    rw [totalVariation_levelFun_eq_ind hf hl hindt]
    have h := varPush_eq_smul_restrict_half hEt hindt hp
    have h' : varPush Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))
        (S \ {x | levelAlpha T f x = t}) = 0 := by
      rw [h, smul_apply, Measure.restrict_apply hS₂, hempty, measure_empty, smul_zero]
    unfold varPush at h'
    rwa [Measure.map_apply measurable_subtype_coe hS₂] at h'
  have hD : lineDerivMeasure Ω (levelFun f t) v (Subtype.val ⁻¹' (S \ {x | levelAlpha T f x = t}))
      = 0 := by
    have := abs_lineDerivMeasure_le (Ω := Ω) (levelFun f t) v (measurable_subtype_coe hS₂)
    rw [measureReal_def, hzero, ENNReal.toReal_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  have hunion : (Subtype.val ⁻¹' S : Set Ω) = Subtype.val ⁻¹' (S ∩ {x | levelAlpha T f x = t}) ∪
      Subtype.val ⁻¹' (S \ {x | levelAlpha T f x = t}) := by
    rw [← preimage_union, inter_union_sdiff]
  rw [hunion, VectorMeasure.of_union _ (measurable_subtype_coe hS₁) (measurable_subtype_coe hS₂),
    hD, add_zero]
  exact (disjoint_sdiff_inter.symm.preimage _ : Disjoint _ _)

variable (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞)
include hfi hV

/-- **Diffuse coarea on level sets of `α`**: for a Borel `S ⊆ Ω ∖ {α < β}` and a Borel `I ⊆ ℝ`,
`∫_I D_v (levelFun f t)(S) dt = D_v f (S ∩ α⁻¹ I)`. -/
theorem setIntegral_lineDerivMeasure_levelFun_diffuse (v : E) {S : Set E} (hS : MeasurableSet S)
    (hSN : S ⊆ (Ω : Set E) \ {x | levelAlpha T f x < levelBeta T f x}) {I : Set ℝ}
    (hI : MeasurableSet I) :
    ∫ t in I, lineDerivMeasure Ω (levelFun f t) v (Subtype.val ⁻¹' S) =
      lineDerivMeasure Ω f v (Subtype.val ⁻¹' (S ∩ levelAlpha T f ⁻¹' I)) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hαm : Measurable (levelAlpha T f) := measurable_levelAlpha hTd hM hTc hf
  have hSI : MeasurableSet (S ∩ levelAlpha T f ⁻¹' I) := hS.inter (hαm hI)
  rw [lineDerivMeasure_eq_integral_levelFun hf hfi hV v (measurable_subtype_coe hSI),
    ← integral_indicator hI]
  refine integral_congr_ae ?_
  filter_upwards [ae_memBV_levelFun hf hfi hV] with t hl
  rw [lineDerivMeasure_levelFun_eq_inter_levelAlpha hΩ hf hM hp hTc hTd hl v hSI
    (inter_subset_left.trans hSN)]
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht, lineDerivMeasure_levelFun_eq_inter_levelAlpha hΩ hf hM hp hTc hTd hl v
      hS hSN]
    congr 2
    ext x
    constructor
    · rintro ⟨hxS, hxt⟩
      exact ⟨⟨hxS, show levelAlpha T f x ∈ I from (show levelAlpha T f x = t from hxt) ▸ ht⟩, hxt⟩
    · rintro ⟨⟨hxS, -⟩, hxt⟩; exact ⟨hxS, hxt⟩
  · rw [indicator_of_notMem ht]
    have : S ∩ levelAlpha T f ⁻¹' I ∩ {x | levelAlpha T f x = t} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨⟨_, hxI⟩, hxt⟩ ↦
        ht ((show levelAlpha T f x = t from hxt) ▸ (show levelAlpha T f x ∈ I from hxI))
    rw [this, preimage_empty, VectorMeasure.empty]

/-- **The diffuse part of the weighted coarea formula**: for a Borel `S ⊆ Ω ∖ {α < β}` and a
bounded Borel `h`, `∫ h(t) D_v (levelFun f t)(S) dt = ∫_S h(α) ν_f v d|Df|`. -/
theorem integral_mul_lineDerivMeasure_levelFun_diffuse {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ t, |h t| ≤ C) (v : E) {S : Set E} (hS : MeasurableSet S)
    (hSN : S ⊆ (Ω : Set E) \ {x | levelAlpha T f x < levelBeta T f x}) :
    ∫ t, h t * lineDerivMeasure Ω (levelFun f t) v (Subtype.val ⁻¹' S) =
      ∫ x in S, h (levelAlpha T f x) * polarExt Ω f x v ∂(varPush Ω f) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hαm : Measurable (levelAlpha T f) := measurable_levelAlpha hTd hM hTc hf
  have hfBV : MemBV Ω f := ⟨hfi, lt_top_iff_ne_top.2 hV⟩
  have hgm : Measurable (fun x ↦ polarExt Ω f x v) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hfBV.measurable_polarExt
  have hg : Integrable (fun x ↦ polarExt Ω f x v) ((varPush Ω f).restrict S) := by
    refine Integrable.mono' (integrable_const ‖v‖) hgm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hfBV.ae_norm_polarExt] with x hx
    calc ‖polarExt Ω f x v‖ ≤ ‖polarExt Ω f x‖ * ‖v‖ := (polarExt Ω f x).le_opNorm v
      _ = ‖v‖ := by rw [hx, one_mul]
  refine integral_mul_eq_integral_comp_mul hαm hg
    (integrable_lineDerivMeasure_levelFun hf hfi hV v (measurable_subtype_coe hS))
    (fun I hI ↦ ?_) hm hb
  rw [setIntegral_lineDerivMeasure_levelFun_diffuse hΩ hf hM hp hTc hTd hfi hV v hS hSN hI,
    hfBV.lineDerivMeasure_preimage v (hS.inter (hαm hI)),
    Measure.restrict_restrict (hαm hI), inter_comm]

end

end BV
