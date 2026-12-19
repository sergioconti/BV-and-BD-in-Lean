/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.DiffuseNull
import Mathlib.Analysis.Calculus.DSlope

/-!
# The chain rule as an averaged superposition

Both parts of Vol'pert's chain rule are contained in the single formula
`D(φ ∘ f) = φ̂(f) Df`, where `φ̂(f) = dslope φ f⁻ f⁺` is the difference quotient
`(φ(f⁺) - φ(f⁻)) / (f⁺ - f⁻)` on the jump set and `φ'(f̃)` off it. The formula does not involve
the Hausdorff measure; it is stable under truncation and localization, which is how the boundedness
assumptions are removed later. This file treats bounded `f` and `Ω`.

## Main declarations

* `varPush_restrict_jump_eq_withDensity`: `|Df| ⌞ S_f = c (f⁺ - f⁻) μH[n-1] ⌞ S_f`.
* `lineDerivMeasure_comp_eq_dslope_of_bounded`: `D(φ ∘ f) = dslope φ f⁻ f⁺ · Df`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

/-- The difference quotient of a `K`-Lipschitz function is bounded by `K`. -/
theorem _root_.LipschitzWith.abs_dslope_le {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (a b : ℝ) : |dslope φ a b| ≤ K := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same]; exact norm_deriv_le_of_lipschitz hφ
  · rw [dslope_of_ne _ hne, slope_def_field, abs_div]
    exact div_le_of_le_mul₀ (abs_nonneg _) K.coe_nonneg (by
      simpa [Real.dist_eq] using hφ.dist_le_mul b a)

/-- The difference quotient of a Borel function is jointly Borel. -/
theorem _root_.Measurable.dslope_comp {X : Type*} [MeasurableSpace X] {φ : ℝ → ℝ}
    (hφ : Measurable φ) {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x ↦ dslope φ (a x) (b x) := by
  have : (fun x ↦ dslope φ (a x) (b x)) =
      fun x ↦ if b x = a x then deriv φ (a x) else (φ (b x) - φ (a x)) / (b x - a x) := by
    funext x
    split_ifs with h
    · rw [h, dslope_same]
    · rw [dslope_of_ne _ h, slope_def_field]
  rw [this]
  exact Measurable.ite (measurableSet_eq_fun hb ha) ((measurable_deriv φ).comp ha)
    (((hφ.comp hb).sub (hφ.comp ha)).div (hb.sub ha))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem measurable_apLiminf_of_bounded [Nontrivial E] {f : E → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) : Measurable (apLiminf f) := by
  obtain ⟨T, hTc, hTd⟩ := exists_countable_dense ℝ
  rw [← show levelAlpha T f = apLiminf f from funext (levelAlpha_eq_apLiminf hM hTd)]
  exact measurable_levelAlpha hTd hM hTc hf

theorem measurable_apLimsup_of_bounded [Nontrivial E] {f : E → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) : Measurable (apLimsup f) := by
  obtain ⟨T, hTc, hTd⟩ := exists_countable_dense ℝ
  rw [← show levelBeta T f = apLimsup f from funext (levelBeta_eq_apLimsup hM hTd)]
  exact measurable_levelBeta hTd hM hTc hf

theorem measurableSet_approxDiscSet_of_bounded [Nontrivial E] {f : E → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) : MeasurableSet (approxDiscSet f) := by
  have : approxDiscSet f = {x | apLiminf f x < apLimsup f x} := by
    ext x; exact mem_approxDiscSet_iff_apLiminf_lt hf hM
  rw [this]
  exact measurableSet_lt (measurable_apLiminf_of_bounded hf hM)
    (measurable_apLimsup_of_bounded hf hM)

section Bounded

variable (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Measurable f) {M : ℝ}
  (hM : ∀ y, |f y| ≤ M) (hfBV : MemBV Ω f) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
include hΩ hf hM hfBV hp

/-- **`|Df| ⌞ S_f = c (f⁺ - f⁻) μH[n-1] ⌞ S_f`**, on a Borel `C ⊆ Ω ∩ S_f`. -/
theorem varPush_restrict_jump_eq_withDensity {C : Set E} (hC : MeasurableSet C)
    (hCS : C ⊆ (Ω : Set E) ∩ approxDiscSet f) :
    (varPush Ω f).restrict C =
      (ENNReal.ofReal (gaussGreenConst E) •
        μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict C).withDensity
        fun x ↦ ((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0∞) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨T, hTc, hTd, hTBV⟩ := exists_countable_dense_good_levels hΩ hf hfBV.1 hfBV.2.ne
  have hset : {x | levelAlpha T f x < levelBeta T f x} = approxDiscSet f := by
    ext x; exact (mem_approxDiscSet_iff hM hTd hf).symm
  have hα : levelAlpha T f = apLiminf f := funext (levelAlpha_eq_apLiminf hM hTd)
  have hβ : levelBeta T f = apLimsup f := funext (levelBeta_eq_apLimsup hM hTd)
  refine Measure.ext fun D hD ↦ ?_
  have h := jumpModulus hΩ hf hM hfBV.1 hfBV.2.ne hp hTc hTd hTBV (B := D ∩ C) (hD.inter hC)
  rw [hset, hα, hβ, inter_eq_left.2 (inter_subset_right.trans hCS)] at h
  rw [Measure.restrict_apply hD, withDensity_apply _ hD, Measure.restrict_smul,
    Measure.restrict_restrict hD, lintegral_smul_measure, smul_eq_mul]
  exact h

/-- **The chain rule as an averaged superposition** (bounded `f`, `Ω`):
`D_v(φ ∘ f)(B) = ∫_B dslope φ f⁻ f⁺ ν_f v d|Df|`. -/
theorem lineDerivMeasure_comp_eq_dslope_of_bounded {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (h0 : φ 0 = 0) (v : E) {B : Set E} (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ f) v (Subtype.val ⁻¹' B) =
      ∫ x in B, dslope φ (apLiminf f x) (apLimsup f x) * polarExt Ω f x v ∂(varPush Ω f) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hα := measurable_apLiminf_of_bounded hf hM
  have hβ := measurable_apLimsup_of_bounded hf hM
  have hS := measurableSet_approxDiscSet_of_bounded hf hM
  have hmem : ∀ x, x ∈ approxDiscSet f ↔ apLiminf f x < apLimsup f x := fun x ↦
    mem_approxDiscSet_iff_apLiminf_lt hf hM
  have hle : ∀ x, apLiminf f x ≤ apLimsup f x := fun x ↦
    levelAlpha_le_levelBeta (x := x) hM dense_univ
  set F : E → ℝ := fun x ↦ dslope φ (apLiminf f x) (apLimsup f x) * polarExt Ω f x v with hF
  have hFm : Measurable F := (hφ.continuous.measurable.dslope_comp hα hβ).mul
    (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hfBV.measurable_polarExt)
  have hFi : Integrable F (varPush Ω f) := by
    refine Integrable.mono' (integrable_const (K * ‖v‖)) hFm.aestronglyMeasurable ?_
    filter_upwards [hfBV.ae_norm_polarExt] with x hx
    rw [hF, norm_mul, Real.norm_eq_abs]
    refine mul_le_mul (hφ.abs_dslope_le _ _) ?_ (norm_nonneg _) K.coe_nonneg
    simpa [hx] using (polarExt Ω f x).le_opNorm v
  have hnull : varPush Ω f (Ω : Set E)ᶜ = 0 := by
    rw [varPush, Measure.map_apply measurable_subtype_coe hΩm.compl,
      show (Subtype.val ⁻¹' (Ω : Set E)ᶜ : Set Ω) = ∅ from
        eq_empty_iff_forall_notMem.2 fun x hx ↦ hx x.2, measure_empty]
  rw [lineDerivMeasure_comp_eq_of_bounded hΩ hf hM hfBV hp hφ h0 v hB]
  set C₁ := B ∩ ((Ω : Set E) \ approxDiscSet f)
  set C₂ := B ∩ ((Ω : Set E) ∩ approxDiscSet f)
  have hC₁ : MeasurableSet C₁ := hB.inter (hΩm.diff hS)
  have hC₂ : MeasurableSet C₂ := hB.inter (hΩm.inter hS)
  have hsplit : ∫ x in B, F x ∂(varPush Ω f) =
      ∫ x in C₁, F x ∂(varPush Ω f) + ∫ x in C₂, F x ∂(varPush Ω f) := by
    rw [← setIntegral_union _ hC₂ hFi.integrableOn hFi.integrableOn]
    · refine setIntegral_congr_set (ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ ?_) hnull, ?_⟩)
      · intro hxΩ
        by_cases hxS : x ∈ approxDiscSet f
        exacts [hx.2 (Or.inr ⟨hx.1, hxΩ, hxS⟩), hx.2 (Or.inl ⟨hx.1, hxΩ, hxS⟩)]
      · rw [sdiff_eq_empty.2 (union_subset inter_subset_left inter_subset_left), measure_empty]
    · exact disjoint_left.2 fun x h₁ h₂ ↦ h₁.2.2 h₂.2.2
  rw [hsplit]
  congr 1
  · refine setIntegral_congr_fun hC₁ fun x hx ↦ ?_
    have : apLimsup f x = apLiminf f x :=
      le_antisymm (not_lt.1 fun h ↦ hx.2.2 ((hmem x).2 h)) (hle x)
    rw [hF]; simp only [this, dslope_same]
  · rw [varPush_restrict_jump_eq_withDensity hΩ hf hM hfBV hp hC₂ inter_subset_right,
      integral_withDensity_eq_integral_smul
        (f := fun x ↦ (apLimsup f x - apLiminf f x).toNNReal) (hβ.sub hα).real_toNNReal,
      integral_smul_measure,
      ENNReal.toReal_ofReal gaussGreenConst_pos.le, smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun hC₂ fun x _ ↦ ?_
    have h := sub_smul_dslope φ (apLiminf f x) (apLimsup f x)
    rw [smul_eq_mul] at h
    simp only [hF, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (sub_nonneg.2 (hle x)), ← h, mul_assoc]

end Bounded

end BV
