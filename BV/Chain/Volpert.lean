/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.WeakDiscSet

/-!
# Vol'pert's chain rule

The chain rule for `φ ∘ f`, with `f ∈ BV(Ω)` and `φ : ℝ → ℝ` Lipschitz, without boundedness
assumptions on `f` and `Ω`:
`D(φ ∘ f) = φ'(f̃) Df ⌞ (Ω ∖ S_f) + c (φ(f⁺) - φ(f⁻)) ν_f μH[n-1] ⌞ S_f`.

## Main declarations

* `lineDerivMeasure_comp_eq`: the chain rule.
* `MemBV.varPush_preimage_diff_approxDiscSet_eq_zero`: `|Df|(f̃⁻¹(N) ∖ S_f) = 0` if `|N| = 0`, so
  that `φ'(f̃)` is well defined.
* `MemBV.varPush_diff_approxDiscSet_eq_zero`: `|Df|(B ∖ S_f) = 0` if `μH[n-1] ⌞ B` is `σ`-finite.
* `MemBV.lineDerivMeasure_jump`: the jump part of `Df`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- `S_f ∩ Ω` is Borel. -/
theorem MemBV.measurableSet_inter_approxDiscSet {f : E → ℝ} (hfBV : MemBV Ω f) :
    MeasurableSet ((Ω : Set E) ∩ approxDiscSet f) := by
  have h := Ω.isOpen.measurableSet.subtype_image hfBV.measurableSet_approxDiscSetIn
  rw [approxDiscSetIn_eq] at h
  convert h using 1
  ext x
  simp [and_comm]

section

variable {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
include hf hfBV hp

theorem MemBV.varPush_diff_approxDiscSet_of_weak {A : Set E}
    (h : varPush Ω f (A \ weakDiscSet f) = 0) : varPush Ω f (A \ approxDiscSet f) = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h (varPush_compl f))
  by_cases hxΩ : x ∈ (Ω : Set E)
  · exact Or.inl ⟨hx.1, fun hw ↦ hx.2 (weakDiscSet_subset hfBV.1 ⟨hxΩ, hw⟩)⟩
  · exact Or.inr hxΩ

/-- **`|Df|` does not charge `σ`-finite sets off `S_f`.** -/
theorem MemBV.varPush_diff_approxDiscSet_eq_zero {B : Set E} (hB : MeasurableSet B)
    (hσ : SigmaFinite (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict B)) :
    varPush Ω f (B \ approxDiscSet f) = 0 :=
  hfBV.varPush_diff_approxDiscSet_of_weak hf hp (hfBV.varPush_diff_weakDiscSet_eq_zero hf hp hB hσ)

/-- **`|Df|(f̃⁻¹(N) ∖ S_f) = 0`** for every Lebesgue-null `N ⊆ ℝ`. -/
theorem MemBV.varPush_preimage_diff_approxDiscSet_eq_zero {N : Set ℝ} (hN : volume N = 0) :
    varPush Ω f (apLiminf f ⁻¹' N \ approxDiscSet f) = 0 :=
  hfBV.varPush_diff_approxDiscSet_of_weak hf hp
    (hfBV.varPush_preimage_diff_weakDiscSet_eq_zero hf hp hN)

/-- **Vol'pert's chain rule**: for `f ∈ BV(Ω)` and `φ` Lipschitz,
`D_v(φ ∘ f)(B) = ∫_{B ∖ S_f} φ'(f̃) ν_f v d|Df| + c ∫_{B ∩ S_f} (φ(f⁺) - φ(f⁻)) ν_f v dμH[n-1]`. -/
theorem lineDerivMeasure_comp_eq {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) (v : E) {B : Set E} (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ f) v (Subtype.val ⁻¹' B) =
      ∫ x in B ∩ ((Ω : Set E) \ approxDiscSet f),
          deriv φ (apLiminf f x) * polarExt Ω f x v ∂(varPush Ω f) +
      gaussGreenConst E * ∫ x in B ∩ ((Ω : Set E) ∩ approxDiscSet f),
          (φ (apLimsup f x) - φ (apLiminf f x)) * polarExt Ω f x v
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hW : MeasurableSet (weakDiscSet f) := measurableSet_weakDiscSet hf
  have hα := measurable_apLiminf hf
  have hβ := measurable_apLimsup hf
  have hFi := integrable_dslope_mul_polarExt hf hfBV hp hφ v
  set F : E → ℝ := fun x ↦ dslope φ (apLiminf f x) (apLimsup f x) * polarExt Ω f x v with hF
  rw [lineDerivMeasure_comp_eq_dslope hf hfBV hp hφ h0 v hB]
  set C₁ := B ∩ ((Ω : Set E) \ weakDiscSet f)
  set C₂ := B ∩ ((Ω : Set E) ∩ weakDiscSet f)
  have hC₁ : MeasurableSet C₁ := hB.inter (hΩm.diff hW)
  have hC₂ : MeasurableSet C₂ := hB.inter (hΩm.inter hW)
  have hsplit : ∫ x in B, F x ∂(varPush Ω f) =
      ∫ x in C₁, F x ∂(varPush Ω f) + ∫ x in C₂, F x ∂(varPush Ω f) := by
    rw [← setIntegral_union _ hC₂ hFi.integrableOn hFi.integrableOn]
    · refine setIntegral_congr_set (ae_eq_set.2
        ⟨measure_mono_null (fun x hx ↦ ?_) (varPush_compl f), ?_⟩)
      · intro hxΩ
        by_cases hxS : x ∈ weakDiscSet f
        exacts [hx.2 (Or.inr ⟨hx.1, hxΩ, hxS⟩), hx.2 (Or.inl ⟨hx.1, hxΩ, hxS⟩)]
      · rw [sdiff_eq_empty.2 (union_subset inter_subset_left inter_subset_left), measure_empty]
    · exact disjoint_left.2 fun x h₁ h₂ ↦ h₁.2.2 h₂.2.2
  rw [hsplit]
  congr 1
  · have h1 : ∫ x in C₁, F x ∂(varPush Ω f) =
        ∫ x in C₁, deriv φ (apLiminf f x) * polarExt Ω f x v ∂(varPush Ω f) := by
      refine setIntegral_congr_fun hC₁ fun x hx ↦ ?_
      simp only [hF, apLimsup_eq_apLiminf_of_notMem hf hx.2.2, dslope_same]
    rw [h1]
    refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x hx ↦ ?_) (hfBV.varPush_approxDiscSet_diff hf hp)
      exact ⟨not_not.1 fun h ↦ hx.2 ⟨hx.1.1, hx.1.2.1, h⟩, hx.1.2.2⟩
    · rw [sdiff_eq_empty.2, measure_empty]
      exact fun x hx ↦ ⟨hx.1, hx.2.1, fun h ↦ hx.2.2 (weakDiscSet_subset hfBV.1 ⟨hx.2.1, h⟩)⟩
  · have h1 : ∫ x in B ∩ ((Ω : Set E) ∩ approxDiscSet f),
        (φ (apLimsup f x) - φ (apLiminf f x)) * polarExt Ω f x v
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] =
        ∫ x in C₂, (φ (apLimsup f x) - φ (apLiminf f x)) * polarExt Ω f x v
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (hB.inter hfBV.measurableSet_inter_approxDiscSet)
        (fun x hx ↦ ⟨hx.1, hx.2.1, weakDiscSet_subset hfBV.1 hx.2⟩) fun x hx ↦ ?_
      rw [apLimsup_eq_apLiminf_of_notMem hf fun h ↦ hx.2 ⟨hx.1.1, hx.1.2.1, h⟩, sub_self, zero_mul]
    have hle : ∀ x ∈ C₂, (((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0) : ℝ) *
        dslope φ (apLiminf f x) (apLimsup f x) = φ (apLimsup f x) - φ (apLiminf f x) ∨
        ¬ (apLiminf (Real.arctan ∘ f) x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
          apLimsup (Real.arctan ∘ f) x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) := fun x hx ↦ by
      by_cases h : apLiminf (Real.arctan ∘ f) x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
          apLimsup (Real.arctan ∘ f) x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
      · left
        have hlt : apLiminf f x ≤ apLimsup f x := by
          rw [apLiminf_eq_tan, apLimsup_eq_tan]
          exact Real.strictMonoOn_tan.monotoneOn h.1 h.2 (apLiminf_mem_Icc (abs_arctan_le f) x).2.1
        have h2 := sub_smul_dslope φ (apLiminf f x) (apLimsup f x)
        rw [smul_eq_mul] at h2
        rw [Real.coe_toNNReal _ (sub_nonneg.2 hlt), h2]
      · exact Or.inr h
    have hfin := hfBV.ae_weakDiscSet_limits_mem hf hp hC₂ inter_subset_right
    rw [h1, hfBV.varPush_restrict_weakDiscSet hf hp hC₂ inter_subset_right,
      integral_withDensity_eq_integral_smul
        (f := fun x ↦ (apLimsup f x - apLiminf f x).toNNReal) (hβ.sub hα).real_toNNReal,
      integral_smul_measure, ENNReal.toReal_ofReal gaussGreenConst_pos.le, smul_eq_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hfin, ae_restrict_mem hC₂] with x hx hxC
    rw [NNReal.smul_def, smul_eq_mul, hF, ← mul_assoc,
      (hle x hxC).resolve_right (not_not.2 hx)]

/-- **The jump part of `Df`**: `D_v f (B) = c ∫_B (f⁺ - f⁻) ν_f v dμH[n-1]` for Borel
`B ⊆ Ω ∩ S_f`. -/
theorem MemBV.lineDerivMeasure_jump (v : E) {B : Set E} (hB : MeasurableSet B)
    (hBS : B ⊆ (Ω : Set E) ∩ approxDiscSet f) :
    lineDerivMeasure Ω f v (Subtype.val ⁻¹' B) =
      gaussGreenConst E * ∫ x in B, (apLimsup f x - apLiminf f x) * polarExt Ω f x v
        ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have h := lineDerivMeasure_comp_eq hf hfBV hp LipschitzWith.id (Or.inl rfl) v hB
  have h1 : B ∩ ((Ω : Set E) \ approxDiscSet f) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx ↦ hx.2.2 (hBS hx.1).2
  rwa [Function.id_comp, h1, Measure.restrict_empty, integral_zero_measure, zero_add,
    inter_eq_left.2 hBS] at h

end

end BV
