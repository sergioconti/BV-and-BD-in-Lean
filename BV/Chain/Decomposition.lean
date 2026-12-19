/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.Volpert

/-!
# The chain rule and the decomposition of the derivative

For `f ∈ BV(Ω)` and a Lipschitz `φ` (with `φ 0 = 0` if `|Ω| = ∞`), the parts of
`D(φ ∘ f)` in the decomposition `Df = ∇f dx + D^c f + D^d f` are
`∇(φ ∘ f) = φ'(f) ∇f` a.e., `D^c(φ ∘ f) = φ'(f̃) D^c f`, and
`D^d(φ ∘ f) = c (φ(f⁺) - φ(f⁻)) ν_f μH[n-1] ⌞ S_{φ ∘ f}`. In particular `φ ∘ f ∈ SBV` if `f ∈ SBV`.

The singular part of `Df` lives on a Lebesgue-null set `singSet Ω f`. Off it, `|Df| = |∇f| dx`
and `ν_f |∇f| = ∇f` a.e. (`polarDensity_mul_norm_ae`). The chain rule shows that
`D_v(φ ∘ f)` agrees with `φ'(f) ∂_v f dx` off the Lebesgue-null set `singSet Ω f ∪ S_f`, and
uniqueness of the Lebesgue decomposition identifies the parts.
`|Dg|` does not charge `S_f ∖ S_g` (`MemBV.varPush_diff_approxDiscSet_eq_zero`), so the Cantor part
is not affected by the possibly smaller jump set of `g = φ ∘ f`.

## Main declarations

* `singSet`, `MemBV.derivSing_apply_eq`, `MemBV.derivCantor_apply_apply`
  (`D^c_v f(A) = ∫_A ν_f v d|D^c f|`).
* `lineDerivDensity_comp_ae`, `derivDensity_comp_ae`: `∇(φ ∘ f) = φ'(f) ∇f`.
* `derivCantor_comp_apply_apply`: `D^c(φ ∘ f) = φ'(f̃) D^c f`.
* `derivDisc_comp_apply_apply`: the jump part of `D(φ ∘ f)`.
* `MemBV.variation_derivCantor_preimage_eq_zero`: `|D^c f|({f̃ ∈ N}) = 0` if `|N| = 0`.
* `IsSBV.comp_lipschitz`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-! ### The Lebesgue-null set carrying `D^s f` -/

variable (Ω) in
/-- A Lebesgue-null Borel set carrying the singular part `D^s f`. -/
def singSet (f : E → ℝ) : Set Ω := (exists_null_set_derivSing (Ω := Ω) f).choose

theorem measurableSet_singSet (f : E → ℝ) : MeasurableSet (singSet Ω f) :=
  (exists_null_set_derivSing (Ω := Ω) f).choose_spec.1

theorem leb_singSet (f : E → ℝ) : Opens.leb Ω (singSet Ω f) = 0 :=
  (exists_null_set_derivSing (Ω := Ω) f).choose_spec.2.1

theorem variation_derivSing_singSet_compl (f : E → ℝ) :
    (derivSing Ω f).variation (V := E →L[ℝ] ℝ) (singSet Ω f)ᶜ = 0 :=
  (exists_null_set_derivSing (Ω := Ω) f).choose_spec.2.2

theorem variation_derivAbs_singSet (f : E → ℝ) :
    (derivAbs Ω f).variation (V := E →L[ℝ] ℝ) (singSet Ω f) = 0 := by
  rw [derivAbs, Measure.variation_withDensityᵥ (integrable_derivDensity f)]
  exact withDensity_absolutelyContinuous _ _ (leb_singSet f)

/-- `D^s f (A) = Df (A ∩ singSet)`. -/
theorem derivSing_apply_eq (f : E → ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    derivSing Ω f A = derivMeasure Ω f (A ∩ singSet Ω f) := by
  have hN := measurableSet_singSet (Ω := Ω) f
  have h1 : derivSing Ω f (A \ singSet Ω f) = 0 :=
    VectorMeasure.apply_eq_zero_of_variation_eq_zero (variation_derivSing_singSet_compl f)
      (fun x hx ↦ hx.2)
  have h2 : derivAbs Ω f (A ∩ singSet Ω f) = 0 :=
    VectorMeasure.apply_eq_zero_of_variation_eq_zero (variation_derivAbs_singSet f)
      inter_subset_right
  have h3 := VectorMeasure.of_union (v := derivSing Ω f) (disjoint_sdiff_inter.symm)
    (hA.inter hN) (hA.diff hN)
  rw [inter_union_sdiff] at h3
  rw [h3, h1, add_zero, derivSing, sub_apply, h2, sub_zero]

/-- Off `singSet`, `D_v f` is `∂_v f dx`. -/
theorem lineDerivMeasure_eq_setIntegral_of_subset (f : E → ℝ) (v : E) {A : Set Ω}
    (hA : MeasurableSet A) (hAN : A ⊆ (singSet Ω f)ᶜ) :
    lineDerivMeasure Ω f v A = ∫ x in A, lineDerivDensity Ω f v x ∂(Opens.leb Ω) := by
  have h1 : derivSing Ω f A = 0 :=
    VectorMeasure.apply_eq_zero_of_variation_eq_zero (variation_derivSing_singSet_compl f) hAN
  have h := derivMeasure_eq_derivAbs_add_derivSing (Ω := Ω) f
  rw [← derivMeasure_apply_apply, h, add_apply, h1, add_zero,
    derivAbs_apply_apply f hA, withDensityᵥ_apply (show Integrable (lineDerivDensity Ω f v)
      (Opens.leb Ω) from SignedMeasure.integrable_rnDeriv _ _) hA]

theorem totalVariation_restrict_singSet_compl (f : E → ℝ) :
    (totalVariation Ω f).restrict (singSet Ω f)ᶜ =
      ((Opens.leb Ω).withDensity (fun x ↦ ‖derivDensity Ω f x‖ₑ)).restrict (singSet Ω f)ᶜ := by
  rw [totalVariation_eq_add, Measure.restrict_add,
    Measure.restrict_eq_zero.2 (variation_derivSing_singSet_compl f), add_zero]

/-- `|D^s f| = |Df| ⌞ singSet`. -/
theorem variation_derivSing_eq_restrict (f : E → ℝ) :
    (derivSing Ω f).variation (V := E →L[ℝ] ℝ) = (totalVariation Ω f).restrict (singSet Ω f) := by
  have hN := measurableSet_singSet (Ω := Ω) f
  rw [totalVariation_eq_add, Measure.restrict_add]
  have h1 :
      ((Opens.leb Ω).withDensity (fun x ↦ ‖derivDensity Ω f x‖ₑ)).restrict (singSet Ω f) = 0 :=
    Measure.restrict_eq_zero.2 (withDensity_absolutelyContinuous _ _ (leb_singSet f))
  have h2 : ((derivSing Ω f).variation (V := E →L[ℝ] ℝ)).restrict (singSet Ω f) =
      (derivSing Ω f).variation (V := E →L[ℝ] ℝ) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    simpa [compl_def] using variation_derivSing_singSet_compl (Ω := Ω) f
  rw [h1, h2, zero_add]

theorem leb_restrict_singSet_compl (f : E → ℝ) :
    (Opens.leb Ω).restrict (singSet Ω f)ᶜ = Opens.leb Ω := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  simpa using leb_singSet (Ω := Ω) f

/-- On the absolutely continuous part, `ν_f |∇f| = ∇f`. -/
theorem MemBV.polarDensity_mul_norm_ae {f : E → ℝ} (hf : MemBV Ω f) (v : E) :
    ∀ᵐ x ∂(Opens.leb Ω),
      polarDensity Ω f x v * ‖derivDensity Ω f x‖ = lineDerivDensity Ω f v x := by
  set N := singSet Ω f
  have hN := measurableSet_singSet (Ω := Ω) f
  have hres := leb_restrict_singSet_compl (Ω := Ω) f
  have hDm : Measurable (derivDensity Ω f) :=
    Finset.measurable_sum _ fun i _ ↦ (SignedMeasure.measurable_rnDeriv _ _).smul_const _
  have hνm : Measurable (fun x ↦ polarDensity Ω f x v) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hf.polarDensity_spec.1
  -- `‖ν‖ = 1` where `∇f ≠ 0`
  have hnorm : ∀ᵐ x ∂(Opens.leb Ω), ‖derivDensity Ω f x‖ₑ ≠ 0 → ‖polarDensity Ω f x‖ = 1 := by
    have h := hf.polarDensity_spec.2.1
    have h' : ∀ᵐ x ∂((totalVariation Ω f).restrict Nᶜ), ‖polarDensity Ω f x‖ = 1 :=
      ae_restrict_of_ae h
    rw [totalVariation_restrict_singSet_compl, restrict_withDensity hN.compl, hres] at h'
    exact (ae_withDensity_iff' hDm.eNorm.aemeasurable).1 h'
  have hbound : ∀ᵐ x ∂(Opens.leb Ω),
      ‖polarDensity Ω f x v * ‖derivDensity Ω f x‖‖ ≤ ‖v‖ * ‖derivDensity Ω f x‖ := by
    filter_upwards [hnorm] with x hx
    by_cases h0 : ‖derivDensity Ω f x‖ = 0
    · simp [h0]
    · have h1 := hx fun h ↦ h0 (by
        have h' : ((‖derivDensity Ω f x‖₊ : ℝ≥0) : ℝ≥0∞) = 0 := h
        rw [ENNReal.coe_eq_zero] at h'
        rw [← coe_nnNorm, h', NNReal.coe_zero])
      rw [norm_mul, norm_norm, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc |polarDensity Ω f x v| = ‖polarDensity Ω f x v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖polarDensity Ω f x‖ * ‖v‖ := (polarDensity Ω f x).le_opNorm v
        _ = ‖v‖ := by rw [h1, one_mul]
  have hint : Integrable (fun x ↦ polarDensity Ω f x v * ‖derivDensity Ω f x‖) (Opens.leb Ω) :=
    Integrable.mono' ((integrable_derivDensity f).norm.const_mul ‖v‖)
      (hνm.mul hDm.norm).aestronglyMeasurable hbound
  have hint2 : Integrable (lineDerivDensity Ω f v) (Opens.leb Ω) :=
    SignedMeasure.integrable_rnDeriv _ _
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ ↦ hint.integrableOn)
    (fun s _ _ ↦ hint2.integrableOn) fun A hA _ ↦ ?_
  have hAN : MeasurableSet (A ∩ Nᶜ) := hA.inter hN.compl
  have hAe : (A ∩ Nᶜ : Set Ω) =ᵐ[Opens.leb Ω] A := by
    refine ae_eq_set.2 ⟨by simp [sdiff_eq_empty.2 inter_subset_left], ?_⟩
    exact measure_mono_null (fun x hx ↦ by_contra fun h ↦ hx.2 ⟨hx.1, h⟩) (leb_singSet f)
  have hwd := setIntegral_withDensity_eq_setIntegral_smul (μ := Opens.leb Ω)
    (f := fun x ↦ ‖derivDensity Ω f x‖₊) hDm.nnNorm (fun x ↦ polarDensity Ω f x v) hAN
  have hTV : (totalVariation Ω f).restrict (A ∩ Nᶜ) =
      ((Opens.leb Ω).withDensity (fun x ↦ (‖derivDensity Ω f x‖₊ : ℝ≥0∞))).restrict (A ∩ Nᶜ) := by
    rw [← Measure.restrict_restrict_of_subset (inter_subset_right : A ∩ Nᶜ ⊆ Nᶜ),
      totalVariation_restrict_singSet_compl, Measure.restrict_restrict_of_subset inter_subset_right]
    rfl
  calc ∫ x in A, polarDensity Ω f x v * ‖derivDensity Ω f x‖ ∂(Opens.leb Ω)
      = ∫ x in A ∩ Nᶜ, polarDensity Ω f x v * ‖derivDensity Ω f x‖ ∂(Opens.leb Ω) :=
        (setIntegral_congr_set hAe).symm
    _ = ∫ x in A ∩ Nᶜ, polarDensity Ω f x v ∂(totalVariation Ω f) := by
        rw [hTV, hwd]
        refine setIntegral_congr_fun hAN fun x _ ↦ ?_
        rw [NNReal.smul_def, smul_eq_mul, coe_nnNorm, mul_comm]
    _ = lineDerivMeasure Ω f v (A ∩ Nᶜ) := ((hf.polarDensity_spec).2.2 v hAN).symm
    _ = ∫ x in A ∩ Nᶜ, lineDerivDensity Ω f v x ∂(Opens.leb Ω) :=
        lineDerivMeasure_eq_setIntegral_of_subset f v hAN inter_subset_right
    _ = ∫ x in A, lineDerivDensity Ω f v x ∂(Opens.leb Ω) := setIntegral_congr_set hAe

/-- **The Cantor part as a weighted measure**: `D^c_v f (A) = ∫_A ν_f v d|D^c f|`. -/
theorem MemBV.derivCantor_apply_apply {f : E → ℝ} (hf : MemBV Ω f) {A : Set Ω}
    (hA : MeasurableSet A) (v : E) :
    derivCantor Ω f A v =
      ∫ x in A, polarDensity Ω f x v ∂((derivCantor Ω f).variation (V := E →L[ℝ] ℝ)) := by
  have hS := hf.measurableSet_approxDiscSetIn.compl
  have hN := measurableSet_singSet (Ω := Ω) f
  rw [derivCantor, VectorMeasure.restrict_apply _ hS hA, derivSing_apply_eq f (hA.inter hS),
    derivMeasure_apply_apply, (hf.polarDensity_spec).2.2 v ((hA.inter hS).inter hN),
    VectorMeasure.variation_restrict hS, variation_derivSing_eq_restrict,
    Measure.restrict_restrict hS, Measure.restrict_restrict hA, inter_assoc]

/-! ### The chain rule and the decomposition -/

section Chain

variable {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {φ : ℝ → ℝ} {K : ℝ≥0}
  (hφ : LipschitzWith K φ) (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞)
include hf hfBV hp hφ h0

omit hf hp hφ h0 in
theorem MemBV.locallyIntegrable_indicator : LocallyIntegrable ((Ω : Set E).indicator f) :=
  ((integrable_indicator_iff Ω.isOpen.measurableSet).2 hfBV.1).locallyIntegrable

omit hf hfBV hp hφ h0 in
/-- Transfer of a.e. statements from `E` to `Ω`. -/
theorem ae_leb_of_ae {P : E → Prop} (h : ∀ᵐ x : E, P x) : ∀ᵐ x : Ω ∂(Opens.leb Ω), P x := by
  rw [ae_iff] at h ⊢
  have hc := (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).comap_apply
    (volume : Measure E) {x : Ω | ¬ P (x : E)}
  rw [Opens.leb]
  erw [hc]
  exact measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx) h

omit hf hp hφ h0 in
theorem leb_approxDiscSetIn : Opens.leb Ω (approxDiscSetIn Ω f) = 0 := by
  have h := ae_leb_of_ae (Ω := Ω) (ae_hasApproxLimit_self hfBV.locallyIntegrable_indicator)
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 h)
  exact fun hx' ↦ hx ⟨_, hx'⟩

omit hfBV hφ h0 in
/-- `f̃ = f` almost everywhere. -/
theorem ae_apLiminf_eq : ∀ᵐ x : Ω ∂(Opens.leb Ω), apLiminf f x = f x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hg := Real.measurable_arctan.comp hf
  have hloc : LocallyIntegrable (Real.arctan ∘ f) := fun x ↦
    ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
      Measure.integrableOn_of_bounded (M := Real.pi / 2) measure_closedBall_lt_top.ne
        hg.aestronglyMeasurable (ae_of_all _ fun y ↦ by simpa using abs_arctan_le f y)⟩
  filter_upwards [ae_leb_of_ae (Ω := Ω) (ae_hasApproxLimit_self hloc)] with x hx
  have hx' : (x : E) ∉ approxDiscSet (Real.arctan ∘ f) := fun hS ↦ hS ⟨_, hx⟩
  rw [apLiminf_eq_tan, (hasApproxLimit_apLiminf hg (abs_arctan_le f) hx').unique hx hloc,
    Function.comp_apply, Real.tan_arctan]

/-- Off `S_f`, `D_v (φ ∘ f)(A) = ∫_A φ'(f̃) ν_f v d|Df|`. -/
theorem lineDerivMeasure_comp_of_subset_compl (v : E) {A : Set Ω} (hA : MeasurableSet A)
    (hAS : A ⊆ (approxDiscSetIn Ω f)ᶜ) :
    lineDerivMeasure Ω (φ ∘ f) v A =
      ∫ x in A, deriv φ (apLiminf f x) * polarDensity Ω f x v ∂(totalVariation Ω f) := by
  set B : Set E := Subtype.val '' A
  have hB : MeasurableSet B := Ω.isOpen.measurableSet.subtype_image hA
  have hpre : Subtype.val ⁻¹' B = A := Subtype.val_injective.preimage_image A
  have h := lineDerivMeasure_comp_eq hf hfBV hp hφ h0 v hB
  have h1 : B ∩ ((Ω : Set E) \ approxDiscSet f) = B := by
    refine inter_eq_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have := hAS hx
    rw [approxDiscSetIn_eq] at this
    exact ⟨x.2, this⟩
  have h2 : B ∩ ((Ω : Set E) ∩ approxDiscSet f) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨x, hx, rfl⟩, -, hxS⟩
    have := hAS hx
    rw [approxDiscSetIn_eq] at this
    exact this hxS
  rw [hpre, h1, h2, Measure.restrict_empty, integral_zero_measure, mul_zero, add_zero] at h
  rw [h, varPush, measurableEmbedding_val.setIntegral_map, hpre]
  refine setIntegral_congr_fun hA fun x _ ↦ ?_
  simp only [polarExt_coe]

/-- On `S_f`, `D_v (φ ∘ f)(A) = c ∫_A (φ(f⁺) - φ(f⁻)) ν_f v dμH[n-1]`. -/
theorem lineDerivMeasure_comp_of_subset (v : E) {A : Set Ω} (hA : MeasurableSet A)
    (hAS : A ⊆ approxDiscSetIn Ω f) :
    lineDerivMeasure Ω (φ ∘ f) v A =
      gaussGreenConst E * ∫ x in Subtype.val '' A, (φ (apLimsup f x) - φ (apLiminf f x)) *
        polarExt Ω f x v ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  set B : Set E := Subtype.val '' A
  have hB : MeasurableSet B := Ω.isOpen.measurableSet.subtype_image hA
  have hpre : Subtype.val ⁻¹' B = A := Subtype.val_injective.preimage_image A
  have h := lineDerivMeasure_comp_eq hf hfBV hp hφ h0 v hB
  have h1 : B ∩ ((Ω : Set E) \ approxDiscSet f) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨x, hx, rfl⟩, -, hxS⟩
    have := hAS hx
    rw [approxDiscSetIn_eq] at this
    exact hxS this
  have h2 : B ∩ ((Ω : Set E) ∩ approxDiscSet f) = B := by
    refine inter_eq_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have := hAS hx
    rw [approxDiscSetIn_eq] at this
    exact ⟨x.2, this⟩
  rw [hpre, h1, h2, Measure.restrict_empty, integral_zero_measure, zero_add] at h
  exact h

/-- `|D(φ ∘ f)|` does not charge `S_f ∖ S_{φ ∘ f}`. -/
theorem lineDerivMeasure_comp_eq_zero_of_subset (v : E) {A : Set Ω} (hA : MeasurableSet A)
    (hAS : A ⊆ approxDiscSetIn Ω f) (hAg : A ⊆ (approxDiscSetIn Ω (φ ∘ f))ᶜ) :
    lineDerivMeasure Ω (φ ∘ f) v A = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set B : Set E := Subtype.val '' A
  have hB : MeasurableSet B := Ω.isOpen.measurableSet.subtype_image hA
  have hpre : Subtype.val ⁻¹' B = A := Subtype.val_injective.preimage_image A
  have hgBV := hfBV.comp_lipschitz' hf hp hφ h0
  have hgm : Measurable (φ ∘ f) := hφ.continuous.measurable.comp hf
  have hBΩ : B ⊆ (Ω : Set E) := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hBg : Disjoint B (approxDiscSet (φ ∘ f)) := disjoint_left.2 (by
    rintro _ ⟨x, hx, rfl⟩ hxS
    have := hAg hx
    rw [approxDiscSetIn_eq] at this
    exact this hxS)
  have hW := measurableSet_weakDiscSet hf
  -- on `S*_f`
  have hz1 : varPush Ω (φ ∘ f) (B ∩ weakDiscSet f) = 0 := by
    have h := hgBV.varPush_diff_approxDiscSet_eq_zero hgm hp (hB.inter hW)
      (hfBV.sigmaFinite_restrict_weakDiscSet hf hp (hB.inter hW) (inter_subset_inter_left _ hBΩ))
    rwa [sdiff_eq_left.2 (hBg.mono_left inter_subset_left)] at h
  -- off `S*_f`
  have hz2 : varPush Ω (φ ∘ f) (B \ weakDiscSet f) = 0 := by
    refine varPush_comp_absolutelyContinuous hf hfBV hp hφ h0
      (measure_mono_null (fun x hx ↦ ?_) (hfBV.varPush_approxDiscSet_diff hf hp))
    obtain ⟨⟨y, hy, rfl⟩, hxW⟩ := hx
    have := hAS hy
    rw [approxDiscSetIn_eq] at this
    exact ⟨this, hxW⟩
  have hz : varPush Ω (φ ∘ f) B = 0 := by
    rw [← inter_union_sdiff B (weakDiscSet f)]; exact measure_union_null hz1 hz2
  rw [varPush, Measure.map_apply measurable_subtype_coe hB, hpre] at hz
  have := abs_lineDerivMeasure_le (Ω := Ω) (φ ∘ f) v hA
  rw [measureReal_def, hz, ENNReal.toReal_zero, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- The exceptional Lebesgue-null set `singSet Ω f ∪ S_f`. -/
theorem leb_singSet_union : Opens.leb Ω (singSet Ω f ∪ approxDiscSetIn Ω f) = 0 :=
  measure_union_null (leb_singSet f) (leb_approxDiscSetIn hfBV)

/-- Off `singSet Ω f ∪ S_f`, `D_v (φ ∘ f) = φ'(f) ∂_v f dx`. -/
theorem lineDerivMeasure_comp_of_subset_compl' (v : E) {A : Set Ω} (hA : MeasurableSet A)
    (hAM : A ⊆ (singSet Ω f ∪ approxDiscSetIn Ω f)ᶜ) :
    lineDerivMeasure Ω (φ ∘ f) v A =
      ∫ x in A, deriv φ (f x) * lineDerivDensity Ω f v x ∂(Opens.leb Ω) := by
  have hAN : A ⊆ (singSet Ω f)ᶜ := fun x hx h ↦ hAM hx (Or.inl h)
  have hAS : A ⊆ (approxDiscSetIn Ω f)ᶜ := fun x hx h ↦ hAM hx (Or.inr h)
  have hDm : Measurable (derivDensity Ω f) :=
    Finset.measurable_sum _ fun i _ ↦ (SignedMeasure.measurable_rnDeriv _ _).smul_const _
  have hTV : (totalVariation Ω f).restrict A =
      ((Opens.leb Ω).withDensity (fun x ↦ (‖derivDensity Ω f x‖₊ : ℝ≥0∞))).restrict A := by
    rw [← Measure.restrict_restrict_of_subset hAN, totalVariation_restrict_singSet_compl,
      Measure.restrict_restrict_of_subset hAN]
    rfl
  rw [lineDerivMeasure_comp_of_subset_compl hf hfBV hp hφ h0 v hA hAS, hTV,
    setIntegral_withDensity_eq_setIntegral_smul hDm.nnNorm _ hA]
  refine setIntegral_congr_ae hA ?_
  filter_upwards [hfBV.polarDensity_mul_norm_ae v, ae_apLiminf_eq hf hp] with x h1 h2 _
  rw [NNReal.smul_def, smul_eq_mul, coe_nnNorm, h2, ← h1]
  ring

theorem integrable_deriv_comp_mul (v : E) :
    Integrable (fun x : Ω ↦ deriv φ (f x) * lineDerivDensity Ω f v x) (Opens.leb Ω) :=
  (SignedMeasure.integrable_rnDeriv (lineDerivMeasure Ω f v) (Opens.leb Ω)).bdd_mul (c := K)
    ((measurable_deriv φ).comp (hf.comp measurable_subtype_coe)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ norm_deriv_le_of_lipschitz hφ)

/-- The Lebesgue decomposition of `D_v (φ ∘ f)`: the singular part `t` is
`A ↦ D_v (φ ∘ f)(A ∩ (singSet Ω f ∪ S_f))`. -/
theorem exists_lebesgue_decomposition_comp (v : E) :
    ∃ t : SignedMeasure Ω, t ⟂ᵥ (Opens.leb Ω).toENNRealVectorMeasure ∧
      lineDerivMeasure Ω (φ ∘ f) v =
        t + (Opens.leb Ω).withDensityᵥ (fun x ↦ deriv φ (f x) * lineDerivDensity Ω f v x) ∧
      ∀ A, MeasurableSet A →
        t A = lineDerivMeasure Ω (φ ∘ f) v (A ∩ (singSet Ω f ∪ approxDiscSetIn Ω f)) := by
  set Mset := singSet Ω f ∪ approxDiscSetIn Ω f
  have hMm : MeasurableSet Mset :=
    (measurableSet_singSet f).union hfBV.measurableSet_approxDiscSetIn
  have hM0 : Opens.leb Ω Mset = 0 := leb_singSet_union hf hfBV hp hφ h0
  set w := fun x : Ω ↦ deriv φ (f x) * lineDerivDensity Ω f v x
  have hw := integrable_deriv_comp_mul hf hfBV hp hφ h0 v
  set t := lineDerivMeasure Ω (φ ∘ f) v - (Opens.leb Ω).withDensityᵥ w
  have hoff : ∀ A, MeasurableSet A → A ⊆ Msetᶜ → t A = 0 := fun A hA hAM ↦ by
    rw [sub_apply, lineDerivMeasure_comp_of_subset_compl' hf hfBV hp hφ h0 v hA hAM,
      withDensityᵥ_apply hw hA, sub_self]
  refine ⟨t, ⟨Msetᶜ, hMm.compl, fun u hu ↦ ?_, fun u hu ↦ ?_⟩, (sub_add_cancel _ _).symm,
    fun A hA ↦ ?_⟩
  · by_cases hum : MeasurableSet u
    · exact hoff u hum hu
    · exact VectorMeasure.not_measurable _ hum
  · by_cases hum : MeasurableSet u
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hum]
      exact measure_mono_null (by simpa using hu) hM0
    · exact VectorMeasure.not_measurable _ hum
  · have hsplit := VectorMeasure.of_union (v := t) (disjoint_sdiff_inter.symm)
      (hA.inter hMm) (hA.diff hMm)
    rw [inter_union_sdiff] at hsplit
    rw [hsplit, hoff _ (hA.diff hMm) (fun x hx ↦ hx.2), add_zero, sub_apply,
      withDensityᵥ_apply hw (hA.inter hMm),
      setIntegral_measure_zero _ (measure_mono_null inter_subset_right hM0), sub_zero]

/-- **The absolutely continuous part of `D(φ ∘ f)`**: `∂_v(φ ∘ f) = φ'(f) ∂_v f` a.e. -/
theorem lineDerivDensity_comp_ae (v : E) :
    lineDerivDensity Ω (φ ∘ f) v =ᵐ[Opens.leb Ω]
      fun x ↦ deriv φ (f x) * lineDerivDensity Ω f v x := by
  obtain ⟨t, ht, hadd, -⟩ := exists_lebesgue_decomposition_comp hf hfBV hp hφ h0 v
  exact (SignedMeasure.eq_rnDeriv t _ (integrable_deriv_comp_mul hf hfBV hp hφ h0 v) ht
    hadd).symm

/-- **`∇(φ ∘ f) = φ'(f) ∇f`** almost everywhere. -/
theorem derivDensity_comp_ae :
    ∀ᵐ x ∂(Opens.leb Ω), derivDensity Ω (φ ∘ f) x = deriv φ (f x) • derivDensity Ω f x := by
  have h := ae_all_iff.2 fun i : Fin (Module.finrank ℝ E) ↦
    lineDerivDensity_comp_ae hf hfBV hp hφ h0 (Module.finBasis ℝ E i)
  filter_upwards [h] with x hx
  simp only [derivDensity, Finset.smul_sum, smul_smul, hx]

/-- `D^s (φ ∘ f)(A) = D(φ ∘ f)(A ∩ (singSet Ω f ∪ S_f))`. -/
theorem derivSing_comp_apply_apply {A : Set Ω} (hA : MeasurableSet A) (v : E) :
    derivSing Ω (φ ∘ f) A v =
      lineDerivMeasure Ω (φ ∘ f) v (A ∩ (singSet Ω f ∪ approxDiscSetIn Ω f)) := by
  obtain ⟨t, ht, hadd, htA⟩ := exists_lebesgue_decomposition_comp hf hfBV hp hφ h0 v
  rw [derivSing_apply_apply _ hA, ← SignedMeasure.eq_singularPart t _ ht hadd, htA A hA]

theorem approxDiscSetIn_comp_subset :
    approxDiscSetIn Ω (φ ∘ f) ⊆ approxDiscSetIn Ω f := by
  intro x hx
  rw [approxDiscSetIn_eq] at hx ⊢
  rintro ⟨z, hz⟩
  refine hx ⟨φ z, ?_⟩
  have h := ((hasApproxLimit_indicator_iff f x.2).2 hz).comp_lipschitz
    hfBV.locallyIntegrable_indicator hφ
  refine (hasApproxLimit_indicator_iff _ x.2).1 ?_
  refine ((hasApproxLimit_indicator_iff (Ω := Ω) _ x.2).2 h).congr fun r ↦ ?_
  refine average_congr (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ (Ω : Set E) <;> simp [hy]

/-- **The Cantor part of `D(φ ∘ f)`**: `D^c(φ ∘ f) = φ'(f̃) D^c f`, i.e.
`D^c_v(φ ∘ f)(A) = ∫_A φ'(f̃) ν_f v d|D^c f|` (compare `MemBV.derivCantor_apply_apply`). -/
theorem derivCantor_comp_apply_apply {A : Set Ω} (hA : MeasurableSet A) (v : E) :
    derivCantor Ω (φ ∘ f) A v =
      ∫ x in A, deriv φ (apLiminf f x) * polarDensity Ω f x v
        ∂((derivCantor Ω f).variation (V := E →L[ℝ] ℝ)) := by
  have hgBV := hfBV.comp_lipschitz' hf hp hφ h0
  have hSg := hgBV.measurableSet_approxDiscSetIn
  have hSf := hfBV.measurableSet_approxDiscSetIn
  have hN := measurableSet_singSet (Ω := Ω) f
  have hsub := approxDiscSetIn_comp_subset hf hfBV hp hφ h0
  set C := A ∩ (approxDiscSetIn Ω (φ ∘ f))ᶜ ∩ (singSet Ω f ∪ approxDiscSetIn Ω f)
  have hC : MeasurableSet C := (hA.inter hSg.compl).inter (hN.union hSf)
  rw [derivCantor, VectorMeasure.restrict_apply _ hSg.compl hA,
    derivSing_comp_apply_apply hf hfBV hp hφ h0 (hA.inter hSg.compl)]
  have hsplit := VectorMeasure.of_union (v := lineDerivMeasure Ω (φ ∘ f) v)
    (disjoint_sdiff_inter.symm) (hC.inter hSf) (hC.diff hSf)
  rw [inter_union_sdiff] at hsplit
  rw [hsplit, lineDerivMeasure_comp_eq_zero_of_subset hf hfBV hp hφ h0 v (hC.inter hSf)
      inter_subset_right (fun x hx ↦ hx.1.1.2), zero_add,
    lineDerivMeasure_comp_of_subset_compl hf hfBV hp hφ h0 v (hC.diff hSf)
      (fun x hx ↦ hx.2),
    derivCantor, VectorMeasure.variation_restrict hSf.compl, variation_derivSing_eq_restrict,
    Measure.restrict_restrict hSf.compl, Measure.restrict_restrict hA]
  congr 2
  ext x
  simp only [C, mem_inter_iff, Set.mem_sdiff, mem_compl_iff, mem_union]
  constructor
  · rintro ⟨⟨⟨hxA, -⟩, hx⟩, hxS⟩
    exact ⟨hxA, hxS, hx.resolve_right hxS⟩
  · rintro ⟨hxA, hxS, hxN⟩
    exact ⟨⟨⟨hxA, fun h ↦ hxS (hsub h)⟩, Or.inl hxN⟩, hxS⟩

/-- **The jump part of `D(φ ∘ f)`**:
`D^d_v(φ ∘ f)(A) = c ∫_{A ∩ S_{φ∘f}} (φ(f⁺) - φ(f⁻)) ν_f v dμH[n-1]`. -/
theorem derivDisc_comp_apply_apply {A : Set Ω} (hA : MeasurableSet A) (v : E) :
    derivDisc Ω (φ ∘ f) A v =
      gaussGreenConst E * ∫ x in Subtype.val '' (A ∩ approxDiscSetIn Ω (φ ∘ f)),
        (φ (apLimsup f x) - φ (apLiminf f x)) * polarExt Ω f x v
        ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hgBV := hfBV.comp_lipschitz' hf hp hφ h0
  have hSg := hgBV.measurableSet_approxDiscSetIn
  have hsub := approxDiscSetIn_comp_subset hf hfBV hp hφ h0
  rw [derivDisc, VectorMeasure.restrict_apply _ hSg hA,
    derivSing_comp_apply_apply hf hfBV hp hφ h0 (hA.inter hSg),
    inter_eq_left.2 (show A ∩ approxDiscSetIn Ω (φ ∘ f) ⊆ singSet Ω f ∪ approxDiscSetIn Ω f from
      fun x hx ↦ Or.inr (hsub hx.2)),
    lineDerivMeasure_comp_of_subset hf hfBV hp hφ h0 v (hA.inter hSg)
      (fun x hx ↦ hsub hx.2)]

omit hφ h0 in
/-- **The Cantor part does not charge `{f̃ ∈ N}`** for Lebesgue-null `N ⊆ ℝ`. In particular
`φ'(f̃)` in the chain rule does not depend on the choice of `φ'` on null sets. -/
theorem MemBV.variation_derivCantor_preimage_eq_zero {N : Set ℝ} (hN : volume N = 0) :
    (derivCantor Ω f).variation (V := E →L[ℝ] ℝ) {x : Ω | apLiminf f x ∈ N} = 0 := by
  have hSf := hfBV.measurableSet_approxDiscSetIn
  have h := hfBV.varPush_preimage_diff_approxDiscSet_eq_zero hf hp hN
  rw [varPush, measurableEmbedding_val.map_apply] at h
  rw [derivCantor, VectorMeasure.variation_restrict hSf.compl, variation_derivSing_eq_restrict,
    Measure.restrict_apply' hSf.compl]
  refine le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq ?_)) bot_le
  rw [approxDiscSetIn_eq]
  exact h

omit hφ h0 in
/-- **`SBV` is stable under composition with Lipschitz functions.** -/
theorem IsSBV.comp_lipschitz (hfS : IsSBV Ω f) (hφ : LipschitzWith K φ)
    (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) :
    IsSBV Ω (φ ∘ f) := by
  refine ⟨hfBV.comp_lipschitz' hf hp hφ h0, VectorMeasure.ext fun A hA ↦ ?_⟩
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [derivCantor_comp_apply_apply hf hfBV hp hφ h0 hA v, hfS.2]
  simp

end Chain

end BV
