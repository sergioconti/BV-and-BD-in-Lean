/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.Decomposition

/-!
# Total variation of `φ ∘ f` by parts

Consequences of the decomposition of the chain rule (`BV/Chain/Decomposition.lean`) for total
variations: `|D^c(φ ∘ f)| = |φ'(f̃)| |D^c f|`; for `f ∈ SBV`,
`|D(φ ∘ f)|(A) ≤ Lip(φ) ∫_A |∇f| + κ osc(φ) ℋ^{n-1}(A ∩ S_f)`; and `|D(φ ∘ f)|(A) ≥ κ ℋ^{n-1}(A)`
where `φ` jumps from `0` to `1` between `f⁻` and `f⁺` (`κ = gaussGreenConst E`, since `μH` is not
normalized).

## Main declarations

* `variation_derivCantor_le_totalVariation`, `variation_derivCantor_comp`.
* `IsSBV.totalVariation_comp_le`, `MemBV.le_totalVariation_comp`.
* `apLimsup_le_of_forall_le`, `le_apLiminf_of_forall_le`: bounds on `g` bound `g⁺`, `g⁻`.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- `|D^c f| = |D^s f| ⌞ S_f^c ≤ |Df|`. -/
theorem variation_derivCantor_le_totalVariation (f : E → ℝ) (A : Set Ω) :
    (derivCantor Ω f).variation (V := E →L[ℝ] ℝ) A ≤ totalVariation Ω f A := by
  by_cases hS : MeasurableSet (approxDiscSetIn Ω f)ᶜ
  · rw [derivCantor, VectorMeasure.variation_restrict hS, totalVariation_eq_add, add_apply]
    exact (Measure.restrict_apply_le _ _).trans le_add_self
  · rw [derivCantor, VectorMeasure.restrict_not_measurable _ hS, VectorMeasure.variation_zero]
    exact zero_le

section Limits

variable [Nontrivial E] {g : E → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M) (x : E)
include hM

/-- An upper bound for a bounded `g` bounds `g⁺`. -/
theorem apLimsup_le_of_forall_le {b : ℝ} (hb : ∀ y, g y ≤ b) : apLimsup g x ≤ b := by
  have hset : {y : E | b < g y} = {y : E | M < g y} := by
    ext y
    simp only [mem_ofPred_eq]
    exact ⟨fun h ↦ absurd (hb y) (not_le.2 h), fun h ↦ absurd (abs_le.1 (hM y)).2 (not_le.2 h)⟩
  have hd : HasDensity 0 {y : E | b < g y} x := by
    rw [hset]; exact hasDensity_zero_of_ge hM le_rfl
  exact csInf_le (levelBeta_bounds (x := x) hM dense_univ).2 ⟨mem_univ b, hd⟩

/-- A lower bound for a bounded `g` bounds `g⁻`. -/
theorem le_apLiminf_of_forall_le {a : ℝ} (ha : ∀ y, a ≤ g y) : a ≤ apLiminf g x := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hset : {y : E | r < g y} = {y : E | -M - 1 < g y} := by
    ext y
    simp only [mem_ofPred_eq]
    exact ⟨fun _ ↦ by linarith [(abs_le.1 (hM y)).1], fun _ ↦ hr.trans_le (ha y)⟩
  have hd : HasDensity 1 {y : E | r < g y} x := by
    rw [hset]; exact hasDensity_one_of_lt hM (by linarith)
  exact le_csSup (levelAlpha_bounds (x := x) hM dense_univ).2 ⟨mem_univ r, hd⟩

end Limits

section Chain

variable {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {φ : ℝ → ℝ} {K : ℝ≥0}
  (hφ : LipschitzWith K φ) (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞)
include hf hfBV hp hφ h0

/-- `|D^c (φ ∘ f)| = |φ'(f̃)| |D^c f|`. -/
theorem variation_derivCantor_comp {A : Set Ω} (hA : MeasurableSet A) :
    (derivCantor Ω (φ ∘ f)).variation (V := E →L[ℝ] ℝ) A =
      ∫⁻ x in A, ‖deriv φ (apLiminf f x)‖ₑ ∂((derivCantor Ω f).variation (V := E →L[ℝ] ℝ)) := by
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set μc := (derivCantor Ω f).variation (V := E →L[ℝ] ℝ)
  set h : Ω → (E →L[ℝ] ℝ) := fun x ↦ deriv φ (apLiminf f x) • polarDensity Ω f x with hh
  have hle : μc ≤ totalVariation Ω f :=
    Measure.le_intro fun B _ _ ↦ variation_derivCantor_le_totalVariation f B
  have : IsFiniteMeasure μc := isFiniteMeasure_of_le _ hle
  have hnorm : ∀ᵐ x ∂μc, ‖polarDensity Ω f x‖ = 1 :=
    (Measure.absolutelyContinuous_of_le hle).ae_le hfBV.polarDensity_spec.2.1
  have hm : Measurable h :=
    ((measurable_deriv φ).comp ((measurable_apLiminf hf).comp measurable_subtype_coe)).smul
      hfBV.polarDensity_spec.1
  have hint : Integrable h μc := by
    refine Integrable.of_bound hm.aestronglyMeasurable K ?_
    filter_upwards [hnorm] with x hx
    rw [hh, norm_smul, hx, mul_one]
    exact norm_deriv_le_of_lipschitz hφ
  have hD : derivCantor Ω (φ ∘ f) = μc.withDensityᵥ h := by
    refine VectorMeasure.ext fun B hB ↦ ContinuousLinearMap.ext fun v ↦ ?_
    rw [derivCantor_comp_apply_apply hf hfBV hp hφ h0 hB v, withDensityᵥ_apply hint hB,
      ContinuousLinearMap.integral_apply hint.integrableOn v]
    rfl
  rw [hD, Measure.variation_withDensityᵥ hint, withDensity_apply _ hA]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hnorm] with x hx
  rw [hh, eNorm_smul, ← ofReal_norm (polarDensity Ω f x), hx, ENNReal.ofReal_one,
    mul_one]

/-- **Upper bound for `|D(φ ∘ f)|`, `f ∈ SBV`.** -/
theorem IsSBV.totalVariation_comp_le (hfS : IsSBV Ω f) {c : ℝ} (hc : ∀ s t, |φ s - φ t| ≤ c)
    {A : Set Ω} (hA : MeasurableSet A) :
    totalVariation Ω (φ ∘ f) A ≤ K * ∫⁻ x in A, ‖derivDensity Ω f x‖ₑ ∂(Opens.leb Ω) +
      ENNReal.ofReal (gaussGreenConst E * c) *
        μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' (A ∩ approxDiscSetIn Ω f)) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set g := φ ∘ f with hg
  have hgm : Measurable g := hφ.continuous.measurable.comp hf
  have hgBV : MemBV Ω g := hfBV.comp_lipschitz' hf hp hφ h0
  have hgS : IsSBV Ω g := hfS.comp_lipschitz hf hfBV hp hφ h0
  have hSg := hgBV.measurableSet_approxDiscSetIn
  rw [hgBV.totalVariation_eq_add_add, hgS.2, VectorMeasure.variation_zero, add_zero, add_apply]
  gcongr ?_ + ?_
  · -- the absolutely continuous part
    rw [withDensity_apply _ hA, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (derivDensity_comp_ae hf hfBV hp hφ h0)] with x hx
    rw [hx, eNorm_smul]
    gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (norm_deriv_le_of_lipschitz hφ)
  · -- the jump part
    -- `φ ∘ f` takes values in an interval of length `c`
    have hbdd : BddBelow (range φ) := ⟨φ 0 - c, by
      rintro _ ⟨y, rfl⟩; linarith [(abs_le.1 (hc y 0)).1]⟩
    set a := ⨅ y, φ y
    have hga : ∀ y, a ≤ g y := fun y ↦ ciInf_le hbdd (f y)
    have hgb : ∀ y, g y ≤ a + c := fun y ↦ by
      have : φ (f y) - c ≤ a := le_ciInf fun z ↦ by linarith [(abs_le.1 (hc (f y) z)).2]
      simp only [hg, Function.comp_apply]; linarith
    have hgM : ∀ y, |g y| ≤ |a| + |c| := fun y ↦ by
      have h1 := hga y; have h2 := hgb y
      rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases c <;> linarith
    set B : Set E := Subtype.val '' (A ∩ approxDiscSetIn Ω g)
    have hBm : MeasurableSet B := Ω.isOpen.measurableSet.subtype_image (hA.inter hSg)
    have hW := measurableSet_weakDiscSet hgm
    have hBS : B ⊆ approxDiscSet g := by
      rintro _ ⟨x, hx, rfl⟩
      have := hx.2
      rwa [approxDiscSetIn_eq] at this
    have hBf : B ⊆ Subtype.val '' (A ∩ approxDiscSetIn Ω f) :=
      image_mono (inter_subset_inter_right _ (approxDiscSetIn_comp_subset hf hfBV hp hφ h0))
    have hBΩ : B ∩ weakDiscSet g ⊆ (Ω : Set E) ∩ weakDiscSet g := by
      rintro _ ⟨⟨x, -, rfl⟩, hx⟩; exact ⟨x.2, hx⟩
    have hle : (derivSing Ω g).variation (V := E →L[ℝ] ℝ) ≤ totalVariation Ω g := by
      rw [totalVariation_eq_add]; exact Measure.le_add_left le_rfl
    calc (derivDisc Ω g).variation (V := E →L[ℝ] ℝ) A
        = (derivSing Ω g).variation (V := E →L[ℝ] ℝ) (A ∩ approxDiscSetIn Ω g) := by
          rw [derivDisc, VectorMeasure.variation_restrict hSg, Measure.restrict_apply hA]
      _ ≤ totalVariation Ω g (A ∩ approxDiscSetIn Ω g) := hle _
      _ = varPush Ω g B := by
          rw [varPush, measurableEmbedding_val.map_apply,
            Subtype.val_injective.preimage_image]
      _ ≤ varPush Ω g (B ∩ weakDiscSet g) + varPush Ω g (B \ weakDiscSet g) :=
          measure_le_inter_add_sdiff _ _ _
      _ = varPush Ω g (B ∩ weakDiscSet g) := by
          rw [measure_mono_null (sdiff_subset_sdiff_left hBS)
            (hgBV.varPush_approxDiscSet_diff hgm hp), add_zero]
      _ = ENNReal.ofReal (gaussGreenConst E) * ∫⁻ x in B ∩ weakDiscSet g,
            ((apLimsup g x - apLiminf g x).toNNReal : ℝ≥0∞)
            ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
          rw [← Measure.restrict_apply_univ,
            hgBV.varPush_restrict_weakDiscSet hgm hp (hBm.inter hW) hBΩ,
            withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            lintegral_smul_measure, smul_eq_mul]
      _ ≤ ENNReal.ofReal (gaussGreenConst E) * ∫⁻ _ in B ∩ weakDiscSet g, ENNReal.ofReal c
            ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
          gcongr with x
          refine ENNReal.ofReal_le_ofReal ?_
          linarith [apLimsup_le_of_forall_le hgM x hgb, le_apLiminf_of_forall_le hgM x hga]
      _ ≤ ENNReal.ofReal (gaussGreenConst E * c) *
            μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' (A ∩ approxDiscSetIn Ω f)) := by
          rw [setLIntegral_const, ← mul_assoc,
            ← ENNReal.ofReal_mul gaussGreenConst_pos.le]
          gcongr
          exact inter_subset_left.trans hBf

/-- **Lower bound for `|D(φ ∘ f)|`** on jump points where `φ` jumps from `0` to `1`. -/
theorem MemBV.le_totalVariation_comp {M : ℝ} (hM : ∀ x, |f x| ≤ M) {s t : ℝ} (hmono : Monotone φ)
    (hφs : φ s = 0) (hφt : φ t = 1) {A : Set Ω} (hA : MeasurableSet A)
    (hAS : ∀ x ∈ A, apLiminf f x < s ∧ t < apLimsup f x) :
    ENNReal.ofReal (gaussGreenConst E) * μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' A) ≤
      totalVariation Ω (φ ∘ f) A := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set g := φ ∘ f with hg
  have hgm : Measurable g := hφ.continuous.measurable.comp hf
  have hgBV : MemBV Ω g := hfBV.comp_lipschitz' hf hp hφ h0
  have hgM : ∀ y, |g y| ≤ |φ 0| + K * M := fun y ↦ by
    have h1 := hφ.dist_le_mul (f y) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have h2 : (K : ℝ) * |f y| ≤ K * M := mul_le_mul_of_nonneg_left (hM y) K.coe_nonneg
    have h3 := abs_add_le (φ (f y) - φ 0) (φ 0)
    rw [sub_add_cancel] at h3
    simp only [hg, Function.comp_apply]
    linarith
  -- on `A`, `(φ ∘ f)⁻ ≤ 0` and `(φ ∘ f)⁺ ≥ 1`
  have hjump : ∀ x ∈ A, apLiminf g x ≤ 0 ∧ 1 ≤ apLimsup g x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hAS x hx
    constructor
    · refine Real.sSup_nonpos fun r hr ↦ ?_
      by_contra hr0
      push Not at hr0
      have hd : HasDensity 1 {y : E | s < f y} (x : E) := by
        have h := hr.2
        rw [hasDensity_iff_ratioD] at h ⊢
        refine tendsto_ratioD_mono_one (goodFam_closedBall _) (fun y hy ↦ ?_) h
        by_contra hys
        have := hmono (not_lt.1 hys)
        simp only [mem_ofPred_eq, hg, Function.comp_apply] at hy
        linarith
      exact absurd (le_csSup (levelAlpha_bounds (x := (x : E)) hM dense_univ).2
        ⟨mem_univ s, hd⟩) (not_le.2 h1)
    · refine le_csInf (levelBeta_bounds (x := (x : E)) hgM dense_univ).1 fun r hr ↦ ?_
      by_contra hr1
      push Not at hr1
      have hd : HasDensity 0 {y : E | t < f y} (x : E) := by
        have h := hr.2
        rw [hasDensity_iff_ratioD] at h ⊢
        refine tendsto_ratioD_mono_zero (goodFam_closedBall _) (fun y hy ↦ ?_) h
        have := hmono (le_of_lt hy)
        simp only [mem_ofPred_eq, hg, Function.comp_apply]
        linarith
      exact absurd (csInf_le (levelBeta_bounds (x := (x : E)) hM dense_univ).2
        ⟨mem_univ t, hd⟩) (not_le.2 h2)
  set B : Set E := Subtype.val '' A
  have hBm : MeasurableSet B := Ω.isOpen.measurableSet.subtype_image hA
  have hBW : B ⊆ (Ω : Set E) ∩ weakDiscSet g := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    by_contra hxW
    have := apLimsup_eq_apLiminf_of_notMem hgm hxW
    linarith [hjump x hx]
  calc ENNReal.ofReal (gaussGreenConst E) * μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] B
      = ENNReal.ofReal (gaussGreenConst E) *
          ∫⁻ _ in B, 1 ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by rw [setLIntegral_one]
    _ ≤ ENNReal.ofReal (gaussGreenConst E) * ∫⁻ x in B,
          ((apLimsup g x - apLiminf g x).toNNReal : ℝ≥0∞)
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
        gcongr _ * ?_
        refine setLIntegral_mono
          ((measurable_apLimsup hgm).sub (measurable_apLiminf hgm)).real_toNNReal.coe_nnreal_ennreal
          ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [hjump x hx]
    _ = varPush Ω g B := by
        rw [← Measure.restrict_apply_univ, hgBV.varPush_restrict_weakDiscSet hgm hp hBm hBW,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          lintegral_smul_measure, smul_eq_mul]
    _ = totalVariation Ω g A := by
        rw [varPush, measurableEmbedding_val.map_apply, Subtype.val_injective.preimage_image]

end Chain

end BV
