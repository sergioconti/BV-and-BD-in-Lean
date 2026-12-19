/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Slicing.Basic
import BV.Space.CompactnessBV

/-!
# The variation of the slices is controlled by `|D_v f|`

For `f ∈ BV(Ω)` the mollifications satisfy `∂_v (ρ ⋆ f) = ρ ⋆ D_v f`, so that
`∫ |∂_v (ρ ⋆ f)| ≤ |D_v f|(Ω)` on compact subsets. By Fubini, lower semicontinuity on the line and
Fatou's lemma, `∫ V(f^y, Ω^y) dy ≤ |D_v f|(Ω)`; in order to avoid measurability problems this is
stated with a measurable majorant of `y ↦ V(f^y, Ω^y)`.

## Main declarations

* `MemBV.fderiv_mollifyFun_apply`: `∂_v (ρ ⋆ f) = ρ ⋆ D_v f`.
* `MemBV.lintegral_fderiv_mollifyFun_le`.
* `MemBV.exists_majorant_variation_slice`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal Convolution
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- `∂_v (ρ ⋆ f) (x) = ∫ ρ(x - z) ν_f(z) v d|Df|(z)`, if `ρ(x - ·)` is supported in `Ω`. -/
theorem MemBV.fderiv_mollifyFun_apply {f : E → ℝ} (hf : MemBV Ω f) (ρ : ContDiffBump (0 : E))
    {x : E} (hx : closedBall x ρ.rOut ⊆ Ω) (v : E) :
    fderiv ℝ (mollifyFun ρ volume ((Ω : Set E).indicator f)) x v =
      ∫ z, ρ.normed volume (x - z) * polarExt Ω f z v ∂(varPush Ω f) := by
  set F := (Ω : Set E).indicator f with hF
  have hFi : Integrable F := (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1
  set η : E → ℝ := ρ.normed volume with hη
  have hηs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η := ρ.contDiff_normed
  have hηc : HasCompactSupport η := ρ.hasCompactSupport_normed
  have hηt : tsupport η = closedBall 0 ρ.rOut := ρ.tsupport_normed_eq
  -- the test function `ρ(x - ·)`
  have ht : tsupport (fun z ↦ η (x - z)) ⊆ closedBall x ρ.rOut := fun z hz ↦ by
    have h1 := tsupport_comp_subset_preimage (g := η) (f := fun z ↦ x - z) (by fun_prop) hz
    rw [hηt, mem_preimage, mem_closedBall_zero_iff] at h1
    rwa [mem_closedBall, dist_comm, dist_eq_norm]
  let ψ : 𝓓(Ω, ℝ) := ⟨fun z ↦ η (x - z), hηs.comp (contDiff_const.sub contDiff_id),
    (isCompact_closedBall x ρ.rOut).of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hx⟩
  have hψ : ∀ z, ψ z = η (x - z) := fun _ ↦ rfl
  have hψd : ∀ z, lineDeriv ℝ ψ z v = -(fderiv ℝ η (x - z) v) := fun z ↦ by
    have hd : HasFDerivAt (fun z ↦ η (x - z))
        ((fderiv ℝ η (x - z)).comp (-ContinuousLinearMap.id ℝ E)) z :=
      ((hηs.differentiable (by simp)) (x - z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_sub x)
    rw [show (⇑ψ : E → ℝ) = fun z ↦ η (x - z) from rfl,
      (hd.hasLineDerivAt v).lineDeriv]
    simp
  have h1 := hf.integral_mul_lineDeriv_eq_polar ψ v
  have h2 : ∫ z : Ω, ψ z * polarDensity Ω f z v ∂(totalVariation Ω f) =
      ∫ z, η (x - z) * polarExt Ω f z v ∂(varPush Ω f) := by
    unfold varPush
    rw [measurableEmbedding_val.integral_map]
    simp only [polarExt_coe, hψ]
  rw [← h2, ← neg_neg (∫ z : Ω, _ ∂_), ← h1]
  -- the derivative of the convolution
  have h3 := (hηc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hηs.of_le (by simp)) hFi.locallyIntegrable x).fderiv
  have h4 : mollifyFun ρ volume F = η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F := rfl
  rw [h4, h3]
  have hcd : Continuous (fderiv ℝ η) := hηs.continuous_fderiv (by simp)
  have hex := (hηc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E) hcd
    hFi.locallyIntegrable x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex v]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun t ↦ fderiv ℝ η t v * F (x - t)) volume x,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  beta_reduce
  rw [hψd, sub_sub_cancel]
  by_cases hz : z ∈ (Ω : Set E)
  · rw [hF, indicator_of_mem hz]; ring
  · have h5 : fderiv ℝ η (x - z) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h ↦ hz (hx ?_)
      have h6 := tsupport_fderiv_subset ℝ h
      rw [hηt, mem_closedBall_zero_iff] at h6
      rwa [mem_closedBall, dist_comm, dist_eq_norm]
    rw [h5]; simp

/-- `∫_S |∂_v (ρ ⋆ f)| ≤ |D_v f|(Ω)`. -/
theorem MemBV.lintegral_fderiv_mollifyFun_le {f : E → ℝ} (hf : MemBV Ω f)
    (ρ : ContDiffBump (0 : E)) {S : Set E} (hS : MeasurableSet S)
    (hSΩ : ∀ x ∈ S, closedBall x ρ.rOut ⊆ Ω) (v : E) :
    ∫⁻ x in S, ‖fderiv ℝ (mollifyFun ρ volume ((Ω : Set E).indicator f)) x v‖ₑ ≤
      ∫⁻ z, ‖polarExt Ω f z v‖ₑ ∂(varPush Ω f) := by
  set η : E → ℝ := ρ.normed volume with hη
  have hηc : Continuous η := ρ.continuous_normed
  have hp : Measurable fun z ↦ polarExt Ω f z v :=
    hf.measurable_polarExt.apply_continuousLinearMap v
  have h1 : ∀ x ∈ S, ‖fderiv ℝ (mollifyFun ρ volume ((Ω : Set E).indicator f)) x v‖ₑ ≤
      ∫⁻ z, ‖η (x - z)‖ₑ * ‖polarExt Ω f z v‖ₑ ∂(varPush Ω f) := fun x hx ↦ by
    rw [hf.fderiv_mollifyFun_apply ρ (hSΩ x hx) v]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    exact lintegral_congr fun z ↦ eNorm_mul _ _
  have hm : Measurable (Function.uncurry fun x z ↦ ‖η (x - z)‖ₑ * ‖polarExt Ω f z v‖ₑ) :=
    ((hηc.measurable.comp (measurable_fst.sub measurable_snd)).eNorm).mul
      (hp.comp measurable_snd).eNorm
  have hη1 : ∀ z, ∫⁻ x, ‖η (x - z)‖ₑ = 1 := fun z ↦ by
    rw [lintegral_sub_right_eq_self (fun x ↦ ‖η x‖ₑ) z,
      ← ofReal_integral_norm_eq_lintegral_eNorm ρ.integrable_normed]
    have : ∫ x, ‖η x‖ = 1 := by
      rw [← ρ.integral_normed (μ := volume)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_of_nonneg (ρ.nonneg_normed x))
    rw [this, ENNReal.ofReal_one]
  calc _ ≤ ∫⁻ x in S, ∫⁻ z, ‖η (x - z)‖ₑ * ‖polarExt Ω f z v‖ₑ ∂(varPush Ω f) :=
        setLIntegral_mono' hS h1
    _ ≤ ∫⁻ x, ∫⁻ z, ‖η (x - z)‖ₑ * ‖polarExt Ω f z v‖ₑ ∂(varPush Ω f) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, (∫⁻ x, ‖η (x - z)‖ₑ * ‖polarExt Ω f z v‖ₑ) ∂(varPush Ω f) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun z ↦ ?_
        have h2 : Measurable fun x ↦ ‖η (x - z)‖ₑ :=
          (hηc.measurable.comp (measurable_id.sub_const z)).eNorm
        rw [lintegral_mul_const _ h2, hη1, one_mul]

/-- Mollifications which converge fast in `L¹`. -/
theorem exists_mollifiers {f : E → ℝ} (hf : IntegrableOn f Ω) :
    ∃ ρ : ℕ → ContDiffBump (0 : E), (∀ k, ∀ x ∈ exhaust Ω k, closedBall x (ρ k).rOut ⊆ Ω) ∧
      ∀ k, ∫⁻ x, ‖mollifyFun (ρ k) volume ((Ω : Set E).indicator f) x -
        (Ω : Set E).indicator f x‖ₑ ≤ ENNReal.ofReal ((1 / 2) ^ k) := by
  have hFi : Integrable ((Ω : Set E).indicator f) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf
  have key : ∀ k : ℕ, ∃ ρ : ContDiffBump (0 : E),
      (∀ x ∈ exhaust Ω k, closedBall x ρ.rOut ⊆ Ω) ∧
      ∫⁻ x, ‖mollifyFun ρ volume ((Ω : Set E).indicator f) x -
        (Ω : Set E).indicator f x‖ₑ ≤ ENNReal.ofReal ((1 / 2) ^ k) := fun k ↦ by
    obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_exhaust (Ω := Ω) k).exists_cthickening_subset_open Ω.isOpen
      (exhaust_subset k)
    obtain ⟨δ', hδ', h⟩ := exists_integral_norm_mollifyFun_sub_le volume hFi
      (show (0 : ℝ) < (1 / 2) ^ k by positivity)
    obtain ⟨ρ, hρ⟩ := exists_bump_rOut_lt (E := E) (lt_min hδ hδ')
    refine ⟨ρ, fun x hx ↦ ?_, ?_⟩
    · refine (closedBall_subset_closedBall (hρ.le.trans (min_le_left _ _))).trans
        ((closedBall_subset_cthickening hx δ).trans hδΩ)
    · refine (ofReal_integral_norm_eq_lintegral_eNorm
        ((integrable_mollifyFun volume ρ hFi).sub hFi)).symm.trans_le ?_
      exact ENNReal.ofReal_le_ofReal (h ρ (hρ.trans_le (min_le_right _ _)))
  choose ρ h1 h2 using key
  exact ⟨ρ, h1, h2⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [SFinite (volume : Measure W)] {Φ : (W × ℝ) ≃L[ℝ] E}

/-- **The variation of the slices**: `∫ V(f^y, Ω^y) dy ≤ |D_v f|(Ω)`, with a measurable majorant. -/
theorem MemBV.exists_majorant_variation_slice
    (hΦ : MeasurePreserving Φ (volume : Measure (W × ℝ)) volume) {f : E → ℝ} (hfm : Measurable f)
    (hf : MemBV Ω f) : ∃ G : W → ℝ≥0∞, Measurable G ∧
      (∀ᵐ y, variation (sliceOpens Φ Ω y) (slice Φ f y) ≤ G y) ∧
      ∫⁻ y, G y ≤ ∫⁻ z, ‖polarExt Ω f z (sliceDir Φ)‖ₑ ∂(varPush Ω f) := by
  set v := sliceDir Φ with hv
  set F := (Ω : Set E).indicator f with hF
  have hFm : Measurable F := hfm.indicator Ω.isOpen.measurableSet
  have hFi : Integrable F := (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1
  obtain ⟨ρ, hρΩ, hρL⟩ := exists_mollifiers hf.1
  set g : ℕ → E → ℝ := fun k ↦ mollifyFun (ρ k) volume F with hg
  have hgs : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k) := fun k ↦ contDiff_mollifyFun _ hFi
  have hgi : ∀ k, Integrable (g k) := fun k ↦ integrable_mollifyFun volume _ hFi
  have hem : ∀ k, MeasurableSet (exhaust Ω k) := fun k ↦
    (isCompact_exhaust k).isClosed.measurableSet
  set D : ℕ → E → ℝ≥0∞ := fun k ↦ (exhaust Ω k).indicator fun x ↦ ‖fderiv ℝ (g k) x v‖ₑ with hD
  have hDm : ∀ k, Measurable (D k) := fun k ↦
    (((hgs k).continuous_fderiv (by simp)).clm_apply continuous_const).measurable.eNorm.indicator
      (hem k)
  set G : ℕ → W → ℝ≥0∞ := fun k y ↦ ∫⁻ t : ℝ, D k (Φ (y, t)) with hG
  have hGm : ∀ k, Measurable (G k) := fun k ↦
    ((hDm k).comp Φ.continuous.measurable).lintegral_prod_right'
  refine ⟨fun y ↦ liminf (fun k ↦ G k y) atTop, Measurable.liminf hGm, ?_, ?_⟩
  · -- a.e. slice of `g k` converges in `L¹`
    have hsum : ∀ᵐ y : W, ∑' k, ∫⁻ t : ℝ, ‖g k (Φ (y, t)) - F (Φ (y, t))‖ₑ < ∞ := by
      have hm : ∀ k, Measurable fun x ↦ ‖g k x - F x‖ₑ := fun k ↦
        ((hgs k).continuous.measurable.sub hFm).eNorm
      have hm' : ∀ k, Measurable fun y : W ↦ ∫⁻ t : ℝ, ‖g k (Φ (y, t)) - F (Φ (y, t))‖ₑ :=
        fun k ↦ ((hm k).comp Φ.continuous.measurable).lintegral_prod_right'
      refine ae_lt_top (Measurable.tsum hm') ?_
      rw [lintegral_tsum fun k ↦ (hm' k).aemeasurable]
      have h1 : ∀ k, ∫⁻ y : W, ∫⁻ t : ℝ, ‖g k (Φ (y, t)) - F (Φ (y, t))‖ₑ ≤
          ENNReal.ofReal ((1 / 2) ^ k) := fun k ↦
        (lintegral_slice hΦ (hm k)).trans_le (hρL k)
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h1)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    filter_upwards [hsum, ae_integrable_slice hΦ hFi, ae_all_iff.2 fun k ↦
      ae_integrable_slice hΦ (hgi k)] with y hy hFy hgy
    have hlim : Tendsto (fun k ↦ ∫ t : ℝ, ‖slice Φ (g k) y t - slice Φ F y t‖) atTop (𝓝 0) := by
      have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      refine h2.congr fun k ↦ ?_
      exact (integral_norm_eq_lintegral_eNorm ((hgy k).sub hFy).aestronglyMeasurable).symm
    refine variation_le_iff.2 fun φ hφ ↦ ?_
    obtain ⟨B, hB⟩ := (divCLM φ).hasCompactSupport.exists_bound_of_continuous (divCLM φ).continuous
    have hmul : ∀ {u : ℝ → ℝ}, Integrable u → Integrable fun t ↦ u t * divCLM φ t := fun hu ↦
      hu.mul_bdd (c := B) (divCLM φ).continuous.aestronglyMeasurable (ae_of_all _ hB)
    have e1 : ∫ t, slice Φ f y t * divCLM φ t = ∫ t, slice Φ F y t * divCLM φ t := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : Φ (y, t) ∈ (Ω : Set E)
      · simp [hF, ht]
      · have : divCLM φ t = 0 := (divCLM φ).zero_on_compl ht
        simp [this]
    have e2 : Tendsto (fun k ↦ ∫ t, slice Φ (g k) y t * divCLM φ t) atTop
        (𝓝 (∫ t, slice Φ F y t * divCLM φ t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using hlim.mul_const B)
      rw [← integral_sub (hmul (hgy k)) (hmul hFy), ← integral_mul_const]
      refine norm_integral_le_of_norm_le (((hgy k).sub hFy).norm.mul_const B)
        (ae_of_all _ fun t ↦ ?_)
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)
    -- the support of `φ` is in the exhaustion
    have hKc : IsCompact ((fun t : ℝ ↦ Φ (y, t)) '' tsupport φ) :=
      φ.hasCompactSupport.isCompact.image (continuous_line y)
    obtain ⟨N, hN⟩ := exists_subset_exhaust (Ω := Ω) hKc (by
      rintro _ ⟨t, ht, rfl⟩; exact φ.tsupport_subset ht)
    rw [e1]
    have e3 := (ENNReal.continuous_ofReal.tendsto _).comp e2
    rw [← e3.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hgk : ContDiff ℝ 1 (slice Φ (g k) y) := contDiff_slice ((hgs k).of_le (by simp)) y
    have e4 : ∫ t, slice Φ (g k) y t * divCLM φ t = -∫ t, deriv (slice Φ (g k) y) t * φ t := by
      rw [← integral_mul_deriv_testFunction hgk φ]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp only [divCLM_real])
    simp only [Function.comp_apply]
    rw [e4, ← integral_neg]
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    rw [← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
    rw [eNorm_neg, eNorm_mul]
    by_cases ht : t ∈ tsupport φ
    · have hmem : Φ (y, t) ∈ exhaust Ω k := exhaust_mono hk (hN ⟨t, ht, rfl⟩)
      simp only [hD]
      rw [indicator_of_mem hmem, (deriv_slice ((hgs k).differentiable (by simp) _)).deriv]
      refine mul_le_of_le_one_right bot_le ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (hφ t)
    · rw [image_eq_zero_of_notMem_tsupport ht, eNorm_zero, mul_zero]; exact bot_le
  · refine (lintegral_liminf_le hGm).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)).trans
      (le_of_eq (liminf_const (f := atTop) _))
    rw [hG]
    beta_reduce
    rw [lintegral_slice hΦ (hDm k), hD, lintegral_indicator (hem k)]
    exact hf.lintegral_fderiv_mollifyFun_le (ρ k) (hem k) (hρΩ k) v

end BV
