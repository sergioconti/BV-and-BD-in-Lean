/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Decomposition.DerivDifferentiation
import BV.Slicing

/-!
# The absolutely continuous part of the slices

For `f ∈ BV(Ω)` the density of the absolutely continuous part of `Df^y` is `∇f(Φ(y, t)) v`, for a.e.
`y` and a.e. `t`.

## Main declarations

* `MemBV.exists_null_set_polarExt`: outside of a Lebesgue null set `Df` is `∇f dx`.
* `MemBV.ae_slice_absolutelyContinuous`: the same for the slices, with the slices of the null set.
* `MemBV.ae_derivDensity_slice`: `∇(f^y)(t) = ∇f(Φ(y, t)) v`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- `Df = ∇f dx` outside of a Lebesgue null set. -/
theorem MemBV.exists_null_set_polarExt {f : E → ℝ} (hf : MemBV Ω f) :
    ∃ N : Set E, MeasurableSet N ∧ volume N = 0 ∧ ∀ (v : E) {B : Set E}, MeasurableSet B →
      ∫ z in B \ N, polarExt Ω f z v ∂(varPush Ω f) = ∫ z in B, derivDensityExt Ω f z v := by
  obtain ⟨N', hN', hN0, hNs⟩ := exists_null_set_derivSing (Ω := Ω) f
  have hemb := measurableEmbedding_val (Ω := Ω)
  have hN : MeasurableSet (Subtype.val '' N') := hemb.measurableSet_image.2 hN'
  have hNv : volume (Subtype.val '' N') = 0 := by
    rw [← hemb.comap_apply]; exact hN0
  refine ⟨Subtype.val '' N', hN, hNv, fun v {B} hB ↦ ?_⟩
  set C := B \ Subtype.val '' N' with hC
  have hCm : MeasurableSet C := hB.diff hN
  have hA : MeasurableSet (Subtype.val ⁻¹' C : Set Ω) := measurable_subtype_coe hCm
  rw [← hf.lineDerivMeasure_preimage v hCm, ← derivMeasure_apply_apply,
    derivMeasure_eq_derivAbs_add_derivSing, add_apply, add_apply]
  have h1 : (derivSing Ω f (Subtype.val ⁻¹' C) : E →L[ℝ] ℝ) = 0 := by
    have h2 : (Subtype.val ⁻¹' C : Set Ω) ⊆ N'ᶜ := fun x hx h ↦ hx.2 ⟨x, h, rfl⟩
    exact (VectorMeasure.variation_apply_eq_zero (V := E →L[ℝ] ℝ) hN'.compl).1 hNs _ h2 hA
  have hint := integrable_derivDensity (Ω := Ω) f
  rw [h1, zero_apply, add_zero, derivAbs, withDensityᵥ_apply hint hA,
    ContinuousLinearMap.integral_apply hint.integrableOn v]
  have h3 : ∫ x in (Subtype.val ⁻¹' C : Set Ω), derivDensity Ω f x v ∂(Opens.leb Ω) =
      ∫ x in C ∩ (Ω : Set E), derivDensityExt Ω f x v := by
    rw [← integral_indicator hA]
    have h4 : ∀ x : Ω, (Subtype.val ⁻¹' C : Set Ω).indicator (fun x ↦ derivDensity Ω f x v) x =
        C.indicator (fun y ↦ derivDensityExt Ω f y v) (x : E) := fun x ↦ by
      by_cases hx : (x : E) ∈ C
      · simp [Set.indicator, hx, derivDensityExt_of_mem f x.2]
      · simp [Set.indicator, hx]
    simp_rw [h4]
    refine (integral_subtype_comap Ω.isOpen.measurableSet
      (C.indicator fun y ↦ derivDensityExt Ω f y v)).trans ?_
    rw [setIntegral_indicator hCm, inter_comm]
  rw [h3, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hCm inter_subset_left fun x hx ↦ by
    rw [derivDensityExt_of_notMem f fun h ↦ hx.2 ⟨hx.1, h⟩]; rfl]
  refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [sdiff_eq_empty.2 sdiff_subset]; exact measure_empty
  · refine measure_mono_null (fun x hx ↦ ?_) hNv
    by_contra h
    exact hx.2 ⟨hx.1, h⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [SigmaFinite (volume : Measure W)] {Φ : (W × ℝ) ≃L[ℝ] E}
  (hΦ : MeasurePreserving Φ (volume : Measure (W × ℝ)) volume) {f : E → ℝ}

include hΦ

/-- Outside of the slices of a null set, `Df^y` has the density `∇f v`. -/
theorem MemBV.ae_slice_absolutelyContinuous (hf : Measurable f) (hfBV : MemBV Ω f) {N : Set E}
    (hN : MeasurableSet N) (hNv : ∀ {B : Set E}, MeasurableSet B →
      ∫ z in B \ N, polarExt Ω f z (sliceDir Φ) ∂(varPush Ω f) =
        ∫ z in B, derivDensityExt Ω f z (sliceDir Φ)) :
    ∀ᵐ y : W, ∀ {S : Set ℝ}, MeasurableSet S →
      ∫ t in S \ {t | Φ (y, t) ∈ N}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) =
        ∫ t in S, derivDensityExt Ω f (Φ (y, t)) (sliceDir Φ) := by
  set v := sliceDir Φ with hv
  set h : E → ℝ := fun z ↦ derivDensityExt Ω f z v with hh
  have hhi : Integrable h := (integrable_derivDensityExt f).apply_continuousLinearMap v
  -- equality for a fixed set `S`
  have key : ∀ {S : Set ℝ}, MeasurableSet S → ∀ᵐ y : W,
      ∫ t in S \ {t | Φ (y, t) ∈ N}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) =
        ∫ t in S, h (Φ (y, t)) := by
    intro S hS
    -- the set with base `A`
    set cyl : Set W → Set E := fun A ↦ {x | Φ.symm x ∈ A ×ˢ S} with hcyl
    have hcm : ∀ {A : Set W}, MeasurableSet A → MeasurableSet (cyl A) := fun hA ↦
      Φ.symm.continuous.measurable (hA.prod hS)
    have hcyl_mem : ∀ (A : Set W) (y : W) (t : ℝ), Φ (y, t) ∈ cyl A ↔ y ∈ A ∧ t ∈ S :=
      fun A y t ↦ by simp [hcyl]
    have e1 : ∀ (A : Set W) (y : W), ∫ t in {t | Φ (y, t) ∈ cyl A \ N},
        sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) = A.indicator (fun y ↦
          ∫ t in S \ {t | Φ (y, t) ∈ N}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y)) y := by
      intro A y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        congr 2
        ext t
        change (Φ (y, t) ∈ cyl A ∧ _) ↔ _
        rw [hcyl_mem]
        exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hy, h.1⟩, h.2⟩⟩
      · rw [indicator_of_notMem hy]
        have : {t | Φ (y, t) ∈ cyl A \ N} = ∅ := eq_empty_iff_forall_notMem.2 fun t ht ↦
          hy ((hcyl_mem A y t).1 ht.1).1
        rw [this]; simp
    have e2 : ∀ (A : Set W) (y : W), ∫ t, (cyl A).indicator h (Φ (y, t)) =
        A.indicator (fun y ↦ ∫ t in S, h (Φ (y, t))) y := by
      intro A y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy, ← integral_indicator hS]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        by_cases ht : t ∈ S
        · beta_reduce
          rw [indicator_of_mem ((hcyl_mem A y t).2 ⟨hy, ht⟩), indicator_of_mem ht]
        · beta_reduce
          rw [indicator_of_notMem fun h' ↦ ht ((hcyl_mem A y t).1 h').2, indicator_of_notMem ht]
      · rw [indicator_of_notMem hy]
        refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).trans (integral_zero ℝ ℝ)
        exact indicator_of_notMem (fun h' ↦ hy ((hcyl_mem A y t).1 h').1) _
    have hi1 := (hfBV.integral_slice_deriv hΦ hf ((hcm MeasurableSet.univ).diff hN)).1
    have hi2 := integrable_integral_slice hΦ (hhi.indicator (hcm MeasurableSet.univ))
    simp only [e1, e2, indicator_univ] at hi1 hi2
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ ↦ hi1.integrableOn)
      (fun _ _ _ ↦ hi2.integrableOn) fun A hA _ ↦ ?_
    have h1 := (hfBV.integral_slice_deriv hΦ hf ((hcm hA).diff hN)).2
    have h2 := integral_slice hΦ (hhi.indicator (hcm hA))
    simp only [e1, e2] at h1 h2
    rw [integral_indicator hA] at h1 h2
    rw [h1, h2, hNv (hcm hA), integral_indicator (hcm hA)]
  -- countably many intervals
  have hcount : (⋃ a : ℚ, {Iio (a : ℝ)} : Set (Set ℝ)).Countable :=
    countable_iUnion fun _ ↦ countable_singleton _
  have hall := (ae_ball_iff hcount).2 fun S hS ↦ key (S := S) (by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hS
    rw [mem_singleton_iff.1 ha]; exact measurableSet_Iio)
  filter_upwards [hall, key MeasurableSet.univ, ae_integrable_slice hΦ hhi,
    hfBV.ae_memBV_slice hΦ hf] with y hy hyu hhy hyBV S hS
  have hNy := measurableSet_slicePreimage (Φ := Φ) hN y
  have hσ : Integrable (sliceSign Ω Φ f y)
      ((sliceVar Ω Φ f y).restrict {t | Φ (y, t) ∈ N}ᶜ) := hyBV.integrable_sliceSign.integrableOn
  have hrestr : ∀ {S : Set ℝ}, MeasurableSet S →
      ((sliceVar Ω Φ f y).restrict {t | Φ (y, t) ∈ N}ᶜ).withDensityᵥ (sliceSign Ω Φ f y) S =
        ∫ t in S \ {t | Φ (y, t) ∈ N}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) := fun hS ↦ by
    rw [withDensityᵥ_apply hσ hS, Measure.restrict_restrict hS]; rfl
  have hext : ((sliceVar Ω Φ f y).restrict {t | Φ (y, t) ∈ N}ᶜ).withDensityᵥ (sliceSign Ω Φ f y) =
      (volume : Measure ℝ).withDensityᵥ (slice Φ h y) := by
    refine VectorMeasure.ext_of_generateFrom _ (fun S hS ↦ ?_)
      ((BorelSpace.measurable_eq (α := ℝ)).trans Real.borel_eq_generateFrom_Iio_rat)
      Real.isPiSystem_Iio_rat ?_
    · have hSm : MeasurableSet S := by
        obtain ⟨a, ha⟩ := mem_iUnion.1 hS
        rw [mem_singleton_iff.1 ha]; exact measurableSet_Iio
      rw [hrestr hSm, withDensityᵥ_apply hhy hSm]
      exact hy S hS
    · rw [hrestr MeasurableSet.univ, withDensityᵥ_apply hhy MeasurableSet.univ]
      exact hyu
  rw [← hrestr hS, hext, withDensityᵥ_apply hhy hS]
  rfl

/-- **The absolutely continuous part of the slices**: `∇(f^y)(t) = ∇f(Φ(y, t)) v`. -/
theorem MemBV.ae_derivDensity_slice (hf : Measurable f) (hfBV : MemBV Ω f) :
    ∀ᵐ y : W, ∀ᵐ t : ℝ, derivDensityExt (sliceOpens Φ Ω y) (slice Φ f y) t 1 =
      derivDensityExt Ω f (Φ (y, t)) (sliceDir Φ) := by
  obtain ⟨N, hN, hN0, hNv⟩ := hfBV.exists_null_set_polarExt
  filter_upwards [hfBV.ae_slice_absolutelyContinuous hΦ hf hN (hNv _), hfBV.ae_memBV_slice hΦ hf,
    ae_slice_of_ae hΦ (measure_eq_zero_iff_ae_notMem.1 hN0), ae_integrable_slice hΦ
      ((integrable_derivDensityExt (Ω := Ω) f).apply_continuousLinearMap (sliceDir Φ))]
    with y hy hyBV hyN hyi
  obtain ⟨N', hN', hN0', hNv'⟩ := hyBV.exists_null_set_polarExt
  have hNm := measurableSet_slicePreimage (Φ := Φ) hN y
  have hNy : volume {t | Φ (y, t) ∈ N} = 0 := measure_eq_zero_iff_ae_notMem.2 hyN
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (f := fun t ↦ derivDensityExt (sliceOpens Φ Ω y) (slice Φ f y) t 1)
    (g := fun t ↦ derivDensityExt Ω f (Φ (y, t)) (sliceDir Φ))
    (fun _ _ _ ↦ ((integrable_derivDensityExt _).apply_continuousLinearMap 1).integrableOn)
    (fun _ _ _ ↦ hyi.integrableOn) fun S hS _ ↦ ?_
  set M : Set ℝ := {t | Φ (y, t) ∈ N} ∪ N' with hM
  have hM0 : volume M = 0 := measure_union_null hNy hN0'
  have hMm : MeasurableSet M := hNm.union hN'
  have hrem : ∀ g : ℝ → ℝ, ∫ t in S, g t = ∫ t in S \ M, g t := fun g ↦
    setIntegral_congr_set (ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ by
      by_contra h
      exact hx.2 ⟨hx.1, h⟩) hM0, by rw [sdiff_eq_empty.2 sdiff_subset]; exact measure_empty⟩)
  rw [hrem, hrem, ← hNv' 1 (hS.diff hMm), ← hy (hS.diff hMm)]
  have e1 : (S \ M) \ N' = S \ M := by
    ext t; simp only [hM, Set.mem_sdiff, mem_union]; tauto
  have e2 : (S \ M) \ {t | Φ (y, t) ∈ N} = S \ M := by
    ext t; simp only [hM, Set.mem_sdiff, mem_union]; tauto
  rw [e1, e2]
  rfl

end BV
