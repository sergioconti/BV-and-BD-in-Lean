/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.ForMathlib.LipschitzChangeVar
import BV.Inequalities.LipschitzBV
import BV.Inequalities.SmoothVariationOn
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Invariance of `BV` under bi-Lipschitz maps

Let `R : E → E` be `L`-Lipschitz with `L'`-Lipschitz inverse `S`. If `f ∈ BV(Ω)` then
`f ∘ R ∈ BV(R⁻¹ Ω)` and `V(f ∘ R, R⁻¹ Ω) ≤ L L'ⁿ V(f, Ω)`.

## Main declarations

* `MemBV.comp_biLipschitz`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω W : Opens E}

namespace BV

/-- The variation of a Lipschitz function on an open set is at most the integral of its gradient. -/
theorem _root_.LipschitzWith.variation_le_lintegral {G : E → ℝ} {L : ℝ≥0}
    (hG : LipschitzWith L G) (U : Opens E) : variation U G ≤ ∫⁻ x in U, ‖fderiv ℝ G x‖ₑ := by
  refine variation_le_lintegral_enorm_of_hasWeakLineDeriv
    (hG.continuous.locallyIntegrable.locallyIntegrableOn _) fun v ↦ ?_
  exact (hG.hasWeakLineDeriv v).mono le_top

variable {R S : E → E} {L L' : ℝ≥0} (hR : LipschitzWith L R) (hS : LipschitzWith L' S)
  (hSR : ∀ y, S (R y) = y) (hRS : ∀ y, R (S y) = y) (hW : ∀ y, y ∈ W ↔ R y ∈ Ω)

include hR hS hSR hW in
/-- Change of variables for bi-Lipschitz maps. -/
theorem lintegral_comp_biLipschitz_le {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y in (W : Set E), h (R y) ≤ (L' : ℝ≥0∞) ^ Module.finrank ℝ E *
      ∫⁻ z in (Ω : Set E), h z :=
  lintegral_comp_le_of_leftInverse W.isOpen.measurableSet Ω.isOpen.measurableSet
    hR.continuous.measurable (hS.lipschitzOnWith) (fun y _ ↦ hSR y)
    (by rintro _ ⟨y, hy, rfl⟩; exact (hW y).1 hy) hh

include hR hS hSR hRS hW

theorem variation_comp_biLipschitz_le_of_contDiffOn {g : E → ℝ}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g Ω) :
    variation W (g ∘ R) ≤ L * (L' : ℝ≥0∞) ^ Module.finrank ℝ E *
      ∫⁻ z in (Ω : Set E), ‖fderiv ℝ g z‖ₑ := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  -- a cutoff equal to one near `R (supp Φ)`
  have hK : IsCompact (R '' tsupport Φ) := Φ.hasCompactSupport.isCompact.image hR.continuous
  have hKΩ : R '' tsupport Φ ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩; exact (hW y).1 (Φ.tsupport_subset hy)
  obtain ⟨K', hK', hKK', hK'Ω⟩ := exists_compact_between hK Ω.isOpen hKΩ
  obtain ⟨χ, -, hχ1, hχs⟩ := exists_cutoff (Ω := Ω) hK' Ω.isOpen hK'Ω le_rfl
  have hχg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x ↦ χ x * g x := contDiff_testFunction_mul hg χ
  obtain ⟨C, hC⟩ := hχg.lipschitzWith_of_hasCompactSupport (χ.hasCompactSupport.mul_right) (by simp)
  set G : E → ℝ := (fun x ↦ χ x * g x) ∘ R with hG
  have hGL : LipschitzWith (C * L) G := hC.comp hR
  set U : Opens E := ⟨R ⁻¹' interior K', isOpen_interior.preimage hR.continuous⟩ with hU
  have hUW : (U : Set E) ⊆ W := fun y hy ↦ (hW y).2 (hK'Ω (interior_subset hy))
  have hΦU : tsupport Φ ⊆ U := fun y hy ↦ hKK' ⟨y, hy, rfl⟩
  have hGg : ∀ y ∈ (U : Set E), G y = g (R y) := fun y hy ↦ by
    simp only [hG, Function.comp_apply]
    rw [hχ1 _ (interior_subset hy), one_mul]
  obtain ⟨Φ', hΦ'⟩ := TestFunction.exists_eq_of_tsupport_subset (Ω' := U) Φ hΦU
  have h1 : ∫ y, (g ∘ R) y * divCLM Φ y = ∫ y, G y * divCLM Φ' y := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    beta_reduce
    rw [divCLM_congr hΦ']
    by_cases hy : y ∈ tsupport Φ
    · rw [hGg y (hΦU hy)]; rfl
    · rw [divCLM_eq_zero_of_notMem_tsupport Φ hy, mul_zero, mul_zero]
  rw [h1]
  refine (le_variation (Ω := U) (f := G) Φ' fun y ↦ by rw [hΦ']; exact hΦ y).trans ?_
  refine (hGL.variation_le_lintegral U).trans ?_
  -- the gradient of `g ∘ R`
  have hgrad : ∀ᵐ y, y ∈ (U : Set E) → ‖fderiv ℝ G y‖ₑ ≤ L * ‖fderiv ℝ g (R y)‖ₑ := by
    filter_upwards [hR.ae_differentiableAt (μ := volume)] with y hy hyU
    have hev : G =ᶠ[𝓝 y] g ∘ R := by
      filter_upwards [U.isOpen.mem_nhds hyU] with z hz using hGg z hz
    have hgd : DifferentiableAt ℝ g (R y) :=
      (hg.contDiffAt (Ω.isOpen.mem_nhds ((hW y).1 (hUW hyU)))).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_comp y hgd hy]
    have h2 : ‖(fderiv ℝ g (R y)).comp (fderiv ℝ R y)‖ ≤ L * ‖fderiv ℝ g (R y)‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hR) (norm_nonneg _)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul L.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h2
  calc ∫⁻ y in (U : Set E), ‖fderiv ℝ G y‖ₑ
      ≤ ∫⁻ y in (U : Set E), L * ‖fderiv ℝ g (R y)‖ₑ :=
        setLIntegral_mono_ae' U.isOpen.measurableSet hgrad
    _ ≤ ∫⁻ y in (W : Set E), L * ‖fderiv ℝ g (R y)‖ₑ := lintegral_mono_set hUW
    _ = L * ∫⁻ y in (W : Set E), ‖fderiv ℝ g (R y)‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ L * ((L' : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ z in (Ω : Set E), ‖fderiv ℝ g z‖ₑ) := by
        gcongr
        exact lintegral_comp_biLipschitz_le hR hS hSR hW
          (h := fun z ↦ ‖fderiv ℝ g z‖ₑ) (measurable_fderiv ℝ g).eNorm
    _ = _ := (mul_assoc _ _ _).symm

theorem integrableOn_comp_biLipschitz {f : E → ℝ} (hfm : Measurable f) (hf : IntegrableOn f Ω) :
    IntegrableOn (f ∘ R) W := by
  refine ⟨(hfm.comp hR.continuous.measurable).aestronglyMeasurable, ?_⟩
  refine (lintegral_comp_biLipschitz_le hR hS hSR hW (h := fun z ↦ ‖f z‖ₑ) hfm.eNorm).trans_lt ?_
  exact ENNReal.mul_lt_top (by finiteness) hf.2

/-- **`BV` is invariant under bi-Lipschitz maps**: `V(f ∘ R, R⁻¹ Ω) ≤ L L'ⁿ V(f, Ω)`. -/
theorem MemBV.comp_biLipschitz {f : E → ℝ} (hfm : Measurable f) (hf : MemBV Ω f) :
    MemBV W (f ∘ R) ∧ variation W (f ∘ R) ≤ L * (L' : ℝ≥0∞) ^ Module.finrank ℝ E *
      variation Ω f := by
  have hfi := integrableOn_comp_biLipschitz hR hS hSR hRS hW hfm hf.1
  have hV : variation W (f ∘ R) ≤ L * (L' : ℝ≥0∞) ^ Module.finrank ℝ E * variation Ω f := by
    obtain ⟨g, hgs, hgBV, hgf, hgV⟩ := hf.exists_strict_approx_seq
    -- measurable versions of the approximations
    set G : ℕ → E → ℝ := fun k ↦ (Ω : Set E).indicator (g k) with hG
    have hGm : ∀ k, Measurable (G k) := fun k ↦ by
      classical
      have h := (hgs k).continuousOn.measurable_piecewise (g := fun _ ↦ (0 : ℝ))
        continuousOn_const Ω.isOpen.measurableSet
      have h' : (Ω : Set E).piecewise (g k) (fun _ ↦ (0 : ℝ)) = G k := piecewise_eq_indicator
      rwa [h'] at h
    have hGg : ∀ k, ∀ y ∈ (W : Set E), (G k ∘ R) y = (g k ∘ R) y := fun k y hy ↦
      indicator_of_mem ((hW y).1 hy) _
    have hGi : ∀ k, IntegrableOn (g k ∘ R) W := fun k ↦ by
      refine (integrableOn_comp_biLipschitz hR hS hSR hRS hW (hGm k)
        ((integrable_indicator_iff Ω.isOpen.measurableSet).2 (hgBV k).1).integrableOn).congr_fun
        (hGg k) W.isOpen.measurableSet
    have hlim : Tendsto (fun k ↦ ∫ y in (W : Set E), ‖(g k ∘ R) y - (f ∘ R) y‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (L' : ℝ) ^ Module.finrank ℝ E *
          ∫ x in (Ω : Set E), ‖g k x - f x‖) atTop (𝓝 0) := by
        simpa using hgf.const_mul ((L' : ℝ) ^ Module.finrank ℝ E)
      refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h1
      have h2 := lintegral_comp_biLipschitz_le hR hS hSR hW (h := fun z ↦ ‖G k z - f z‖ₑ)
        ((hGm k).sub hfm).eNorm
      have h3 : ∫⁻ y in (W : Set E), ‖G k (R y) - f (R y)‖ₑ =
          ENNReal.ofReal (∫ y in (W : Set E), ‖(g k ∘ R) y - (f ∘ R) y‖) := by
        refine Eq.trans ?_ (ofReal_integral_norm_eq_lintegral_eNorm ((hGi k).sub hfi)).symm
        refine setLIntegral_congr_fun W.isOpen.measurableSet fun y hy ↦ ?_
        have := hGg k y hy
        simp only [Function.comp_apply] at this
        rw [this]; rfl
      have h4 : ∫⁻ z in (Ω : Set E), ‖G k z - f z‖ₑ =
          ENNReal.ofReal (∫ z in (Ω : Set E), ‖g k z - f z‖) := by
        refine Eq.trans ?_ (ofReal_integral_norm_eq_lintegral_eNorm ((hgBV k).1.sub hf.1)).symm
        refine setLIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
        rw [hG]; simp only [indicator_of_mem hy]; rfl
      rw [h3, h4, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow L'.coe_nonneg,
        ← ENNReal.ofReal_mul (by positivity)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ norm_nonneg _))).1 h2
    have hlow := variation_le_liminf
      (tendsto_integral_mul_testFunction_of_tendsto_integral_norm_sub hfi hGi hlim)
    refine hlow.trans ?_
    have hup : ∀ k, variation W (g k ∘ R) ≤ L * (L' : ℝ≥0∞) ^ Module.finrank ℝ E *
        variation Ω (g k) := fun k ↦
      (variation_comp_biLipschitz_le_of_contDiffOn hR hS hSR hRS hW (hgs k)).trans
        (mul_le_mul_right (lintegral_enorm_fderiv_le_variation_of_contDiffOn (hgs k)) _)
    refine (liminf_le_liminf (Eventually.of_forall hup)).trans (le_of_eq ?_)
    exact (ENNReal.Tendsto.const_mul hgV (Or.inr (by finiteness))).liminf_eq
  exact ⟨⟨hfi, hV.trans_lt (ENNReal.mul_lt_top (by finiteness) hf.2)⟩, hV⟩

end BV
