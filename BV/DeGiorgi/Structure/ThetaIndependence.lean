/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.PerimeterDensity
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The half-space density does not depend on the normal

`halfSpaceDensity ν e` is independent of the direction `e` (with `ν e = 1`) and of the unit
functional `ν` (rotation invariance of Haar measure).

## Main declarations

* `thetaConst E`: the common value.
* `halfSpaceDensity_eq_thetaConst`: `halfSpaceDensity ν e = thetaConst E` for `‖ν‖ = 1`, `ν e = 1`.
-/

open MeasureTheory Set Metric LineDeriv
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-! ### Independence of the direction `e` -/

namespace BV

theorem integral_indicator_lineDeriv_eq_zero {ν : E →L[ℝ] ℝ} {w : E} (hw : ν w = 0) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ y, ({y | 0 < ν y} : Set E).indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y w = 0 := by
  set H : Set E := {y | 0 < ν y} with hH
  have hHm : MeasurableSet H := isOpen_lt continuous_const ν.continuous |>.measurableSet
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  obtain ⟨hg1, hg2⟩ := lineDeriv_continuous_of_contDiff hψ hψc w
  have hint : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      Integrable (fun y ↦ H.indicator (fun _ ↦ (1 : ℝ)) y * g y) := by
    intro g hg hgc
    refine Integrable.bdd_mul (c := 1) (hg.integrable_of_hasCompactSupport hgc)
      ((measurable_const.indicator hHm).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ H <;> simp [hy]
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E)) (B := ContinuousLinearMap.mul ℝ ℝ) (v := w)
    (f := H.indicator (fun _ ↦ (1 : ℝ))) (f' := fun _ ↦ (0 : ℝ)) (g := ψ)
    (g' := fun y ↦ lineDeriv ℝ ψ y w) (by simp)
    (by simpa using hint _ hg1 hg2) (by simpa using hint ψ hψ.continuous hψc)
    (fun x _ ↦ ?_) (fun x _ ↦ (hd x).lineDifferentiableAt.hasLineDerivAt)
  · simpa using key
  · have : (fun t : ℝ ↦ H.indicator (fun _ ↦ (1 : ℝ)) (x + t • w)) =
        fun _ ↦ H.indicator (fun _ ↦ (1 : ℝ)) x := by
      funext t
      have : (x + t • w ∈ H) ↔ x ∈ H := by simp [hH, hw]
      by_cases hx : x ∈ H
      · simp [hx, this.2 hx]
      · simp [hx, mt this.1 hx]
    exact (by simpa [HasLineDerivAt, this] using hasDerivAt_const (0 : ℝ) _)

theorem halfSpacePairing_dir {ν : E →L[ℝ] ℝ} {e e' : E} (he : ν e = 1) (he' : ν e' = 1)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    halfSpacePairing ν e ψ = halfSpacePairing ν e' ψ := by
  set H : Set E := {y | 0 < ν y} with hH
  have hHm : MeasurableSet H := isOpen_lt continuous_const ν.continuous |>.measurableSet
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hint : ∀ v : E,
      Integrable (fun y ↦ H.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y v) := by
    intro v
    obtain ⟨hg1, hg2⟩ := lineDeriv_continuous_of_contDiff hψ hψc v
    refine Integrable.bdd_mul (c := 1) (hg1.integrable_of_hasCompactSupport hg2)
      ((measurable_const.indicator hHm).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ H <;> simp [hy]
  have hw : ν (e - e') = 0 := by rw [map_sub, he, he', sub_self]
  have h0 := integral_indicator_lineDeriv_eq_zero hw hψ hψc
  unfold halfSpacePairing
  congr 1
  have hsplit : ∀ y, H.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y e =
      H.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y e' +
        H.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y (e - e') := by
    intro y
    rw [← mul_add, (hd y).lineDeriv_eq_fderiv, (hd y).lineDeriv_eq_fderiv,
      (hd y).lineDeriv_eq_fderiv, map_sub]
    ring
  refine (integral_congr_ae (ae_of_all _ hsplit)).trans ?_
  rw [integral_add (hint e') (hint (e - e')), h0, add_zero]

theorem halfSpaceDensity_dir {ν : E →L[ℝ] ℝ} {e e' : E} (he : ν e = 1) (he' : ν e' = 1) :
    halfSpaceDensity ν e = halfSpaceDensity ν e' := by
  unfold halfSpaceDensity
  refine iInf_congr fun ψ ↦ ?_
  exact halfSpacePairing_dir he he' ψ.2.1 ψ.2.2.1

/-! ### Rotation invariance -/

theorem measurePreserving_linearIsometryEquiv (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving R (volume : Measure E) volume := by
  refine ⟨R.continuous.measurable, ?_⟩
  have h1 : ‖LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E)‖ = 1 := by
    have h := LinearIsometry.normDet_eq_one R.toLinearIsometry
    rw [LinearMap.normDet_eq_norm_det] at h
    exact h
  have hdet : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E))
    (f := (R.toLinearEquiv : E →ₗ[ℝ] E)) hdet
  have h2 : |(LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E))⁻¹| = 1 := by
    rw [abs_inv]
    have : |LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E)| = 1 := by simpa using h1
    rw [this]; simp
  rw [h2] at h
  simpa using h

theorem IsCutoff.comp_isometry {ψ : E → ℝ} (h : IsCutoff ψ) (R : E ≃ₗᵢ[ℝ] E) :
    IsCutoff (ψ ∘ R) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.comp R.toContinuousLinearEquiv.contDiff, ?_, fun y ↦ h3 _, fun y hy ↦ h4 _ ?_⟩
  · exact h2.comp_homeomorph R.toHomeomorph
  · simpa using hy

theorem exists_isometry_of_norm_eq_one {ν ν' : E →L[ℝ] ℝ} (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) :
    ∃ R : E ≃ₗᵢ[ℝ] E, ∀ y, ν' (R y) = ν y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set u := (InnerProductSpace.toDual ℝ E).symm ν with hu
  set u' := (InnerProductSpace.toDual ℝ E).symm ν' with hu'
  have hn : ‖u‖ = ‖u'‖ := by
    rw [hu, hu', LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hν, hν']
  refine ⟨Submodule.reflection (ℝ ∙ (u - u'))ᗮ, fun y ↦ ?_⟩
  set R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (u - u'))ᗮ with hR
  have hRu : R u = u' := Submodule.reflection_sub hn
  have hRu' : R u' = u := by rw [← hRu]; exact Submodule.reflection_reflection _ _
  have e1 : ν' (R y) = inner ℝ u' (R y) := by
    rw [hu', InnerProductSpace.toDual_symm_apply]
  have e2 : ν y = inner ℝ u y := by
    rw [hu, InnerProductSpace.toDual_symm_apply]
  rw [e1, e2, ← hRu', ← R.inner_map_map u' (R y)]
  rw [hRu', Submodule.reflection_reflection]

theorem halfSpacePairing_comp_isometry {ν ν' : E →L[ℝ] ℝ} (R : E ≃ₗᵢ[ℝ] E)
    (hR : ∀ y, ν' (R y) = ν y) (e : E) {ψ : E → ℝ}
    (_hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) :
    halfSpacePairing ν' (R e) ψ = halfSpacePairing ν e (ψ ∘ R) := by
  unfold halfSpacePairing
  congr 1
  have hmp := measurePreserving_linearIsometryEquiv (E := E) R
  have hme : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  rw [← hmp.integral_comp hme]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have h1 : ({y | 0 < ν' y} : Set E).indicator (fun _ ↦ (1 : ℝ)) (R z) =
      ({y | 0 < ν y} : Set E).indicator (fun _ ↦ (1 : ℝ)) z := by
    simp [Set.indicator, hR]
  have h2 : lineDeriv ℝ ψ (R z) (R e) = lineDeriv ℝ (ψ ∘ R) z e := by
    unfold lineDeriv
    congr 1
    funext t
    simp [map_add, map_smul]
  simp only [h1, h2]

theorem halfSpaceDensity_congr {ν ν' : E →L[ℝ] ℝ} (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) {e e' : E}
    (he : ν e = 1) (he' : ν' e' = 1) : halfSpaceDensity ν e = halfSpaceDensity ν' e' := by
  obtain ⟨R, hR⟩ := exists_isometry_of_norm_eq_one hν hν'
  have hRe : ν' (R e) = 1 := by rw [hR, he]
  rw [halfSpaceDensity_dir he' hRe]
  unfold halfSpaceDensity
  symm
  refine Equiv.iInf_congr
    { toFun := fun ψ ↦ ⟨ψ.1 ∘ R, ψ.2.comp_isometry R⟩
      invFun := fun ψ ↦ ⟨ψ.1 ∘ R.symm, ψ.2.comp_isometry R.symm⟩
      left_inv := fun ψ ↦ by ext y; simp
      right_inv := fun ψ ↦ by ext y; simp } fun ψ ↦ ?_
  simp only [Equiv.coe_fn_mk]
  rw [halfSpacePairing_comp_isometry R hR e ψ.2.1]

variable (E) in
/-- The common value of `halfSpaceDensity ν e` over unit `ν` and `ν e = 1`. -/
def thetaConst : ℝ :=
  open Classical in
  if h : ∃ (ν : E →L[ℝ] ℝ) (e : E), ‖ν‖ = 1 ∧ ν e = 1 then
    halfSpaceDensity h.choose h.choose_spec.choose else 0

theorem halfSpaceDensity_eq_thetaConst {ν : E →L[ℝ] ℝ} {e : E} (hν : ‖ν‖ = 1) (he : ν e = 1) :
    halfSpaceDensity ν e = thetaConst E := by
  have h : ∃ (ν : E →L[ℝ] ℝ) (e : E), ‖ν‖ = 1 ∧ ν e = 1 := ⟨ν, e, hν, he⟩
  unfold thetaConst
  rw [dite_eq_left h]
  exact halfSpaceDensity_congr hν h.choose_spec.choose_spec.1 he h.choose_spec.choose_spec.2

end BV
