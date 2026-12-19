/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Decomposition.PolarDecomp
import BV.Decomposition.W11

/-!
# Integration by parts against the polar density

`∫ f ∂_v ψ = - ∫ ψ ν(v) d|Df|` for `f ∈ BV(Ω)`, `ψ ∈ 𝓓(Ω)`.

## Main declarations

* `MemBV.integral_mul_lineDeriv_eq_polar`: the formula above.
* `MemBV.lineDerivMeasure_eq_withDensityᵥ`: if `∫ f ∂_v ψ = -∫ ψ G dm` for all test functions `ψ`,
  then `D_v f = G m`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction LineDeriv

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem MemBV.integral_mul_lineDeriv_eq_polar {f : E → ℝ} (hf : MemBV Ω f) (ψ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ y, f y * lineDeriv ℝ ψ y v =
      -∫ z : Ω, ψ z * polarDensity Ω f z v ∂(totalVariation Ω f) := by
  obtain ⟨hmeas, hnorm, hspec⟩ := hf.polarDensity_spec
  set m := totalVariation Ω f
  set G : Ω → ℝ := fun x ↦ polarDensity Ω f x v with hG
  have hGm : Measurable G := by
    have : Continuous fun T : E →L[ℝ] ℝ ↦ T v := (ContinuousLinearMap.apply ℝ ℝ v).continuous
    exact this.measurable.comp hmeas
  have hGi : Integrable G m := by
    refine Integrable.mono' (integrable_const ‖v‖) hGm.aestronglyMeasurable ?_
    filter_upwards [hnorm] with x hx
    calc ‖G x‖ ≤ ‖polarDensity Ω f x‖ * ‖v‖ := (polarDensity Ω f x).le_opNorm v
      _ = ‖v‖ := by rw [hx, one_mul]
  have hs : lineDerivMeasure Ω f v = m.withDensityᵥ G := by
    refine VectorMeasure.ext fun A hA ↦ ?_
    rw [withDensityᵥ_apply hGi hA]
    exact hspec v hA
  have := isFiniteMeasure_withDensity_ofReal hGi.2
  have := isFiniteMeasure_withDensity_ofReal hGi.neg.2
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hGi] at hs
  have h1 := hf.lineDerivOp_ofFun_eq_of_eq v hs ψ
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  rw [integral_withDensity_ofReal_sub (ψ := fun x : Ω ↦ ψ x) hGi
    ((ψ.continuous.comp continuous_subtype_val).aestronglyMeasurable) (fun x ↦ hC x)] at h1
  rw [lineDerivOp_apply_apply, map_neg, ofFun_apply hf.1.locallyIntegrableOn] at h1
  have h2 : ∫ y, f y * lineDeriv ℝ ψ y v = ∫ y, (∂_{v} ψ) y * f y := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change f y * lineDeriv ℝ (⇑ψ) y v = (∂_{v} ψ) y * f y
    rw [TestFunction.lineDerivOp_apply', mul_comm,
      ((ψ.contDiff.differentiable (by simp)) y).lineDeriv_eq_fderiv]
  have h3 : ∫ z : Ω, G z * ψ z ∂m = ∫ z : Ω, ψ z * polarDensity Ω f z v ∂m :=
    integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
  simp only [smul_eq_mul] at h1
  rw [h2]
  linarith

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- **Identification of `D_v f` by testing**: if `f ∈ BV(Ω)` and `∫ f ∂_v ψ = -∫ ψ G dm` for all
test functions `ψ`, then `D_v f = G m`. -/
theorem MemBV.lineDerivMeasure_eq_withDensityᵥ {f : E → ℝ} (hf : MemBV Ω f) (v : E)
    {m : Measure Ω} {G : Ω → ℝ} (hG : Integrable G m)
    (h : ∀ ψ : 𝓓(Ω, ℝ), ∫ y, f y * lineDeriv ℝ ψ y v = -∫ z : Ω, ψ z * G z ∂m) :
    lineDerivMeasure Ω f v = m.withDensityᵥ G := by
  have := isFiniteMeasure_withDensity_ofReal hG.2
  have := isFiniteMeasure_withDensity_ofReal hG.neg.2
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hG]
  refine hf.lineDerivMeasure_eq v fun φ ↦ ?_
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  rw [integral_withDensity_ofReal_sub (ψ := fun x : Ω ↦ φ x) hG
      ((φ.continuous.comp continuous_subtype_val).aestronglyMeasurable) (fun x ↦ hC x),
    lineDerivOp_ofFun_apply_eq hf.1.locallyIntegrableOn v φ]
  have h1 : ∫ x, f x * (∂_{v} φ) x = ∫ y, f y * lineDeriv ℝ φ y v := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [TestFunction.lineDerivOp_apply',
      ((φ.contDiff.differentiable (by simp)) y).lineDeriv_eq_fderiv]
  rw [h1, h φ, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)

/-- `D_v (c f) = c D_v f`. -/
theorem MemBV.lineDerivMeasure_const_smul {f : E → ℝ} (hf : MemBV Ω f) (c : ℝ) (v : E) :
    lineDerivMeasure Ω (c • f) v = c • lineDerivMeasure Ω f v := by
  obtain ⟨hν, hν1, hspec⟩ := hf.polarDensity_spec
  have hi : Integrable (fun z ↦ polarDensity Ω f z v) (totalVariation Ω f) := by
    refine Integrable.mono' (integrable_const ‖v‖)
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hν).aestronglyMeasurable ?_
    filter_upwards [hν1] with x hx
    simpa [hx] using (polarDensity Ω f x).le_opNorm v
  rw [(hf.smul c).lineDerivMeasure_eq_withDensityᵥ v (hi.const_mul c) fun ψ ↦ ?_]
  · refine VectorMeasure.ext fun A hA ↦ ?_
    rw [withDensityᵥ_apply (hi.const_mul c) hA, integral_const_mul, smul_apply,
      hspec v hA, smul_eq_mul]
  · have h := hf.integral_mul_lineDeriv_eq_polar ψ v
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, h, mul_neg, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    ring

end BV
