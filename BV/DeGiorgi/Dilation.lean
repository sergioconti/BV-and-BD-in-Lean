/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.BallCutoff

/-!
# Dilations and the variation

For `f_{x,r}(y) = f(x + r y)` on the ball `B_R(0)`: `V(f_{x,r}, B_R) ≤ r^{1-n} V(f, B_{rR}(x))`
(test fields are pulled back by `z ↦ (z - x)/r`), and `L¹` norms scale by `r^{-n}`.

## Main declarations

* `variation_dilate_le`: the scaling inequality for the variation.
* `lintegral_dilate`, `integral_dilate`: change of variables under `y ↦ x + r y`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- The affine homeomorphism `z ↦ r⁻¹ • (z - x)`. -/
def dilHomeo (x : E) {r : ℝ} (hr : 0 < r) : E ≃ₜ E :=
  (Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))

theorem dilHomeo_apply (x : E) {r : ℝ} (hr : 0 < r) (z : E) :
    dilHomeo x hr z = r⁻¹ • (z - x) := rfl

theorem norm_dilHomeo_lt_iff (x : E) {r R : ℝ} (hr : 0 < r) (z : E) :
    ‖dilHomeo x hr z‖ < R ↔ ‖z - x‖ < r * R := by
  rw [dilHomeo_apply, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]

/-- The test field `z ↦ Φ((z - x)/r)` on `B_{rR}(x)`. -/
def dilateField (x : E) {r R : ℝ} (hr : 0 < r)
    (Φ : 𝓓((⟨ball (0 : E) R, isOpen_ball⟩ : Opens E), E)) :
    𝓓((⟨ball x (r * R), isOpen_ball⟩ : Opens E), E) :=
  ⟨fun z ↦ Φ (r⁻¹ • (z - x)),
    Φ.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)),
    Φ.hasCompactSupport.comp_homeomorph (dilHomeo x hr), by
    have h := tsupport_comp_eq_preimage (⇑Φ) (dilHomeo x hr)
    change tsupport (⇑Φ ∘ ⇑(dilHomeo x hr)) ⊆ _
    rw [h]
    intro z hz
    have := Φ.tsupport_subset hz
    simp only [Opens.coe_mk, mem_ball_zero_iff] at this
    simp only [Opens.coe_mk, mem_ball, dist_eq_norm]
    exact (norm_dilHomeo_lt_iff x hr z).1 this⟩

theorem dilateField_apply (x : E) {r R : ℝ} (hr : 0 < r)
    (Φ : 𝓓((⟨ball (0 : E) R, isOpen_ball⟩ : Opens E), E)) (z : E) :
    dilateField x hr Φ z = Φ (r⁻¹ • (z - x)) := rfl

theorem divCLM_dilateField (x : E) {r R : ℝ} (hr : 0 < r)
    (Φ : 𝓓((⟨ball (0 : E) R, isOpen_ball⟩ : Opens E), E)) (z : E) :
    divCLM (dilateField x hr Φ) z = r⁻¹ * divCLM Φ (r⁻¹ • (z - x)) := by
  rw [divCLM_apply, divCLM_apply]
  have hd : HasFDerivAt (fun z : E ↦ r⁻¹ • (z - x)) (r⁻¹ • ContinuousLinearMap.id ℝ E) z := by
    exact ((hasFDerivAt_id z).sub_const x).const_smul r⁻¹
  have hΦ : DifferentiableAt ℝ (⇑Φ) (r⁻¹ • (z - x)) :=
    (Φ.contDiff.differentiable (by simp)) _
  have h := hΦ.hasFDerivAt.comp z hd
  change LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ Φ (r⁻¹ • (z - x))) z) = _
  rw [show (fun z ↦ Φ (r⁻¹ • (z - x))) = (⇑Φ ∘ fun z : E ↦ r⁻¹ • (z - x)) from rfl, h.fderiv]
  have : ((fderiv ℝ (⇑Φ) (r⁻¹ • (z - x))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) =
      r⁻¹ • fderiv ℝ (⇑Φ) (r⁻¹ • (z - x)) := by
    ext v; simp
  rw [this]
  change LinearMap.trace ℝ E ((r⁻¹ : ℝ) • (fderiv ℝ (⇑Φ) (r⁻¹ • (z - x)) : E →ₗ[ℝ] E)) = _
  rw [map_smul, smul_eq_mul]

/-- Change of variables for the Bochner integral under `y ↦ x + r • y`. -/
theorem integral_dilate (F : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    ∫ y, F (x + r • y) = (r ^ Module.finrank ℝ E)⁻¹ * ∫ z, F z := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure E)) (fun y ↦ F (x + y)) r
  rw [integral_add_left_eq_self (fun y ↦ F y) x] at h
  rw [h, smul_eq_mul, abs_of_pos (by positivity)]

/-- Scaling of the variation under dilation (one inequality suffices for compactness). -/
theorem variation_dilate_le (f : E → ℝ) (x : E) {r R : ℝ} (hr : 0 < r) (_hR : 0 < R) :
    variation (⟨ball (0 : E) R, isOpen_ball⟩ : Opens E) (fun y ↦ f (x + r • y)) ≤
      ENNReal.ofReal ((r ^ (Module.finrank ℝ E - 1))⁻¹) *
        variation (⟨ball x (r * R), isOpen_ball⟩ : Opens E) f := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  have key : ∫ y, f (x + r • y) * divCLM Φ y =
      (r ^ (Module.finrank ℝ E - 1))⁻¹ * ∫ z, f z * divCLM (dilateField x hr Φ) z := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
    · have hs : Subsingleton E := Module.finrank_zero_iff.1 h0
      have h1 : ∀ (Ψ : 𝓓((⟨ball (0 : E) R, isOpen_ball⟩ : Opens E), E)) (y : E),
          divCLM Ψ y = 0 := fun Ψ y ↦ by
        rw [divCLM_apply]
        have : fderiv ℝ (⇑Ψ) y = 0 := Subsingleton.elim _ _
        rw [this]; simp
      have h2 : ∀ (y : E), divCLM (dilateField x hr Φ) y = 0 := fun y ↦ by
        rw [divCLM_dilateField, h1]; simp
      simp [h1, h2]
    · have h := integral_dilate (fun z ↦ f z * divCLM (dilateField x hr Φ) z) x hr
      have h' : ∀ y : E, f (x + r • y) * divCLM (dilateField x hr Φ) (x + r • y) =
          r⁻¹ * (f (x + r • y) * divCLM Φ y) := fun y ↦ by
        rw [divCLM_dilateField, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        ring
      simp only [h', integral_const_mul] at h
      have hrn : (r ^ Module.finrank ℝ E) = r ^ (Module.finrank ℝ E - 1) * r := by
        rw [← pow_succ]; congr 1; omega
      have hr' := hr.ne'
      rw [hrn] at h
      field_simp at h ⊢
      linarith
  have hnorm : ∀ z, ‖dilateField x hr Φ z‖ ≤ 1 := fun z ↦ hΦ _
  have hle := variation_le_iff.1 (le_refl (variation (⟨ball x (r * R), isOpen_ball⟩ : Opens E) f))
    (dilateField x hr Φ) hnorm
  rw [key, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right hle _

/-- Change of variables for `lintegral` under `y ↦ x + r y`. -/
theorem lintegral_dilate (g : E → ℝ≥0∞) (x : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∫⁻ y in ball (0 : E) R, g (x + r • y) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) * ∫⁻ z in ball x (r * R), g z := by
  have hm : MeasurableEmbedding (fun y : E ↦ x + r • y) :=
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x)).measurableEmbedding
  have himg : (fun y : E ↦ x + r • y) '' ball (0 : E) R = ball x (r * R) := by
    ext z
    simp only [mem_image, mem_ball, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_mul_of_pos_left hy hr
    · intro hz
      refine ⟨r⁻¹ • (z - x), ?_, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]; exact hz
      · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  have h := hm.lintegral_map (μ := volume.restrict (ball (0 : E) R)) g
  have hmap : Measure.map (fun y : E ↦ x + r • y) (volume.restrict (ball (0 : E) R)) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • volume.restrict (ball x (r * R)) := by
    rw [← himg]
    have hr' := hm.restrict_map (volume : Measure E) ((fun y : E ↦ x + r • y) '' ball (0 : E) R)
    rw [hm.injective.preimage_image] at hr'
    rw [← hr']
    have : Measure.map (fun y : E ↦ x + r • y) volume =
        ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • volume := by
      have e : (fun y : E ↦ x + r • y) = (fun y ↦ x + y) ∘ (fun y ↦ r • y) := rfl
      rw [e, ← Measure.map_map (measurable_const_add x) (measurable_const_smul r),
        Measure.map_addHaar_smul volume hr.ne', map_add_left_eq_self]
      simp [abs_of_pos hr]
    rw [this, Measure.restrict_smul]
  rw [← h, hmap, lintegral_smul_measure]
  rfl

end BV
