/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating bounded functions against a pushed-forward density

If the signed measure `I ↦ ∫_{a⁻¹ I} g dρ` on `ℝ` has density `k` with respect to Lebesgue
measure, then `∫ h k dt = ∫ (h ∘ a) g dρ` for every bounded measurable `h`.

## Main declarations

* `integral_mul_eq_integral_comp_mul`
-/

open MeasureTheory Set

noncomputable section

namespace BV

/-- A bounded measurable function integrated against `F ν`, split into the positive and negative
parts of `F`. -/
theorem integral_mul_eq_sub_withDensity {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {F : X → ℝ} (hF : Integrable F ν) {h : X → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ x, |h x| ≤ C) :
    ∫ x, h x * F x ∂ν = ∫ x, h x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (F x)) -
      ∫ x, h x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (-F x)) := by
  have hFm := hF.aemeasurable
  have hp : AEMeasurable (fun x ↦ ENNReal.ofReal (F x)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hFm
  have hn : AEMeasurable (fun x ↦ ENNReal.ofReal (-F x)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hFm.neg
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hn (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hi : ∀ G : X → ℝ, Integrable G ν → Integrable (fun x ↦ h x * G x) ν := fun G hG ↦
    hG.bdd_mul (c := C) hm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hb x)
  rw [← integral_sub]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal']
    rw [mul_comm]
    rcases le_total 0 (F x) with h0 | h0
    · simp [h0]
    · simp [h0]
  · simpa only [smul_eq_mul, ENNReal.toReal_ofReal', mul_comm] using hi _ hF.pos_part
  · simpa only [smul_eq_mul, ENNReal.toReal_ofReal', mul_comm, Pi.neg_apply] using
      hi _ hF.neg.pos_part

/-- If `∫_I k = ∫_{a⁻¹ I} g dρ` for all Borel `I ⊆ ℝ`, then `∫ h k = ∫ (h ∘ a) g dρ` for every
bounded measurable `h`. -/
theorem integral_mul_eq_integral_comp_mul {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsFiniteMeasure ρ] {a : X → ℝ} (ha : Measurable a) {g : X → ℝ} (hg : Integrable g ρ)
    {k : ℝ → ℝ} (hk : Integrable k)
    (hI : ∀ I : Set ℝ, MeasurableSet I → ∫ t in I, k t = ∫ x in a ⁻¹' I, g x ∂ρ)
    {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ t, |h t| ≤ C) :
    ∫ t, h t * k t = ∫ x, h (a x) * g x ∂ρ := by
  classical
  set Kp := volume.withDensity fun t ↦ ENNReal.ofReal (k t)
  set Km := volume.withDensity fun t ↦ ENNReal.ofReal (-k t)
  set Gp := ρ.withDensity fun x ↦ ENNReal.ofReal (g x)
  set Gm := ρ.withDensity fun x ↦ ENNReal.ofReal (-g x)
  have : IsFiniteMeasure Kp := isFiniteMeasure_withDensity_ofReal hk.2
  have : IsFiniteMeasure Km := isFiniteMeasure_withDensity_ofReal hk.neg.2
  have : IsFiniteMeasure Gp := isFiniteMeasure_withDensity_ofReal hg.2
  have : IsFiniteMeasure Gm := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hint : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Integrable h μ := fun μ _ ↦
    (integrable_const C).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hb t)
  -- the two measures agree
  have heq : Kp + Gm.map a = Km + Gp.map a := by
    ext I hIm
    simp only [add_apply, Measure.map_apply ha hIm]
    have hX : Kp I + Gm (a ⁻¹' I) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    have hY : Km I + Gp (a ⁻¹' I) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    refine (ENNReal.toReal_eq_toReal_iff' hX hY).1 ?_
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have h1 := hI I hIm
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hk.restrict,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg.restrict] at h1
    simp only [Kp, Km, Gp, Gm, withDensity_apply _ hIm, withDensity_apply _ (ha hIm)]
    linarith
  have hsum := congrArg (fun μ ↦ ∫ t, h t ∂μ) heq
  rw [integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _)] at hsum
  have hmapp : ∀ (G : Measure X), ∫ t, h t ∂(G.map a) = ∫ x, h (a x) ∂G := fun G ↦
    integral_map ha.aemeasurable hm.aestronglyMeasurable
  rw [hmapp, hmapp] at hsum
  have e1 := integral_mul_eq_sub_withDensity hk hm hb
  have e2 := integral_mul_eq_sub_withDensity (h := h ∘ a) hg (hm.comp ha) (fun x ↦ hb (a x))
  simp only [Function.comp] at e2
  rw [e1, e2]
  change ∫ t, h t ∂Kp - ∫ t, h t ∂Km = ∫ x, h (a x) ∂Gp - ∫ x, h (a x) ∂Gm
  linarith

end BV
