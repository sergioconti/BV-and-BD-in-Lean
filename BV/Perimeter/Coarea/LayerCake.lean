/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Perimeter.FinitePerimeter

/-!
# Layer-cake identities for the coarea formula

For `f` measurable and integrable on `Ω` we have `f = ∫ (1_{f > t} - 1_{t < 0}) dt`, which gives
the easy half of the coarea formula `V(f, Ω) ≤ ∫ P({f > t}, Ω) dt`.

## Main declarations

* `variation_le_lintegral_perimeter_superlevel`: the easy half of the coarea formula.
* `lintegral_enorm_indicator_superlevel_sub`: `∫ |1_{g > t}(x) - 1_{f > t}(x)| dt = |g x - f x|`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem enorm_indicator_sub_indicator (a b t : ℝ) :
    ‖((if t < a then (1 : ℝ) else 0) - (if t < b then (1 : ℝ) else 0))‖ₑ =
      (Ico (min a b) (max a b)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
  by_cases h1 : t < a <;> by_cases h2 : t < b <;>
    simp [h1, h2, indicator]

theorem integral_layer (a : ℝ) :
    ∫ t : ℝ, ((if t < a then (1 : ℝ) else 0) - (if t < 0 then (1 : ℝ) else 0)) = a := by
  rcases le_total 0 a with h | h
  · have : ∀ t : ℝ, ((if t < a then (1 : ℝ) else 0) - (if t < 0 then (1 : ℝ) else 0)) =
        (Ico 0 a).indicator (fun _ ↦ (1 : ℝ)) t := by
      intro t
      by_cases h1 : t < a <;> by_cases h2 : t < 0 <;> simp [h1, h2, indicator]
      linarith
    simp_rw [this]
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le h]
    simp
  · have : ∀ t : ℝ, ((if t < a then (1 : ℝ) else 0) - (if t < 0 then (1 : ℝ) else 0)) =
        -(Ico a 0).indicator (fun _ ↦ (1 : ℝ)) t := by
      intro t
      by_cases h1 : t < a <;> by_cases h2 : t < 0 <;> simp [h1, h2, indicator]
      linarith
    simp_rw [this]
    rw [integral_neg, integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le h]
    simp

theorem integral_divCLM_eq_zero (φ : 𝓓(Ω, E)) : ∫ x, divCLM φ x = 0 := by
  have hw : ∀ i, HasWeakLineDeriv Ω (fun _ : E ↦ (1 : ℝ)) (Module.finBasis ℝ E i) (fun _ ↦ 0) :=
    fun i ↦ by
      simpa using (contDiffOn_const (c := (1 : ℝ)) (s := (Ω : Set E))).hasWeakLineDeriv
        (Module.finBasis ℝ E i)
  have := integral_mul_divCLM_eq_of_hasWeakLineDeriv (locallyIntegrableOn_const (1 : ℝ)) hw φ
  simpa using this

/-- Layer-cake for the difference of two functions: pointwise in `x`,
`∫ |1_{g > t}(x) - 1_{f > t}(x)| dt = |g x - f x|`. -/
theorem lintegral_enorm_indicator_superlevel_sub (g f : E → ℝ) (x : E) :
    ∫⁻ t : ℝ, ‖({y | t < g y}.indicator (fun _ ↦ (1 : ℝ)) x) -
        ({y | t < f y}.indicator (fun _ ↦ (1 : ℝ)) x)‖ₑ = ‖g x - f x‖ₑ := by
  have : ∀ t : ℝ, ‖({y | t < g y}.indicator (fun _ ↦ (1 : ℝ)) x) -
        ({y | t < f y}.indicator (fun _ ↦ (1 : ℝ)) x)‖ₑ =
      (Ico (min (g x) (f x)) (max (g x) (f x))).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
    intro t
    rw [← enorm_indicator_sub_indicator]
    simp only [indicator, mem_ofPred_eq]
  simp_rw [this]
  rw [lintegral_indicator measurableSet_Ico]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ico, one_mul]
  rw [Real.eNorm_eq_ofReal_abs]
  congr 1
  rcases le_total (g x) (f x) with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]

/-- **Coarea formula, easy half.** -/
theorem variation_le_lintegral_perimeter_superlevel {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) :
    variation Ω f ≤ ∫⁻ t : ℝ, perimeter Ω {x | t < f x} := by
  refine variation_le_iff.2 fun φ hφ ↦ ?_
  set d : 𝓓(Ω, ℝ) := divCLM φ with hd
  let A : ℝ → E → ℝ := fun t x ↦ if t < f x then 1 else 0
  let F : E × ℝ → ℝ := fun z ↦ (A z.2 z.1 - if z.2 < 0 then 1 else 0) * d z.1
  have hAm : MeasurableSet {z : E × ℝ | z.2 < f z.1} :=
    measurableSet_lt measurable_snd (hf.comp measurable_fst)
  have hdc : Continuous d := d.continuous
  have hdi : Integrable d := hdc.integrable_of_hasCompactSupport d.hasCompactSupport
  have hAmeas : ∀ t, Measurable (A t) := fun t ↦
    Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const
  have hFm : Measurable F := by
    have h1 : Measurable fun z : E × ℝ ↦ A z.2 z.1 :=
      Measurable.ite hAm measurable_const measurable_const
    have h2 : Measurable fun z : E × ℝ ↦ if z.2 < 0 then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
        measurable_const
    exact (h1.sub h2).mul (hdc.measurable.comp measurable_fst)
  have hfd : Integrable fun x ↦ f x * d x :=
    integrable_mul_of_tsupport_subset hfi hdc d.hasCompactSupport d.tsupport_subset
  have hFint : Integrable F (volume.prod volume) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hFm.eNorm.aemeasurable]
    have hx : ∀ x, ∫⁻ t, ‖F (x, t)‖ₑ = ‖f x * d x‖ₑ := by
      intro x
      have h := lintegral_enorm_indicator_superlevel_sub f (fun _ ↦ 0) x
      simp only [F, eNorm_mul]
      rw [lintegral_mul_const' _ _ eNorm_ne_top]
      congr 1
      simpa [A, indicator] using h
    simp_rw [hx]
    exact hfd.2
  have hAd : ∀ t, Integrable fun x ↦ A t x * d x := fun t ↦ by
    refine hdi.norm.mono' ((hAmeas t).aestronglyMeasurable.mul hdc.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    by_cases h : t < f x <;> simp [A, h]
  have h1 : ∫ x, f x * d x = ∫ x, ∫ t, F (x, t) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [F]
    rw [integral_mul_const]
    simp only [A]
    rw [integral_layer (f x)]
  have h2 : ∀ t, ∫ x, F (x, t) = ∫ x, A t x * d x := by
    intro t
    have : ∀ x, F (x, t) = A t x * d x - (if t < 0 then (1 : ℝ) else 0) * d x := fun x ↦ by
      simp only [F]; ring
    simp_rw [this]
    rw [integral_sub (hAd t) (hdi.const_mul _), integral_const_mul,
      show ∫ x, d x = 0 from integral_divCLM_eq_zero φ, mul_zero, sub_zero]
  have h3 : ∫ x, f x * d x = ∫ t, ∫ x, A t x * d x := by
    rw [h1]
    simp_rw [← h2]
    exact integral_integral_swap hFint
  have hhi : Integrable fun t ↦ ∫ x, A t x * d x := by
    simp_rw [← h2]
    exact hFint.integral_prod_right
  have hAind : ∀ t, {x | t < f x}.indicator (fun _ ↦ (1 : ℝ)) = A t := by
    intro t; ext x; simp [A, indicator]
  have hle : ∀ t, ENNReal.ofReal (∫ x, A t x * d x) ≤ perimeter Ω {x | t < f x} := by
    intro t
    have := le_variation (f := {x | t < f x}.indicator fun _ ↦ (1 : ℝ)) φ hφ
    rw [hAind t] at this
    simpa [perimeter, hd, hAind t] using this
  have hpos : Integrable fun t ↦ max (∫ x, A t x * d x) 0 := hhi.pos_part
  calc ENNReal.ofReal (∫ x, f x * d x)
      = ENNReal.ofReal (∫ t, ∫ x, A t x * d x) := by rw [h3]
    _ ≤ ENNReal.ofReal (∫ t, max (∫ x, A t x * d x) 0) :=
        ENNReal.ofReal_le_ofReal (integral_mono hhi hpos fun t ↦ le_max_left _ _)
    _ = ∫⁻ t, ENNReal.ofReal (max (∫ x, A t x * d x) 0) :=
        ofReal_integral_eq_lintegral_ofReal hpos (ae_of_all _ fun t ↦ le_max_right _ _)
    _ ≤ ∫⁻ t, perimeter Ω {x | t < f x} := by
        refine lintegral_mono fun t ↦ ?_
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
        exact hle t

end BV
