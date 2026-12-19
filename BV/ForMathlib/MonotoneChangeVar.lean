/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Change of variables along a Lipschitz increasing bijection of `ℝ`

For `φ : ℝ → ℝ` Lipschitz, strictly increasing and surjective (an order isomorphism `e`), the
substitution `s = φ t` gives `∫ g (e.symm s) ds = ∫ φ' t • g t dt` for every `g`, with
`φ' = deriv φ` (which exists almost everywhere).

## Main declarations

* `LipschitzWith.volume_image_eq_zero`: Lipschitz maps of `ℝ` send null sets to null sets.
* `integral_comp_orderIsoOfSurjective_symm`: the Bochner integral version.
* `lintegral_comp_orderIsoOfSurjective_symm`: the `lintegral` version.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace BV

/-- A Lipschitz map of `ℝ` sends Lebesgue-null sets to Lebesgue-null sets. -/
theorem _root_.LipschitzWith.volume_image_eq_zero {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {s : Set ℝ} (hs : volume s = 0) : volume (φ '' s) = 0 := by
  rw [← hausdorffMeasure_real] at hs ⊢
  have h := hφ.hausdorffMeasure_image_le zero_le_one s
  rw [hs, mul_zero] at h
  exact le_antisymm h bot_le

variable {φ : ℝ → ℝ} {K : ℝ≥0}

/-- The differentiability points of a Lipschitz function and their image have full measure. -/
theorem ae_mem_image_differentiableAt (hφ : LipschitzWith K φ) (hs : Function.Surjective φ) :
    ∀ᵐ s : ℝ, s ∈ φ '' {t | DifferentiableAt ℝ φ t} := by
  have hDc : volume {t | DifferentiableAt ℝ φ t}ᶜ = 0 := by
    have h := hφ.ae_differentiableAt_real
    rwa [Filter.Eventually, mem_ae_iff] at h
  rw [Filter.Eventually, mem_ae_iff]
  refine measure_mono_null (fun s hs' ↦ ?_) (hφ.volume_image_eq_zero hDc)
  obtain ⟨t, rfl⟩ := hs s
  exact ⟨t, fun ht ↦ hs' ⟨t, ht, rfl⟩, rfl⟩

theorem ae_differentiableAt_of_lipschitz (hφ : LipschitzWith K φ) :
    ∀ᵐ t : ℝ, t ∈ {t | DifferentiableAt ℝ φ t} :=
  hφ.ae_differentiableAt_real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Change of variables** `s = φ t` along a Lipschitz increasing bijection `φ` of `ℝ`. -/
theorem integral_comp_orderIsoOfSurjective_symm (hφ : LipschitzWith K φ) (hm : StrictMono φ)
    (hs : Function.Surjective φ) (g : ℝ → F) :
    ∫ s, g ((hm.orderIsoOfSurjective φ hs).symm s) = ∫ t, deriv φ t • g t := by
  set D := {t | DifferentiableAt ℝ φ t}
  have hD : MeasurableSet D := measurableSet_of_differentiableAt ℝ φ
  calc ∫ s, g ((hm.orderIsoOfSurjective φ hs).symm s)
      = ∫ s in φ '' D, g ((hm.orderIsoOfSurjective φ hs).symm s) := by
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_image_differentiableAt hφ hs)]
    _ = ∫ t in D, |deriv φ t| • g ((hm.orderIsoOfSurjective φ hs).symm (φ t)) :=
        integral_image_eq_integral_abs_deriv_smul hD
          (fun t ht ↦ (show DifferentiableAt ℝ φ t from ht).hasDerivAt.hasDerivWithinAt)
          hm.injective.injOn _
    _ = ∫ t in D, deriv φ t • g t := by
        refine setIntegral_congr_fun hD fun t _ ↦ ?_
        simp only [StrictMono.orderIsoOfSurjective_symm_apply_self,
          abs_of_nonneg (hm.monotone.deriv_nonneg)]
    _ = ∫ t, deriv φ t • g t := by
        rw [Measure.restrict_eq_self_of_ae_mem (ae_differentiableAt_of_lipschitz hφ)]

/-- **Change of variables** `s = φ t`, `lintegral` version. -/
theorem lintegral_comp_orderIsoOfSurjective_symm (hφ : LipschitzWith K φ) (hm : StrictMono φ)
    (hs : Function.Surjective φ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s, g ((hm.orderIsoOfSurjective φ hs).symm s) =
      ∫⁻ t, ENNReal.ofReal (deriv φ t) * g t := by
  set D := {t | DifferentiableAt ℝ φ t}
  have hD : MeasurableSet D := measurableSet_of_differentiableAt ℝ φ
  calc ∫⁻ s, g ((hm.orderIsoOfSurjective φ hs).symm s)
      = ∫⁻ s in φ '' D, g ((hm.orderIsoOfSurjective φ hs).symm s) := by
        rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_image_differentiableAt hφ hs)]
    _ = ∫⁻ t in D, ENNReal.ofReal |deriv φ t| *
          g ((hm.orderIsoOfSurjective φ hs).symm (φ t)) :=
        lintegral_image_eq_lintegral_abs_deriv_mul hD
          (fun t ht ↦ (show DifferentiableAt ℝ φ t from ht).hasDerivAt.hasDerivWithinAt)
          hm.injective.injOn _
    _ = ∫⁻ t in D, ENNReal.ofReal (deriv φ t) * g t := by
        refine setLIntegral_congr_fun hD fun t _ ↦ ?_
        simp only [StrictMono.orderIsoOfSurjective_symm_apply_self,
          abs_of_nonneg (hm.monotone.deriv_nonneg)]
    _ = ∫⁻ t, ENNReal.ofReal (deriv φ t) * g t := by
        rw [Measure.restrict_eq_self_of_ae_mem (ae_differentiableAt_of_lipschitz hφ)]

end BV
