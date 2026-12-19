/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.ForMathlib.OrderBoundedFunctional
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Riesz representation of order-bounded functionals on `C_c(X, ℝ)`

Let `X` be a locally compact Hausdorff space. An order-bounded linear functional
`Λ : C_c(X, ℝ) →ₗ[ℝ] ℝ` is the difference of the two positive functionals `Λ⁺` and `Λ⁻`
(see `BV.ForMathlib.OrderBoundedFunctional`). Applying the Riesz–Markov–Kakutani theorem to each
of them gives two regular measures `μ⁺, μ⁻` with
$$ Λ f = ∫ f \, dμ^+ - ∫ f \, dμ^- . $$
If moreover `Λ f ≤ C r` whenever `|f| ≤ r`, then both measures have total mass at most `C`.

## Main declarations

* `CompactlySupportedContinuousMap.instPosSMulMono`: `C_c(X, ℝ)` is an ordered `ℝ`-module.
* `LinearMap.isOrderBounded_of_le_mul`: a functional bounded with respect to the sup norm is
  order bounded.
* `LinearMap.integral_rieszMeasure_posPart_sub_negPart`: the representation formula.
* `LinearMap.rieszMeasure_posPart_univ_le`, `LinearMap.rieszMeasure_negPart_univ_le`:
  mass bounds.
-/

open MeasureTheory Set
open scoped CompactlySupported ENNReal

noncomputable section

namespace CompactlySupportedContinuousMap


variable {X : Type*} [TopologicalSpace X]

instance instPosSMulMono : PosSMulMono ℝ C_c(X, ℝ) where
  smul_le_smul_of_nonneg_left _ hc _ _ h x := mul_le_mul_of_nonneg_left (h x) hc

end CompactlySupportedContinuousMap

namespace LinearMap


variable {X : Type*} [TopologicalSpace X]

/-- A linear functional on `C_c(X, ℝ)` which is bounded with respect to the sup norm is order
bounded. -/
theorem isOrderBounded_of_le_mul {Λ : C_c(X, ℝ) →ₗ[ℝ] ℝ} {C : ℝ}
    (hC : ∀ f : C_c(X, ℝ), ∀ r, 0 ≤ r → (∀ x, |f x| ≤ r) → Λ f ≤ C * r) :
    IsOrderBounded Λ := by
  intro φ hφ
  obtain ⟨r, hr⟩ := φ.continuous.bddAbove_range_of_hasCompactSupport φ.hasCompactSupport
  refine ⟨C * max r 0, ?_⟩
  rintro _ ⟨ψ, ⟨h₀, h⟩, rfl⟩
  refine hC ψ (max r 0) (le_max_right _ _) fun x ↦ ?_
  rw [abs_of_nonneg (h₀ x)]
  exact (h x).trans ((hr ⟨x, rfl⟩).trans (le_max_left _ _))

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Riesz representation** of an order-bounded functional on `C_c(X, ℝ)` as the difference of
the integrals against two regular measures. -/
theorem integral_rieszMeasure_posPart_sub_negPart {Λ : C_c(X, ℝ) →ₗ[ℝ] ℝ}
    (hΛ : IsOrderBounded Λ) (f : C_c(X, ℝ)) :
    ∫ x, f x ∂(RealRMK.rieszMeasure (posPart Λ hΛ)) -
      ∫ x, f x ∂(RealRMK.rieszMeasure (negPart Λ hΛ)) = Λ f := by
  rw [RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure, posPart_sub_negPart]

/-- If a positive functional satisfies `Λ f ≤ C` whenever `0 ≤ f ≤ 1`, then its Riesz measure
has total mass at most `C`. -/
theorem _root_.RealRMK.rieszMeasure_univ_le (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ) {C : ℝ}
    (hC : ∀ f : C_c(X, ℝ), 0 ≤ f → (∀ x, f x ≤ 1) → Λ f ≤ C) :
    RealRMK.rieszMeasure Λ univ ≤ ENNReal.ofReal C := by
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_
  obtain ⟨f, hf1, -, hfcs, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  let g : C_c(X, ℝ) := ⟨f, hfcs⟩
  have hg₀ : 0 ≤ g := fun x ↦ (hf01 x).1
  calc RealRMK.rieszMeasure Λ K ≤ ENNReal.ofReal (Λ g) :=
        RealRMK.rieszMeasure_le_of_eq_one Λ hg₀ hK fun x hx ↦ hf1 hx
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC g hg₀ fun x ↦ (hf01 x).2)

/-- Mass bound for the positive part. -/
theorem rieszMeasure_posPart_univ_le {Λ : C_c(X, ℝ) →ₗ[ℝ] ℝ} (hΛ : IsOrderBounded Λ) {C : ℝ}
    (hC : ∀ f : C_c(X, ℝ), (∀ x, |f x| ≤ 1) → Λ f ≤ C) :
    RealRMK.rieszMeasure (posPart Λ hΛ) univ ≤ ENNReal.ofReal C := by
  refine RealRMK.rieszMeasure_univ_le _ fun f hf₀ hf₁ ↦ ?_
  rw [posPart_apply_of_nonneg hΛ hf₀]
  refine supIcc_le hf₀ fun ψ h₀ h ↦ hC ψ fun x ↦ ?_
  rw [abs_of_nonneg (h₀ x)]
  exact (h x).trans (hf₁ x)

/-- Mass bound for the negative part. -/
theorem rieszMeasure_negPart_univ_le {Λ : C_c(X, ℝ) →ₗ[ℝ] ℝ} (hΛ : IsOrderBounded Λ) {C : ℝ}
    (hC : ∀ f : C_c(X, ℝ), (∀ x, |f x| ≤ 1) → Λ f ≤ C) :
    RealRMK.rieszMeasure (negPart Λ hΛ) univ ≤ ENNReal.ofReal C := by
  refine RealRMK.rieszMeasure_univ_le _ fun f hf₀ hf₁ ↦ ?_
  rw [negPart_apply_of_nonneg hΛ hf₀]
  refine supIcc_le hf₀ fun ψ h₀ h ↦ ?_
  rw [LinearMap.neg_apply, ← map_neg]
  refine hC (-ψ) fun x ↦ ?_
  rw [CompactlySupportedContinuousMap.coe_neg, Pi.neg_apply, abs_neg, abs_of_nonneg (h₀ x)]
  exact (h x).trans (hf₁ x)

end LinearMap

