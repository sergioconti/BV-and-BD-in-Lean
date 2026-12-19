/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Showcase.Bridge

/-!
# Showcase: the derivative of a `BV` function is a measure

Proof of `Showcase.DerivMeasureStatement` from the library `BV`.

## Main declarations

* `Showcase.derivMeasureStatement`
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal Distributions

noncomputable section

namespace Showcase

/-- The derivative of a `BV` function is a measure (part (i)), and every representation
`Df = ν μ` with `|ν| ≤ 1` bounds the variation by the mass of `μ` (part (ii)). -/
theorem derivMeasureStatement : DerivMeasureStatement := by
  intro n Ω f hn hΩ hf
  refine ⟨fun hBV ↦ ?_, fun μ ν hμ hν hrep ↦ ?_⟩
  · obtain ⟨⟨ν, hν⟩, hmass⟩ := exists_isDerivMeasure hn hΩ hf ((isBV_iff hΩ f).1 hBV)
    exact ⟨_, ν, hν, by rw [hmass, totalVariation_eq_variation hΩ]⟩
  · refine iSup₂_le fun φ ⟨hφ, hφ1⟩ ↦ ?_
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [hrep φ hφ, ← measureReal_def]
    have hle : ‖∫ x, inner ℝ (φ x) (ν x) ∂μ‖ ≤ 1 * μ.real univ := by
      refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ ?_)
      calc ‖inner ℝ (φ x) (ν x)‖ ≤ ‖φ x‖ * ‖ν x‖ := norm_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (hφ1 x) (hν x) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [one_mul] at hle
    exact (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.le.trans hle)

end Showcase
