/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.Isodiametric
import BV.GMT.HausdorffUpper

/-!
# Normalization of Hausdorff measure

In a finite-dimensional inner product space of dimension `n` with Haar measure `μ`,
`μH[n] = (2ⁿ / μ(B₁)) • μ`. With `μ = volume` the standard one, `μ(B₁) = ω_n` and
`μH[n] = (2ⁿ/ω_n) • μ`, i.e. the normalized Hausdorff measure `(ω_n/2ⁿ) μH[n]` is Lebesgue measure.

## Main declarations

* `BV.hausdorffMeasure_eq_smul`: `μH[n] = (2ⁿ / μ(B₁)) • μ`.
* `BV.unitBallVolume`: `ω_k = |B₁|` in `ℝᵏ`.
* `BV.normalizedHausdorff`: the normalized Hausdorff measure `𝓗[k] = (ω_k / 2^k) μH[k]` on any
  metric space (notation `𝓗[k]`, scoped in `BV`).
* `BV.Euclidean.normalizedHausdorff_eq_volume`: `𝓗[n] = volume` on `ℝⁿ`.
-/

open MeasureTheory Metric
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace BV

theorem hausdorffMeasure_eq_smul (μ : Measure E) [μ.IsAddHaarMeasure] :
    (μH[Module.finrank ℝ E] : Measure E) =
      ((2 : ℝ≥0∞) ^ Module.finrank ℝ E * (μ (ball 0 1))⁻¹) • μ := by
  refine le_antisymm (fun F ↦ ?_) (Isodiametric.smul_le_hausdorffMeasure μ)
  rw [smul_apply, smul_eq_mul]
  exact HausdorffUpper.hausdorffMeasure_le_smul μ F

/-- Normalized Hausdorff measure `(ω_n/2ⁿ) μH[n]` agrees with `μ` when `μ(B₁) = ω_n`. -/
theorem hausdorffMeasure_apply_eq (μ : Measure E) [μ.IsAddHaarMeasure] (F : Set E) :
    μH[Module.finrank ℝ E] F = (2 : ℝ≥0∞) ^ Module.finrank ℝ E * (μ (ball 0 1))⁻¹ * μ F := by
  rw [hausdorffMeasure_eq_smul μ]; rfl

/-- `ω k`: the Lebesgue measure of the unit ball of `ℝᵏ`. -/
def unitBallVolume (k : ℕ) : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal

theorem unitBallVolume_pos (k : ℕ) : 0 < unitBallVolume k :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- The normalized `k`-dimensional Hausdorff measure `𝓗^k = (ω_k / 2^k) μH[k]`. -/
def normalizedHausdorff (X : Type*) [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (k : ℕ) : Measure X :=
  ENNReal.ofReal (unitBallVolume k / 2 ^ k) • μH[(k : ℝ)]

@[inherit_doc] scoped notation "𝓗[" k "]" => normalizedHausdorff _ k

namespace Euclidean

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Normalization of Hausdorff measure**: `𝓗ⁿ = Lebesgue measure` on `ℝⁿ`. -/
theorem normalizedHausdorff_eq_volume : (𝓗[n] : Measure ℝⁿ) = volume := by
  have h := hausdorffMeasure_eq_smul (E := ℝⁿ) volume
  rw [finrank_euclideanSpace_fin] at h
  have h0 : volume (ball (0 : ℝⁿ) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have ht : volume (ball (0 : ℝⁿ) 1) ≠ ∞ := measure_ball_lt_top.ne
  have h2 : (2 : ℝ≥0∞) ^ n ≠ 0 := by simp
  have h2' : (2 : ℝ≥0∞) ^ n ≠ ∞ := by simp
  rw [normalizedHausdorff, h, smul_smul, unitBallVolume,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal ht,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  convert one_smul ℝ≥0∞ (volume : Measure ℝⁿ)
  calc volume (ball (0 : ℝⁿ) 1) / 2 ^ n * (2 ^ n * (volume (ball (0 : ℝⁿ) 1))⁻¹)
      = (volume (ball (0 : ℝⁿ) 1) * (volume (ball (0 : ℝⁿ) 1))⁻¹) * ((2 ^ n)⁻¹ * 2 ^ n) := by
        rw [div_eq_mul_inv]; ring
    _ = 1 := by rw [ENNReal.mul_inv_cancel h0 ht, ENNReal.inv_mul_cancel h2 h2', one_mul]

end Euclidean

end BV
