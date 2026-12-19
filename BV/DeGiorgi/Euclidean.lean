/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.GaussGreen

/-!
# Constants on `ℝⁿ`

On `ℝⁿ = EuclideanSpace ℝ (Fin n)` with Lebesgue measure the volume scale is `1`, the Gauss–Green
constant is `ω_{n-1} / 2^{n-1}`, and so `c · μH[n-1]` is the normalized Hausdorff measure
`𝓗[n - 1]`. This file collects the conversions used by `BV/Main.lean`.

## Main declarations

* `BV.Euclidean.gaussGreenConst_eq`, `BV.Euclidean.normalizedHausdorff_eq_smul`.
* `BV.Euclidean.normalizedHausdorff_eq_zero_iff`, `BV.Euclidean.ae_normalizedHausdorff_iff`,
  `BV.Euclidean.setIntegral_normalizedHausdorff`: null sets, a.e. statements and integrals for
  `𝓗[n - 1]` versus `μH[n - 1]`.
* `BV.Euclidean.holderConjugate`: for `n ≥ 2`, `n` and `n / (n - 1)` are Hölder conjugate.
-/

open MeasureTheory Module
open scoped ENNReal NNReal

noncomputable section

namespace BV

namespace Euclidean

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

theorem gaussGreenConst_eq : gaussGreenConst ℝⁿ = unitBallVolume (n - 1) / 2 ^ (n - 1) := by
  change volumeScale ℝⁿ * unitBallVolume (finrank ℝ ℝⁿ - 1) / 2 ^ (finrank ℝ ℝⁿ - 1) = _
  rw [volumeScale_eq_one, one_mul, finrank_euclideanSpace_fin]

theorem gaussGreenConst_pos' : 0 < gaussGreenConst ℝⁿ := by
  rw [gaussGreenConst_eq]; have := unitBallVolume_pos (n - 1); positivity

/-- `𝓗^{n-1} = c · μH[n-1]` with the Gauss–Green constant `c` of `ℝⁿ`. -/
theorem normalizedHausdorff_eq_smul :
    (𝓗[n - 1] : Measure ℝⁿ) =
      ENNReal.ofReal (gaussGreenConst ℝⁿ) • μH[((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ)] := by
  rw [gaussGreenConst_eq, finrank_euclideanSpace_fin]; rfl

theorem normalizedHausdorff_apply (B : Set ℝⁿ) :
    (𝓗[n - 1] : Measure ℝⁿ) B =
      ENNReal.ofReal (gaussGreenConst ℝⁿ) * μH[((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ)] B := by
  rw [normalizedHausdorff_eq_smul, smul_apply, smul_eq_mul]

theorem normalizedHausdorff_eq_zero_iff {B : Set ℝⁿ} :
    (𝓗[n - 1] : Measure ℝⁿ) B = 0 ↔ μH[((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ)] B = 0 := by
  rw [normalizedHausdorff_apply, mul_eq_zero]
  exact or_iff_right (by simpa using gaussGreenConst_pos')

theorem normalizedHausdorff_ne_top_iff {B : Set ℝⁿ} :
    (𝓗[n - 1] : Measure ℝⁿ) B ≠ ∞ ↔ μH[((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ)] B ≠ ∞ := by
  have hc : ENNReal.ofReal (gaussGreenConst ℝⁿ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 gaussGreenConst_pos').ne'
  simp [normalizedHausdorff_apply, ENNReal.mul_eq_top, hc]

theorem ae_normalizedHausdorff_iff {p : ℝⁿ → Prop} :
    (∀ᵐ x ∂(𝓗[n - 1] : Measure ℝⁿ), p x) ↔ ∀ᵐ x ∂μH[((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ)], p x := by
  simp only [ae_iff, normalizedHausdorff_eq_zero_iff]

theorem restrict_normalizedHausdorff (B : Set ℝⁿ) :
    (𝓗[n - 1] : Measure ℝⁿ).restrict B =
      ENNReal.ofReal (gaussGreenConst ℝⁿ) • μH[((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ)].restrict B := by
  rw [normalizedHausdorff_eq_smul, Measure.restrict_smul]

theorem setIntegral_normalizedHausdorff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : Set ℝⁿ) (g : ℝⁿ → G) :
    ∫ x in B, g x ∂𝓗[n - 1] =
      gaussGreenConst ℝⁿ • ∫ x in B, g x ∂μH[((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ)] := by
  rw [restrict_normalizedHausdorff, integral_smul_measure,
    ENNReal.toReal_ofReal gaussGreenConst_pos'.le]

theorem setLIntegral_normalizedHausdorff (B : Set ℝⁿ) (g : ℝⁿ → ℝ≥0∞) :
    ∫⁻ x in B, g x ∂𝓗[n - 1] =
      ENNReal.ofReal (gaussGreenConst ℝⁿ) * ∫⁻ x in B, g x ∂μH[((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ)] := by
  rw [restrict_normalizedHausdorff, lintegral_smul_measure, smul_eq_mul]

/-- In dimension `n ≥ 2` the exponent `n' = n/(n-1)` is Hölder conjugate to `n`. -/
theorem holderConjugate (hn : 2 ≤ n) :
    NNReal.HolderConjugate (finrank ℝ ℝⁿ) (NNReal.conjExponent n) := by
  rw [finrank_euclideanSpace_fin]
  exact NNReal.HolderConjugate.conjExponent (by exact_mod_cast hn)

end Euclidean

end BV
