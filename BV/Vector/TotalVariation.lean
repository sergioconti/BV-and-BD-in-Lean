/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.ForMathlib.FrobeniusNorm
import BV.Vector.Basic

/-!
# The total variation of a vector-valued `BV` function

For `u ∈ BV(Ω; F)` the measure `|Du|` is the total variation of `Du` with respect to the Frobenius
norm `|T|_F = (∑ |T e_i|²)^{1/2}` of linear maps, as usual in the literature. (The norm of
`E →L[ℝ] F` in Mathlib is the operator norm; the corresponding variation is `opVariationVec`.)

## Main declarations

* `totalVariationVec Ω u`: the measure `|Du|`; `isLeast_totalVariationVec`: it is the least measure
  with `|Du(A)|_F ≤ |Du|(A)`.
* `totalVariation_comp_le`, `totalVariationVec_le`: `|Du^i| ≤ |Du| ≤ ∑ |Du^i|`.
* `opVariationVec_le_totalVariationVec`, `totalVariationVec_le_smul_opVariationVec`:
  `|Du|_op ≤ |Du| ≤ min(n, m)^{1/2} |Du|_op`.
* `totalVariationVec_eq_withDensity`: if `Du = η μ` then `|Du| = |η|_F μ`.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace BV

variable (Ω) in
/-- **The total variation `|Du|` of a vector-valued `BV` function**, with respect to the Frobenius
norm. -/
def totalVariationVec (u : E → F) : Measure Ω :=
  ((derivMeasureVec Ω u).mapRangeL (frobCLM E F)).variation
    (V := PiLp 2 fun _ : Fin (Module.finrank ℝ E) ↦ F)

theorem mapRangeL_frobCLM_apply (u : E → F) (A : Set Ω) :
    (derivMeasureVec Ω u).mapRangeL (frobCLM E F) A = frobCLM E F (derivMeasureVec Ω u A) :=
  VectorMeasure.mapRange_apply (f := (frobCLM E F).toAddMonoidHom) _ (frobCLM E F).continuous

theorem ofReal_frobNorm_le_totalVariationVec (u : E → F) (A : Set Ω) :
    ENNReal.ofReal (frobNorm (derivMeasureVec Ω u A)) ≤ totalVariationVec Ω u A := by
  rw [frobNorm, ← mapRangeL_frobCLM_apply, ofReal_norm]
  exact VectorMeasure.eNorm_measure_le_variation _ _

/-- `|Du|` is the least measure `μ` with `|Du(A)|_F ≤ μ(A)` for all measurable `A`. -/
theorem isLeast_totalVariationVec (u : E → F) :
    IsLeast {μ : Measure Ω | ∀ A, MeasurableSet A →
      ENNReal.ofReal (frobNorm (derivMeasureVec Ω u A)) ≤ μ A} (totalVariationVec Ω u) := by
  refine ⟨fun A _ ↦ ofReal_frobNorm_le_totalVariationVec u A, fun μ hμ ↦ ?_⟩
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun A hA ↦ ?_
  rw [mapRangeL_frobCLM_apply, ← ofReal_norm]
  exact hμ A hA

/-- `|Du|_op ≤ |Du|`. -/
theorem opVariationVec_le_totalVariationVec (u : E → F) :
    opVariationVec Ω u ≤ totalVariationVec Ω u := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le (V := E →L[ℝ] F) fun A _ ↦ ?_
  refine le_trans ?_ (ofReal_frobNorm_le_totalVariationVec u A)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_frobNorm _)

/-- `|Du| ≤ min(n, m)^{1/2} |Du|_op`. -/
theorem totalVariationVec_le_smul_opVariationVec (u : E → F) :
    totalVariationVec Ω u ≤
      ENNReal.ofReal √(min (Module.finrank ℝ E) (Module.finrank ℝ F) : ℕ) • opVariationVec Ω u := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le
    (V := PiLp 2 fun _ : Fin (Module.finrank ℝ E) ↦ F) fun A _ ↦ ?_
  rw [mapRangeL_frobCLM_apply, ← ofReal_norm, smul_apply, smul_eq_mul]
  refine (ENNReal.ofReal_le_ofReal (frobNorm_le_sqrt_min_mul_norm _)).trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
  gcongr
  exact VectorMeasure.eNorm_measure_le_variation _ _

/-- `|Du^j| ≤ |Du|`. -/
theorem totalVariation_comp_le (u : E → F) (j : Fin (Module.finrank ℝ F)) :
    totalVariation Ω (vcomp u j) ≤ totalVariationVec Ω u :=
  (totalVariation_comp_le_op u j).trans (opVariationVec_le_totalVariationVec u)

/-- `|Du| ≤ ∑ |Du^i|`. -/
theorem totalVariationVec_le (u : E → F) :
    totalVariationVec Ω u ≤ ∑ i, totalVariation Ω (vcomp u i) := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le
    (V := PiLp 2 fun _ : Fin (Module.finrank ℝ E) ↦ F) fun A _ ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply, mapRangeL_frobCLM_apply, derivMeasureVec_apply, map_sum]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have h : ‖frobCLM E F (vemb F i (derivMeasure Ω (vcomp u i) A))‖ =
      ‖derivMeasure Ω (vcomp u i) A‖ :=
    (frobNorm_smulRight _ _).trans (by rw [(vbasis F).orthonormal.1 i, mul_one])
  rw [← ofReal_norm, h, ofReal_norm]
  exact VectorMeasure.eNorm_measure_le_variation _ _

instance (u : E → F) : IsFiniteMeasure (totalVariationVec Ω u) :=
  isFiniteMeasure_of_le _ (totalVariationVec_le u)

theorem totalVariationVec_eq_zero_iff (u : E → F) (B : Set Ω) :
    totalVariationVec Ω u B = 0 ↔ ∀ i, totalVariation Ω (vcomp u i) B = 0 := by
  constructor
  · intro h i
    exact le_antisymm (((totalVariation_comp_le u i) B).trans h.le) bot_le
  · intro h
    refine le_antisymm ?_ bot_le
    refine (totalVariationVec_le u B).trans ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp [h]

/-- The Frobenius variation of a vector measure with density. -/
theorem variation_mapRangeL_frobCLM_withDensityᵥ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {η : X → (E →L[ℝ] F)} (hη : Integrable η μ) :
    ((μ.withDensityᵥ η).mapRangeL (frobCLM E F)).variation
      (V := PiLp 2 fun _ : Fin (Module.finrank ℝ E) ↦ F) =
        μ.withDensity fun x ↦ ENNReal.ofReal (frobNorm (η x)) := by
  have h : (μ.withDensityᵥ η).mapRangeL (frobCLM E F) =
      μ.withDensityᵥ fun x ↦ frobCLM E F (η x) := by
    refine VectorMeasure.ext fun A hA ↦ ?_
    rw [withDensityᵥ_apply ((frobCLM E F).integrable_comp hη) hA,
      (frobCLM E F).integral_comp_comm hη.integrableOn, ← withDensityᵥ_apply hη hA]
    exact VectorMeasure.mapRange_apply (f := (frobCLM E F).toAddMonoidHom) _
      (frobCLM E F).continuous
  rw [h, Measure.variation_withDensityᵥ ((frobCLM E F).integrable_comp hη)]
  simp only [frobNorm, ofReal_norm]

theorem derivMeasureVec_eq_withDensityᵥ {u : E → F} {μ : Measure Ω} {η : Ω → (E →L[ℝ] F)}
    (hη : Integrable η μ)
    (h : ∀ (v : E) {A : Set Ω}, MeasurableSet A → derivMeasureVec Ω u A v = ∫ x in A, η x v ∂μ) :
    derivMeasureVec Ω u = μ.withDensityᵥ η := by
  refine VectorMeasure.ext fun A hA ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [h v hA, withDensityᵥ_apply hη hA, ContinuousLinearMap.integral_apply hη.integrableOn v]

/-- If `Du = η μ`, then `|Du| = |η|_F μ`. -/
theorem totalVariationVec_eq_withDensity {u : E → F} {μ : Measure Ω} {η : Ω → (E →L[ℝ] F)}
    (hη : Integrable η μ)
    (h : ∀ (v : E) {A : Set Ω}, MeasurableSet A → derivMeasureVec Ω u A v = ∫ x in A, η x v ∂μ) :
    totalVariationVec Ω u = μ.withDensity fun x ↦ ENNReal.ofReal (frobNorm (η x)) := by
  rw [totalVariationVec, derivMeasureVec_eq_withDensityᵥ hη h,
    variation_mapRangeL_frobCLM_withDensityᵥ hη]

/-- If `Du = η μ`, then `|Du|_op = ‖η‖ μ`, with the operator norm. -/
theorem opVariationVec_eq_withDensity {u : E → F} {μ : Measure Ω} {η : Ω → (E →L[ℝ] F)}
    (hη : Integrable η μ)
    (h : ∀ (v : E) {A : Set Ω}, MeasurableSet A → derivMeasureVec Ω u A v = ∫ x in A, η x v ∂μ) :
    opVariationVec Ω u = μ.withDensity fun x ↦ ‖η x‖ₑ := by
  rw [opVariationVec, derivMeasureVec_eq_withDensityᵥ hη h, Measure.variation_withDensityᵥ hη]

end BV
