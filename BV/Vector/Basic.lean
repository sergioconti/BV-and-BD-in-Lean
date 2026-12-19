/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Decomposition.PolarDecomp

/-!
# Vector-valued BV functions, componentwise

For `u : E → F` with `F` a finite-dimensional inner product space, `u ∈ BV(Ω; F)` means that the
components `⟪b_i, u⟫` in the standard orthonormal basis `b` of `F` are in `BV(Ω)`
(`MemBVVec`). The derivative `Du` is the vector measure with values in `E →L[ℝ] F` obtained by
assembling the `Du^i` (`derivMeasureVec`).

The total variation `|Du|` of the literature is taken with respect to the Euclidean (Frobenius) norm
of matrices; it is `totalVariationVec` in `BV.Vector.TotalVariation`, where `E` is an inner product
space. Here we consider the variation `opVariationVec` for the operator norm, which makes sense for
any normed space `E`. It is equivalent to `|Du|`, but in general smaller. We prove
`|Du^i| ≤ |Du|_op ≤ ∑ |Du^i|`, so `|Du|_op` is a finite measure with the same null sets as the
`|Du^i|`.

## Main declarations

* `vcomp`, `MemBVVec`, `derivMeasureVec`, `opVariationVec`.
* `memBVVec_iff_clm`, `memBVVec_iff_coord`: `u ∈ BV(Ω; F)` iff all scalar projections, or all
  coordinates (for `F = ℝ^ι`), are in `BV(Ω)`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace BV

variable (F) in
/-- The standard orthonormal basis of `F`. -/
abbrev vbasis : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F := stdOrthonormalBasis ℝ F

/-- The `i`-th component of `u` in the standard orthonormal basis. -/
def vcomp (u : E → F) (i : Fin (Module.finrank ℝ F)) : E → ℝ := fun x ↦ inner ℝ (vbasis F i) (u x)

theorem measurable_vcomp [MeasurableSpace F] [BorelSpace F] {u : E → F} (hu : Measurable u)
    (i : Fin (Module.finrank ℝ F)) : Measurable (vcomp u i) :=
  (innerSL ℝ (vbasis F i)).continuous.measurable.comp hu

variable (Ω) in
/-- `u ∈ BV(Ω; F)`: all components are in `BV(Ω)`. -/
def MemBVVec (u : E → F) : Prop := ∀ i, MemBV Ω (vcomp u i)

variable (F) in
/-- Embedding of the `i`-th component: `T ↦ (v ↦ T v • b_i)`. -/
def vemb (i : Fin (Module.finrank ℝ F)) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] F) :=
  (ContinuousLinearMap.smulRightL ℝ E F).flip (vbasis F i)

variable (Ω) in
/-- **The derivative `Du` of a vector-valued BV function**, a vector measure with values in
`E →L[ℝ] F`. -/
def derivMeasureVec (u : E → F) : VectorMeasure Ω (E →L[ℝ] F) :=
  ∑ i, (derivMeasure Ω (vcomp u i)).mapRangeL (vemb F i)

variable (Ω) in
/-- The total variation of `Du` with respect to the **operator norm** of `E →L[ℝ] F`. This is not
the usual `|Du|`, which is `totalVariationVec` (Frobenius norm). -/
def opVariationVec (u : E → F) : Measure Ω :=
  (derivMeasureVec Ω u).variation (V := E →L[ℝ] F)

theorem derivMeasureVec_apply (u : E → F) (A : Set Ω) :
    derivMeasureVec Ω u A = ∑ i, vemb F i (derivMeasure Ω (vcomp u i) A) := by
  rw [derivMeasureVec, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact VectorMeasure.mapRange_apply (f := (vemb F i).toAddMonoidHom) _ (vemb F i).continuous

theorem derivMeasureVec_apply_apply (u : E → F) (A : Set Ω) (v : E) :
    derivMeasureVec Ω u A v = ∑ i, lineDerivMeasure Ω (vcomp u i) v A • vbasis F i := by
  rw [derivMeasureVec_apply, sum_apply]
  simp [vemb]

/-- The `j`-th component of `Du` is `D(u^j)`. -/
theorem inner_derivMeasureVec_apply_apply (u : E → F) (A : Set Ω) (v : E)
    (j : Fin (Module.finrank ℝ F)) :
    inner ℝ (vbasis F j) (derivMeasureVec Ω u A v) = lineDerivMeasure Ω (vcomp u j) v A := by
  rw [derivMeasureVec_apply_apply, inner_sum]
  simp [inner_smul_right, orthonormal_iff_ite.1 (vbasis F).orthonormal, Finset.sum_ite_eq]

theorem norm_derivMeasure_comp_le (u : E → F) (A : Set Ω) (j : Fin (Module.finrank ℝ F)) :
    ‖derivMeasure Ω (vcomp u j) A‖ ≤ ‖derivMeasureVec Ω u A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [derivMeasure_apply_apply, ← inner_derivMeasureVec_apply_apply]
  calc ‖inner ℝ (vbasis F j) (derivMeasureVec Ω u A v)‖
      ≤ ‖vbasis F j‖ * ‖derivMeasureVec Ω u A v‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖derivMeasureVec Ω u A‖ * ‖v‖) := by
        rw [(vbasis F).orthonormal.1 j]
        gcongr
        exact (derivMeasureVec Ω u A).le_opNorm v
    _ = _ := by ring

theorem totalVariation_comp_le_op (u : E → F) (j : Fin (Module.finrank ℝ F)) :
    totalVariation Ω (vcomp u j) ≤ opVariationVec Ω u := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le (V := E →L[ℝ] ℝ) fun A _ ↦ ?_
  calc ‖derivMeasure Ω (vcomp u j) A‖ₑ ≤ ‖derivMeasureVec Ω u A‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_derivMeasure_comp_le u A j)
    _ ≤ opVariationVec Ω u A := VectorMeasure.eNorm_measure_le_variation _ _

theorem norm_vemb_apply_le (i : Fin (Module.finrank ℝ F)) (T : E →L[ℝ] ℝ) :
    ‖vemb F i T‖ ≤ ‖T‖ := by
  simp only [vemb, ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRightL_apply_apply]
  rw [ContinuousLinearMap.norm_smulRight_apply, (vbasis F).orthonormal.1 i, mul_one]

theorem opVariationVec_le (u : E → F) :
    opVariationVec Ω u ≤ ∑ i, totalVariation Ω (vcomp u i) := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le (V := E →L[ℝ] F) fun A _ ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply, derivMeasureVec_apply]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  calc ‖vemb F i (derivMeasure Ω (vcomp u i) A)‖ₑ ≤ ‖derivMeasure Ω (vcomp u i) A‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_vemb_apply_le i _)
    _ ≤ totalVariation Ω (vcomp u i) A := VectorMeasure.eNorm_measure_le_variation _ _

instance (u : E → F) : IsFiniteMeasure (opVariationVec Ω u) :=
  isFiniteMeasure_of_le _ (opVariationVec_le u)

theorem opVariationVec_eq_zero_iff (u : E → F) (B : Set Ω) :
    opVariationVec Ω u B = 0 ↔ ∀ i, totalVariation Ω (vcomp u i) B = 0 := by
  constructor
  · intro h i
    exact le_antisymm (((totalVariation_comp_le_op u i) B).trans h.le) bot_le
  · intro h
    refine le_antisymm ?_ bot_le
    refine (opVariationVec_le u B).trans ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp [h]

/-- Basis-free characterization of `BV(Ω; F)`: all scalar projections are in `BV(Ω)`. -/
theorem memBVVec_iff_clm {u : E → F} :
    MemBVVec Ω u ↔ ∀ ℓ : F →L[ℝ] ℝ, MemBV Ω (fun x ↦ ℓ (u x)) := by
  constructor
  · intro h ℓ
    have hu : (fun x ↦ ℓ (u x)) = ∑ i, ℓ (vbasis F i) • vcomp u i := by
      ext x
      have := (vbasis F).sum_repr' (u x)
      conv_lhs => rw [← this]
      simp [vcomp, map_sum, mul_comm]
    rw [hu]
    exact memBV_finsetSum _ _ fun i _ ↦ h i
  · intro h i
    exact h (innerSL ℝ (vbasis F i))

/-- `u ∈ BV(Ω; ℝ^ι)` iff all coordinates `x ↦ u x i` are in `BV(Ω)`. -/
theorem memBVVec_iff_coord {ι : Type*} [Fintype ι] {u : E → EuclideanSpace ℝ ι} :
    MemBVVec Ω u ↔ ∀ i, MemBV Ω (fun x ↦ u x i) := by
  classical
  rw [memBVVec_iff_clm]
  refine ⟨fun h i ↦ h (EuclideanSpace.proj i), fun h ℓ ↦ ?_⟩
  have he : (fun x ↦ ℓ (u x)) = ∑ i, ℓ (EuclideanSpace.single i 1) • fun x ↦ u x i := by
    funext x
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (u x)]
    simp [map_sum, mul_comm]
  rw [he]
  exact memBV_finsetSum _ _ fun i _ ↦ h i

end BV
