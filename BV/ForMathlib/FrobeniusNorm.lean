/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# The Frobenius norm of a linear map

For finite-dimensional inner product spaces `E`, `F` the norm of `E →L[ℝ] F` in Mathlib is the
operator norm. Here the Frobenius (Euclidean, Hilbert–Schmidt) norm `(∑ |T e_i|²)^{1/2}` is defined,
through the embedding `frobCLM : T ↦ (T e_i)_i` in an `ℓ²` sum of copies of `F`.

## Main declarations

* `frobCLM`, `frobNorm`.
* `frobNorm_sq_eq_sum`, `frobNorm_sq_eq_sum_sum`: the norm in terms of any orthonormal bases.
* `norm_le_frobNorm`, `frobNorm_le_sqrt_min_mul_norm`: comparison with the operator norm.
* `frobNorm_smulRight`: the two norms agree on maps of rank one.
* `frobNorm_eq_norm`: the two norms agree on linear functionals.
* `frobNorm_sq_eq_matrix`: on `ℝⁿ → ℝᵐ`, `|T|_F² = ∑ T_{ij}²`.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace BV

variable (E F) in
/-- The linear maps `E →L[ℝ] F`, embedded in the `ℓ²` sum of copies of `F` by `T ↦ (T e_i)_i`. -/
def frobCLM : (E →L[ℝ] F) →L[ℝ] PiLp 2 fun _ : Fin (finrank ℝ E) ↦ F :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (finrank ℝ E) ↦ F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ F (stdOrthonormalBasis ℝ E i))

@[simp]
theorem frobCLM_apply (T : E →L[ℝ] F) (i : Fin (finrank ℝ E)) :
    frobCLM E F T i = T (stdOrthonormalBasis ℝ E i) := rfl

/-- The Frobenius norm `(∑ |T e_i|²)^{1/2}`. -/
def frobNorm (T : E →L[ℝ] F) : ℝ := ‖frobCLM E F T‖

theorem frobNorm_nonneg (T : E →L[ℝ] F) : 0 ≤ frobNorm T := norm_nonneg _

theorem continuous_frobNorm : Continuous (frobNorm : (E →L[ℝ] F) → ℝ) :=
  (frobCLM E F).continuous.norm

theorem measurable_frobNorm : Measurable (frobNorm : (E →L[ℝ] F) → ℝ) :=
  continuous_frobNorm.measurable

theorem frobNorm_smul (c : ℝ) (T : E →L[ℝ] F) : frobNorm (c • T) = |c| * frobNorm T := by
  rw [frobNorm, map_smul, norm_smul, Real.norm_eq_abs, frobNorm]

theorem frobNorm_sq (T : E →L[ℝ] F) :
    frobNorm T ^ 2 = ∑ i, ‖T (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
  rw [frobNorm, PiLp.norm_sq_eq_of_L2]
  rfl

/-- `|T x| ≤ |T|_F |x|`. -/
theorem norm_apply_le_frobNorm (T : E →L[ℝ] F) (x : E) : ‖T x‖ ≤ frobNorm T * ‖x‖ := by
  set b := stdOrthonormalBasis ℝ E
  have h1 : T x = ∑ i, ⟪b i, x⟫ • T (b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp
  have h2 : ‖T x‖ ≤ ∑ i, ‖⟪b i, x⟫‖ * ‖T (b i)‖ := by
    rw [h1]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_smul _ _).le)
  refine h2.trans (abs_le_of_sq_le_sq' ?_ (mul_nonneg (frobNorm_nonneg T) (norm_nonneg x))).2
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  rw [b.sum_sq_norm_inner_right x, mul_pow, frobNorm_sq, mul_comm]

/-- The operator norm is at most the Frobenius norm. -/
theorem norm_le_frobNorm (T : E →L[ℝ] F) : ‖T‖ ≤ frobNorm T :=
  T.opNorm_le_bound (frobNorm_nonneg T) (norm_apply_le_frobNorm T)

theorem frobNorm_eq_zero_iff {T : E →L[ℝ] F} : frobNorm T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ norm_le_zero_iff.1 ((norm_le_frobNorm T).trans h.le), fun h ↦ ?_⟩
  rw [h, frobNorm, map_zero, norm_zero]

section Basis

variable [FiniteDimensional ℝ F]

/-- `|T|_F² = ∑ |T* f_j|²`. -/
theorem frobNorm_sq_eq_sum_adjoint {κ : Type*} [Fintype κ] (c : OrthonormalBasis κ ℝ F)
    (T : E →L[ℝ] F) : frobNorm T ^ 2 = ∑ j, ‖T.adjoint (c j)‖ ^ 2 := by
  have h1 : ∀ i, ‖T (stdOrthonormalBasis ℝ E i)‖ ^ 2 =
      ∑ j, ‖⟪T.adjoint (c j), stdOrthonormalBasis ℝ E i⟫‖ ^ 2 := fun i ↦ by
    rw [← c.sum_sq_norm_inner_right]
    simp only [ContinuousLinearMap.adjoint_inner_left]
  rw [frobNorm_sq]
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left _

/-- **The Frobenius norm does not depend on the orthonormal basis**: `|T|_F² = ∑ |T e_i|²`. -/
theorem frobNorm_sq_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] F) :
    frobNorm T ^ 2 = ∑ i, ‖T (b i)‖ ^ 2 := by
  set c := stdOrthonormalBasis ℝ F
  have h1 : ∀ i, ‖T (b i)‖ ^ 2 = ∑ j, ‖⟪T.adjoint (c j), b i⟫‖ ^ 2 := fun i ↦ by
    rw [← c.sum_sq_norm_inner_right]
    simp only [ContinuousLinearMap.adjoint_inner_left]
  rw [frobNorm_sq_eq_sum_adjoint c]
  simp only [h1]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun j _ ↦ b.sum_sq_norm_inner_left _).symm

/-- The Frobenius norm is the Euclidean norm of the matrix of `T` in orthonormal bases. -/
theorem frobNorm_sq_eq_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℝ E)
    (c : OrthonormalBasis κ ℝ F) (T : E →L[ℝ] F) :
    frobNorm T ^ 2 = ∑ i, ∑ j, ⟪c j, T (b i)⟫ ^ 2 := by
  rw [frobNorm_sq_eq_sum b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← c.sum_sq_norm_inner_right]
  simp

/-- `|T|_F ≤ min(dim E, dim F)^{1/2} ‖T‖`. -/
theorem frobNorm_le_sqrt_min_mul_norm (T : E →L[ℝ] F) :
    frobNorm T ≤ √(min (finrank ℝ E) (finrank ℝ F) : ℕ) * ‖T‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rcases min_choice (finrank ℝ E) (finrank ℝ F) with h | h <;> rw [h]
  · rw [frobNorm_sq]
    refine (Finset.sum_le_sum fun i _ ↦ ?_ : _ ≤ ∑ _i : Fin (finrank ℝ E), ‖T‖ ^ 2).trans
      (by simp)
    gcongr
    simpa using T.le_opNorm (stdOrthonormalBasis ℝ E i)
  · rw [frobNorm_sq_eq_sum_adjoint (stdOrthonormalBasis ℝ F)]
    refine (Finset.sum_le_sum fun i _ ↦ ?_ : _ ≤ ∑ _i : Fin (finrank ℝ F), ‖T‖ ^ 2).trans
      (by simp)
    gcongr
    simpa using T.adjoint.le_opNorm (stdOrthonormalBasis ℝ F i)

end Basis

/-- **The Frobenius and the operator norm agree on maps of rank one** `x ↦ ℓ(x) a`. -/
theorem frobNorm_smulRight (ℓ : E →L[ℝ] ℝ) (a : F) : frobNorm (ℓ.smulRight a) = ‖ℓ‖ * ‖a‖ := by
  refine le_antisymm ?_ ?_
  · refine (abs_le_of_sq_le_sq' (le_of_eq ?_) (by positivity)).2
    obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective ℓ
    rw [frobNorm_sq, LinearIsometryEquiv.norm_map, mul_pow,
      ← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_pow,
      InnerProductSpace.toDual_apply_apply]
  · rw [← ContinuousLinearMap.norm_smulRight_apply]; exact norm_le_frobNorm _

/-- The Frobenius norm of a linear functional is its operator norm, the norm of the gradient. -/
theorem frobNorm_eq_norm (ℓ : E →L[ℝ] ℝ) : frobNorm ℓ = ‖ℓ‖ := by
  have h : ℓ = ℓ.smulRight (1 : ℝ) := by ext x; simp
  conv_lhs => rw [h]
  rw [frobNorm_smulRight]; simp

/-- `frobNorm` is the Euclidean norm of the matrix: `|T|_F² = ∑ T_{ij}²`. -/
theorem frobNorm_sq_eq_matrix {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    frobNorm T ^ 2 = ∑ j, ∑ i, T (EuclideanSpace.single j 1) i ^ 2 := by
  rw [frobNorm_sq_eq_sum_sum (EuclideanSpace.basisFun (Fin n) ℝ) (EuclideanSpace.basisFun _ ℝ)]
  simp [EuclideanSpace.inner_single_left]

end BV
