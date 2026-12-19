/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Splitting off a direction

For a unit vector `v` and a linear isometry `J` of `W` onto `v^⊥`, the map `(y, t) ↦ J y + t v` is a
measure-preserving isomorphism `W × ℝ ≃ E`.

## Main declarations

* `dirEquiv`, `measurePreserving_dirEquiv`.
* `exists_isometry_orthogonal`: such a `J` exists for every unit vector.
-/

open MeasureTheory Module
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace BV

variable (J : W →ₗᵢ[ℝ] E) {v : E} (hv : ‖v‖ = 1) (hJ : ∀ y, ⟪J y, v⟫ = 0)
  (hdim : finrank ℝ W + 1 = finrank ℝ E)

/-- `(y, t) ↦ J y + t v` as a linear map. -/
def dirLin (v : E) : (W × ℝ) →ₗ[ℝ] E :=
  J.toLinearMap.coprod (LinearMap.toSpanSingleton ℝ E v)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem dirLin_apply (z : W × ℝ) : dirLin J v z = J z.1 + z.2 • v := rfl

include hv hJ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem norm_sq_dirLin (z : W × ℝ) : ‖dirLin J v z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [dirLin_apply, norm_add_sq_real, real_inner_smul_right, hJ, J.norm_map, norm_smul, hv]
  simp

/-- `(y, t) ↦ J y + t v` as an isometry for the Euclidean norm of the product. -/
def dirIsometry : WithLp 2 (W × ℝ) ≃ₗᵢ[ℝ] E :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := (dirLin J v).comp (WithLp.linearEquiv 2 ℝ (W × ℝ)).toLinearMap
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        exact norm_sq_dirLin J hv hJ _ }
    (by
      rw [(WithLp.linearEquiv 2 ℝ (W × ℝ)).finrank_eq, finrank_prod, finrank_self]
      exact hdim)

/-- `(y, t) ↦ J y + t v` as a continuous linear equivalence. -/
def dirEquiv : (W × ℝ) ≃L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).symm.trans
    (dirIsometry J hv hJ hdim).toContinuousLinearEquiv

@[simp]
theorem dirEquiv_apply (y : W) (t : ℝ) : dirEquiv J hv hJ hdim (y, t) = J y + t • v := rfl

theorem measurePreserving_dirEquiv [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W]
    [BorelSpace W] : MeasurePreserving (dirEquiv J hv hJ hdim) (volume : Measure (W × ℝ))
      (volume : Measure E) :=
  (dirIsometry J hv hJ hdim).measurePreserving.comp
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod W ℝ).symm

omit hJ in
/-- For each unit vector there is an isometry of `ℝ^{n-1}` onto `v^⊥`. -/
theorem exists_isometry_orthogonal {m : ℕ} (hm : m + 1 = finrank ℝ E) :
    ∃ J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E, ∀ y, ⟪J y, v⟫ = 0 := by
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  have : Fact (finrank ℝ E = m + 1) := ⟨hm.symm⟩
  have h1 : finrank ℝ (ℝ ∙ v)ᗮ = m := Submodule.finrank_orthogonal_span_singleton hv0
  refine ⟨(ℝ ∙ v)ᗮ.subtypeₗᵢ.comp
    ((stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).reindex (finCongr h1)).repr.symm.toLinearIsometry,
    fun y ↦ ?_⟩
  rw [real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (Subtype.prop _)

end BV
