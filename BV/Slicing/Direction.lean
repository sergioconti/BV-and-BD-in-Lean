/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Slicing.Basic
import BV.ForMathlib.OrthogonalSplit

/-!
# Slices in direction of a unit vector

The direction of the slices given by `dirEquiv` (`ForMathlib/OrthogonalSplit.lean`) is `v`.

## Main declarations

* `sliceDir_dirEquiv`.
* `BV.Euclidean.lineEquiv`, `BV.Euclidean.lineSlice`: on `ℝⁿ`, the isomorphism
  `(y, t) ↦ J y + t v` of `ℝ^{n-1} × ℝ` and `ℝⁿ`, and the slices `{t | J y + t v ∈ Ω}`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology Module
open scoped Distributions ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace BV

variable (J : W →ₗᵢ[ℝ] E) {v : E} (hv : ‖v‖ = 1) (hJ : ∀ y, ⟪J y, v⟫ = 0)
  (hdim : finrank ℝ W + 1 = finrank ℝ E)

theorem sliceDir_dirEquiv : sliceDir (dirEquiv J hv hJ hdim) = v := by
  rw [sliceDir, dirEquiv_apply]; simp

namespace Euclidean

variable {n m : ℕ} (hm : m + 1 = n) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
  (J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (hJ : ∀ y, ⟪J y, v⟫ = 0)

/-- The isomorphism `(y, t) ↦ J y + t v` of `ℝ^{n-1} × ℝ` and `ℝⁿ`, for a unit vector `v` and an
isometry `J` of `ℝ^{n-1}` onto `v^⊥` (which exists by `exists_isometry_orthogonal`). -/
def lineEquiv : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  dirEquiv J hv hJ (by simpa using hm)

/-- The open set `{t | J y + t v ∈ Ω}`. -/
def lineSlice (Ω : Opens (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin m)) : Opens ℝ :=
  sliceOpens (lineEquiv hm hv J hJ) Ω y

theorem mem_lineSlice {Ω : Opens (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin m)}
    {t : ℝ} : t ∈ lineSlice hm hv J hJ Ω y ↔ J y + t • v ∈ Ω := Iff.rfl

end Euclidean

end BV
