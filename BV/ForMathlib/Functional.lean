/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous linear functionals

## Main declarations

* `ContinuousLinearMap.nontrivial_of_ne_zero`: the domain of a nonzero continuous linear map is
  nontrivial.
* `ContinuousLinearMap.tendsto_iff_forall_apply`: in finite dimension, functionals converge in norm
  iff they converge on every vector.
-/

open Filter Topology Module

namespace ContinuousLinearMap

/-- The domain of a nonzero continuous linear map is nontrivial. -/
theorem nontrivial_of_ne_zero {𝕜 E F : Type*} [Semiring 𝕜] [TopologicalSpace E]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
    {f : E →L[𝕜] F} (hf : f ≠ 0) : Nontrivial E := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hf (ContinuousLinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, zero_apply])

/-- In finite dimension, a family of functionals converges in norm iff it converges on every
vector. -/
theorem tendsto_iff_forall_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {α : Type*} {l : Filter α} {g : α → E →L[ℝ] ℝ} {ν : E →L[ℝ] ℝ} :
    Tendsto g l (𝓝 ν) ↔ ∀ v, Tendsto (fun a ↦ g a v) l (𝓝 (ν v)) := by
  refine ⟨fun h v ↦ ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto ν).comp h, fun h ↦ ?_⟩
  set b := Module.finBasis ℝ E
  let Φ : (E →L[ℝ] ℝ) →ₗ[ℝ] (Fin (finrank ℝ E) → ℝ) :=
    LinearMap.pi fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (b i)).toLinearMap
  have hΦ : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun μ hμ ↦ ContinuousLinearMap.coe_injective ?_
    refine b.ext fun i ↦ ?_
    simpa [Φ] using congr_fun hμ i
  rw [(LinearMap.isClosedEmbedding_of_injective hΦ).isEmbedding.tendsto_nhds_iff, tendsto_pi_nhds]
  exact fun i ↦ h (b i)

end ContinuousLinearMap
