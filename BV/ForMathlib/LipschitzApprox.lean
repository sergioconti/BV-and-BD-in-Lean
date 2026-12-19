/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Smooth approximation of Lipschitz functions

## Main declarations

* `LipschitzWith.exists_contDiff_approx`: a Lipschitz function on a finite-dimensional space is a
  uniform limit of smooth functions with the same Lipschitz constant.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal Convolution

noncomputable section

namespace BV

/-- A real-valued `L`-Lipschitz function on a finite-dimensional space can be approximated
uniformly by smooth `L`-Lipschitz functions. -/
theorem _root_.LipschitzWith.exists_contDiff_approx {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {r : F → ℝ} {L : ℝ≥0} (hr : LipschitzWith L r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : F → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) R ∧ LipschitzWith L R ∧
      ∀ y, |R y - r y| ≤ δ := by
  borelize F
  set μ : Measure F := Measure.addHaar
  set ε : ℝ := δ / (L + 1) with hε
  have hε0 : 0 < ε := by positivity
  set ρ : ContDiffBump (0 : F) := ⟨ε / 2, ε, half_pos hε0, half_lt_self hε0⟩ with hρ
  have hloc : LocallyIntegrable r μ := hr.continuous.locallyIntegrable
  set R : F → ℝ := (ρ.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] r with hR
  have hRa : ∀ x, R x = ∫ t, ρ.normed μ t * r (x - t) ∂μ := fun x ↦ rfl
  have hint : ∀ x, Integrable (fun t ↦ ρ.normed μ t * r (x - t)) μ := fun x ↦ by
    refine Continuous.integrable_of_hasCompactSupport
      (ρ.continuous_normed.mul (hr.continuous.comp (continuous_const.sub continuous_id))) ?_
    exact ρ.hasCompactSupport_normed.mul_right
  refine ⟨R, ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed hloc,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun y ↦ ?_⟩
  · rw [hRa, hRa, Real.dist_eq, ← integral_sub (hint x) (hint y), ← Real.norm_eq_abs]
    have h1 : ∀ t, ‖ρ.normed μ t * r (x - t) - ρ.normed μ t * r (y - t)‖ ≤
        ρ.normed μ t * (L * dist x y) := fun t ↦ by
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
      refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed t)
      have := hr.dist_le_mul (x - t) (y - t)
      rwa [dist_sub_right, Real.dist_eq] at this
    refine (norm_integral_le_of_norm_le (ρ.integrable_normed.mul_const _) (ae_of_all _ h1)).trans ?_
    rw [integral_mul_const, ρ.integral_normed, one_mul]
  · rw [← Real.dist_eq]
    refine ContDiffBump.dist_normed_convolution_le hr.continuous.aestronglyMeasurable
      fun x hx ↦ ?_
    refine (hr.dist_le_mul x y).trans ?_
    have hx' : dist x y ≤ ε := (mem_ball.1 hx).le
    calc (L : ℝ) * dist x y ≤ (L + 1) * ε := by gcongr; linarith
      _ = δ := by rw [hε]; field_simp

end BV
