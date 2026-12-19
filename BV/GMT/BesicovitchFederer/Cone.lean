/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Projections onto hyperplanes and cones around lines

For `v ≠ 0`, `projOrth v` is the orthogonal projection onto `v^⊥`, and `cone a r v s` is the set of
points `x` with `‖x - a‖ < r` whose distance from the line `a + ℝ v` is less than `s ‖x - a‖`
(Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, 15.12, with `V = ℝ v`).

## Main declarations

* `projOrth`, `norm_sq_eq_projOrth`, `lipschitzWith_projOrth`.
* `cone`, `projOrth_mem_ball_of_mem_cone`.
* `coneDensity`, `upperConeDensity`: `sup_{0<r<δ} (r s)^{-m} ℋ^m(A ∩ cone a r v s)` and its upper
  limit as `s → 0` (the quantities of Mattila 15.15 and 18.2–18.7).
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BV

/-- The orthogonal projection onto `v^⊥`. -/
def projOrth (v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (‖v‖ ^ 2)⁻¹ • (innerSL ℝ v).smulRight v

omit [FiniteDimensional ℝ E] in
theorem projOrth_apply (v x : E) : projOrth v x = x - (⟪v, x⟫ / ‖v‖ ^ 2) • v := by
  simp [projOrth, div_eq_inv_mul, smul_smul]

omit [FiniteDimensional ℝ E] in
theorem inner_projOrth (v x : E) : ⟪v, projOrth v x⟫ = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [projOrth_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
theorem projOrth_mem (v x : E) : projOrth v x ∈ (ℝ ∙ v)ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_projOrth v x)

omit [FiniteDimensional ℝ E] in
theorem projOrth_of_mem {v y : E} (hy : y ∈ (ℝ ∙ v)ᗮ) : projOrth v y = y := by
  rw [projOrth_apply, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy]
  simp

omit [FiniteDimensional ℝ E] in
theorem projOrth_self (v : E) : projOrth v v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [projOrth_apply, real_inner_self_eq_norm_sq, div_self (by positivity), one_smul, sub_self]

omit [FiniteDimensional ℝ E] in
/-- Pythagoras for the projection. -/
theorem norm_sq_eq_projOrth {v : E} (hv : v ≠ 0) (x : E) :
    ‖x‖ ^ 2 = ‖projOrth v x‖ ^ 2 + (⟪v, x⟫ / ‖v‖) ^ 2 := by
  have hx : x = projOrth v x + (⟪v, x⟫ / ‖v‖ ^ 2) • v := by rw [projOrth_apply]; abel
  have h0 : ⟪projOrth v x, (⟪v, x⟫ / ‖v‖ ^ 2) • v⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm v, inner_projOrth, mul_zero]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, h0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
theorem norm_projOrth_le (v x : E) : ‖projOrth v x‖ ≤ ‖x‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [projOrth_apply]
  have := norm_sq_eq_projOrth hv x
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg (⟪v, x⟫ / ‖v‖)])

omit [FiniteDimensional ℝ E] in
theorem lipschitzWith_projOrth (v : E) : LipschitzWith 1 (projOrth v) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact norm_projOrth_le v _

omit [FiniteDimensional ℝ E] in
theorem projOrth_smul {v : E} {c : ℝ} (hc : c ≠ 0) : projOrth (c • v) = projOrth v := by
  ext x
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [projOrth_apply, projOrth_apply, real_inner_smul_left, norm_smul, Real.norm_eq_abs, smul_smul,
    mul_pow, sq_abs]
  congr 2
  field_simp

/-- The cone of points `x` with `‖x - a‖ < r` and `dist (x - a, ℝ v) < s ‖x - a‖`. -/
def cone (a : E) (r : ℝ) (v : E) (s : ℝ) : Set E :=
  {x | ‖x - a‖ < r ∧ ‖projOrth v (x - a)‖ < s * ‖x - a‖}

omit [FiniteDimensional ℝ E] in
theorem isOpen_cone (a : E) (r : ℝ) (v : E) (s : ℝ) : IsOpen (cone a r v s) := by
  have hc : Continuous (projOrth v) := (projOrth v).continuous
  have h1 : Continuous fun x : E ↦ ‖x - a‖ :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  simp only [cone, ofPred_and]
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt
    (continuous_norm.comp (hc.comp (continuous_id.sub continuous_const))) (continuous_const.mul h1))

omit [FiniteDimensional ℝ E] in
theorem self_notMem_cone (a : E) (r : ℝ) (v : E) (s : ℝ) : a ∉ cone a r v s := by
  simp [cone]

omit [FiniteDimensional ℝ E] in
theorem cone_mono {a v : E} {r r' s s' : ℝ} (hr : r ≤ r') (hs : s ≤ s') :
    cone a r v s ⊆ cone a r' v s' := fun _ hx ↦
  ⟨hx.1.trans_le hr, hx.2.trans_le (mul_le_mul_of_nonneg_right hs (norm_nonneg _))⟩

omit [FiniteDimensional ℝ E] in
theorem projOrth_mem_ball_of_mem_cone {a v x : E} {r s : ℝ} (hs : 0 ≤ s) (hx : x ∈ cone a r v s) :
    projOrth v x ∈ ball (projOrth v a) (r * s) := by
  rw [mem_ball, dist_eq_norm, ← map_sub]
  calc ‖projOrth v (x - a)‖ < s * ‖x - a‖ := hx.2
    _ ≤ s * r := mul_le_mul_of_nonneg_left hx.1.le hs
    _ = r * s := mul_comm s r

section Density

variable [MeasurableSpace E] [BorelSpace E]

/-- `sup_{0<r<δ} (r s)^{-m} ℋ^m(A ∩ cone a r v s)`. -/
def coneDensity (m : ℕ) (A : Set E) (a v : E) (δ s : ℝ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo 0 δ, μH[(m : ℝ)] (A ∩ cone a r v s) / ENNReal.ofReal (r * s) ^ m

/-- `limsup_{s → 0+} sup_{0<r<δ} (r s)^{-m} ℋ^m(A ∩ cone a r v s)`. -/
def upperConeDensity (m : ℕ) (A : Set E) (a v : E) (δ : ℝ) : ℝ≥0∞ :=
  limsup (fun s ↦ coneDensity m A a v δ s) (𝓝[>] 0)

end Density

end BV
