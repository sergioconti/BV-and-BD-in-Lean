/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.GraphRectifiable
import BV.GMT.BesicovitchFederer.Hyperplane

/-!
# The Hausdorff measure of a Lipschitz graph in a ball

Let `Γ = lipGraph e g` with `‖e‖ = 1`, `g` `L`-Lipschitz, and `m + 1 = dim E`. Then
`ℋ^m(Γ ∩ B_r(x)) ≤ (1 + L)^m 2^m r^m` for every ball, and `ℋ^m(Γ ∩ B_r(x)) ≥ 2^m (r / (1 + L))^m`
for `x ∈ Γ`. Here `ℋ^m` is Mathlib's unnormalized Hausdorff measure, for which a ball of radius
`ρ` in a hyperplane has measure `2^m ρ^m`.

## Proof

`F(y) = P y + g(P y) e`, with `P` the orthogonal projection onto `e^⊥`, is `(1 + L)`-Lipschitz and
fixes `Γ`, so `Γ ∩ B_r(x) ⊆ F(e^⊥ ∩ B_r(P x))`. Conversely `P` is `1`-Lipschitz and maps
`Γ ∩ B_r(x)` onto a set containing `e^⊥ ∩ B_{r/(1+L)}(P x)` if `x ∈ Γ`.

## Main declarations

* `graphLift`: the map `F`; `graphLift_of_mem`, `lipschitzWith_graphLift`.
* `hausdorffMeasure_lipGraph_inter_ball_le`: the upper bound.
* `le_hausdorffMeasure_lipGraph_inter_ball`: the lower bound.
* `isFiniteMeasureOnCompacts_restrict_lipGraph`: `ℋ^m ⌞ Γ` is locally finite.
-/

open MeasureTheory Set Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {e : E} {g : E → ℝ} {L : ℝ≥0} {m : ℕ}

/-- The point `P y + g(P y) e` of the graph above the projection `P y` of `y` onto `e^⊥`. -/
def graphLift (e : E) (g : E → ℝ) (y : E) : E := projOrth e y + g (projOrth e y) • e

theorem graphLift_of_mem (he : ‖e‖ = 1) {y : E} (hy : y ∈ lipGraph e g) : graphLift e g y = y := by
  have h : ⟪e, y⟫ = g (projOrth e y) := sub_eq_zero.1 hy
  rw [graphLift, ← h, projOrth_apply, he, one_pow, div_one, sub_add_cancel]

theorem graphLift_projOrth (y : E) : graphLift e g (projOrth e y) = graphLift e g y := by
  simp only [graphLift, projOrth_of_mem (projOrth_mem e y)]

theorem projOrth_graphLift (y : E) : projOrth e (graphLift e g y) = projOrth e y := by
  rw [graphLift, map_add, map_smul, projOrth_self, smul_zero, add_zero,
    projOrth_of_mem (projOrth_mem e y)]

theorem graphLift_mem (he : ‖e‖ = 1) (y : E) : graphLift e g y ∈ lipGraph e g := by
  change graphHeight e g _ = 0
  rw [graphHeight, projOrth_graphLift, graphLift, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one,
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (projOrth_mem e y), zero_add, sub_self]

theorem lipschitzWith_graphLift (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    LipschitzWith (1 + L) (graphLift e g) := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  have hP : dist (projOrth e y) (projOrth e y') ≤ dist y y' := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact norm_projOrth_le e _
  calc dist (graphLift e g y) (graphLift e g y')
      ≤ dist (projOrth e y) (projOrth e y') +
          dist (g (projOrth e y) • e) (g (projOrth e y') • e) := dist_add_add_le _ _ _ _
    _ ≤ dist y y' + L * dist y y' := by
        gcongr
        rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one]
        rw [← dist_eq_norm]
        exact (hg.dist_le_mul _ _).trans (by gcongr)
    _ = ((1 + L : ℝ≥0) : ℝ) * dist y y' := by push_cast; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Upper bound**: `ℋ^m(Γ ∩ B_r(x)) ≤ (1 + L)^m 2^m r^m`. -/
theorem hausdorffMeasure_lipGraph_inter_ball_le (hm : m + 1 = finrank ℝ E) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) (x : E) {r : ℝ} (hr : 0 < r) :
    μH[(m : ℝ)] (lipGraph e g ∩ ball x r) ≤
      ((1 + L : ℝ≥0) : ℝ≥0∞) ^ m * (2 ^ m * ENNReal.ofReal r ^ m) := by
  have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
  have hsub : lipGraph e g ∩ ball x r ⊆ graphLift e g '' (ball (projOrth e x) r ∩ (ℝ ∙ e)ᗮ) := by
    rintro y ⟨hy, hyx⟩
    refine ⟨projOrth e y, ⟨?_, projOrth_mem e y⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, ← map_sub]
      exact (norm_projOrth_le e _).trans_lt (by rwa [← dist_eq_norm])
    · rw [graphLift_projOrth, graphLift_of_mem he hy]
  calc μH[(m : ℝ)] (lipGraph e g ∩ ball x r)
      ≤ μH[(m : ℝ)] (graphLift e g '' (ball (projOrth e x) r ∩ (ℝ ∙ e)ᗮ)) := measure_mono hsub
    _ ≤ ((1 + L : ℝ≥0) : ℝ≥0∞) ^ (m : ℝ) * μH[(m : ℝ)] (ball (projOrth e x) r ∩ (ℝ ∙ e)ᗮ) :=
        (lipschitzWith_graphLift he hg).hausdorffMeasure_image_le (Nat.cast_nonneg m) _
    _ ≤ _ := by
        rw [ENNReal.rpow_natCast]
        gcongr
        exact (hausdorffMeasure_ball_inter_orthogonal_le hm he0 _ hr)

/-- **Lower bound**: `ℋ^m(Γ ∩ B_r(x)) ≥ 2^m (r / (1 + L))^m` for `x ∈ Γ`. -/
theorem le_hausdorffMeasure_lipGraph_inter_ball (hm : m + 1 = finrank ℝ E) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) {x : E} (hx : x ∈ lipGraph e g) {r : ℝ} (hr : 0 < r) :
    2 ^ m * ENNReal.ofReal (r / (1 + L)) ^ m ≤ μH[(m : ℝ)] (lipGraph e g ∩ ball x r) := by
  have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
  have hL : (0 : ℝ) < 1 + L := by positivity
  have hsub : ball (projOrth e x) (r / (1 + L)) ∩ (ℝ ∙ e)ᗮ ⊆
      projOrth e '' (lipGraph e g ∩ ball x r) := by
    rintro w ⟨hw, hwe⟩
    refine ⟨graphLift e g w, ⟨graphLift_mem he w, ?_⟩, by
      rw [projOrth_graphLift, projOrth_of_mem hwe]⟩
    have h1 : graphLift e g (projOrth e x) = x := by
      rw [graphLift_projOrth, graphLift_of_mem he hx]
    rw [mem_ball, ← h1]
    calc dist (graphLift e g w) (graphLift e g (projOrth e x))
        ≤ ((1 + L : ℝ≥0) : ℝ) * dist w (projOrth e x) :=
          (lipschitzWith_graphLift he hg).dist_le_mul _ _
      _ < (1 + L) * (r / (1 + L)) := by
          push_cast
          exact mul_lt_mul_of_pos_left (mem_ball.1 hw) hL
      _ = r := mul_div_cancel₀ _ hL.ne'
  have hlip : LipschitzWith 1 (projOrth e) :=
    LipschitzWith.of_dist_le_mul fun y y' ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact norm_projOrth_le e _
  rw [← hausdorffMeasure_ball_inter_orthogonal hm he0 (projOrth_mem e x) (div_pos hr hL)]
  calc μH[(m : ℝ)] (ball (projOrth e x) (r / (1 + L)) ∩ (ℝ ∙ e)ᗮ)
      ≤ μH[(m : ℝ)] (projOrth e '' (lipGraph e g ∩ ball x r)) := measure_mono hsub
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (m : ℝ) * μH[(m : ℝ)] (lipGraph e g ∩ ball x r) :=
        hlip.hausdorffMeasure_image_le (Nat.cast_nonneg m) _
    _ = _ := by simp

/-- `ℋ^m ⌞ Γ` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_restrict_lipGraph (hm : m + 1 = finrank ℝ E) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) :
    IsFiniteMeasureOnCompacts (μH[(m : ℝ)].restrict (lipGraph e g)) := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 0
  rw [Measure.restrict_apply hK.measurableSet]
  have hsub : K ∩ lipGraph e g ⊆ lipGraph e g ∩ ball 0 r := fun x hx ↦ ⟨hx.2, hKr hx.1⟩
  refine (measure_mono hsub).trans_lt ((hausdorffMeasure_lipGraph_inter_ball_le hm he hg 0
    hr).trans_lt ?_)
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))

end BV
