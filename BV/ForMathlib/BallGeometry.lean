/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Module

/-!
# Radial retraction onto a ball and radial inversion

For a ball `B_r(x)` in a normed space, `ballRetr x r` is the identity on `B̄_r(x)` and the inversion
`y ↦ x + r² (y - x)/‖y - x‖²` outside. It is `3`-Lipschitz for every norm. The inversion
`ballInv x r` is `12`-Lipschitz on `{z | r/2 ≤ ‖z - x‖}`.

## Main declarations

* `ballRetr x r`, `ballInv x r`: the retraction and the inversion.
* `lipschitzWith_ballRetr`, `lipschitzOnWith_ballInv`: the Lipschitz bounds.
-/

open Metric Set
open scoped NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace BV

/-- Radial retraction onto the closed ball `B̄_r(x)`, inverting the exterior. -/
def ballRetr (x : E) (r : ℝ) (y : E) : E := x + (r ^ 2 / (max r ‖y - x‖) ^ 2) • (y - x)

/-- Inversion in the sphere `∂B_r(x)`. -/
def ballInv (x : E) (r : ℝ) (z : E) : E := x + (r ^ 2 / ‖z - x‖ ^ 2) • (z - x)

theorem ballRetr_of_mem_closedBall {x y : E} {r : ℝ} (hr : 0 < r) (hy : y ∈ closedBall x r) :
    ballRetr x r y = y := by
  have h : ‖y - x‖ ≤ r := by simpa [dist_eq_norm] using hy
  simp [ballRetr, max_eq_left h, hr.ne']

theorem ballRetr_of_lt {x y : E} {r : ℝ} (hy : r < ‖y - x‖) : ballRetr x r y = ballInv x r y := by
  simp [ballRetr, ballInv, max_eq_right hy.le]

theorem norm_ballInv_sub {x z : E} {r : ℝ} (hr : 0 < r) (hz : z ≠ x) :
    ‖ballInv x r z - x‖ = r ^ 2 / ‖z - x‖ := by
  have hn : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  simp only [ballInv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  field_simp

theorem norm_ballRetr_sub_le {x : E} {r : ℝ} (hr : 0 < r) (y : E) : ‖ballRetr x r y - x‖ ≤ r := by
  simp only [ballRetr, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have ht : 0 < max r ‖y - x‖ := lt_max_of_lt_left hr
  rw [abs_of_nonneg (by positivity)]
  have h1 : r ≤ max r ‖y - x‖ := le_max_left _ _
  have h2 : ‖y - x‖ ≤ max r ‖y - x‖ := le_max_right _ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (y - x), mul_le_mul h1 h2 (norm_nonneg _) ht.le]

theorem ballInv_ballInv {x z : E} {r : ℝ} (hr : 0 < r) : ballInv x r (ballInv x r z) = z := by
  by_cases hz : z = x
  · subst hz; simp [ballInv]
  have hn : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have h := norm_ballInv_sub hr hz
  simp only [ballInv, add_sub_cancel_left] at h ⊢
  rw [h, smul_smul]
  have : r ^ 2 / (r ^ 2 / ‖z - x‖) ^ 2 * (r ^ 2 / ‖z - x‖ ^ 2) = 1 := by
    field_simp
  rw [this, one_smul]; abel

/-- The key estimate behind both Lipschitz bounds. -/
theorem norm_radial_sub_le {x y z : E} {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (_hya : ‖y - x‖ ≤ a) (hzb : ‖z - x‖ ≤ b) (hab : |b - a| ≤ ‖y - z‖) :
    ‖(r ^ 2 / a ^ 2) • (y - x) - (r ^ 2 / b ^ 2) • (z - x)‖ ≤
      (r ^ 2 / a ^ 2 + r ^ 2 * (1 / (a * b) + 1 / a ^ 2)) * ‖y - z‖ := by
  have e : (r ^ 2 / a ^ 2) • (y - x) - (r ^ 2 / b ^ 2) • (z - x) =
      (r ^ 2 / a ^ 2) • (y - z) + (r ^ 2 * (1 / a ^ 2 - 1 / b ^ 2)) • (z - x) := by
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(r ^ 2 / a ^ 2) • (y - z)‖ = r ^ 2 / a ^ 2 * ‖y - z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(r ^ 2 * (1 / a ^ 2 - 1 / b ^ 2)) • (z - x)‖ ≤
      r ^ 2 * (1 / (a * b) + 1 / a ^ 2) * ‖y - z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hq : |1 / a ^ 2 - 1 / b ^ 2| = |b - a| * (a + b) / (a ^ 2 * b ^ 2) := by
      rw [show 1 / a ^ 2 - 1 / b ^ 2 = (b - a) * (b + a) / (a ^ 2 * b ^ 2) by field_simp; ring,
        abs_div, abs_mul, abs_of_pos (by positivity : 0 < b + a),
        abs_of_pos (by positivity : 0 < a ^ 2 * b ^ 2), add_comm b a]
    rw [hq]
    have : |b - a| * (a + b) / (a ^ 2 * b ^ 2) * ‖z - x‖ ≤
        (1 / (a * b) + 1 / a ^ 2) * ‖y - z‖ := by
      calc |b - a| * (a + b) / (a ^ 2 * b ^ 2) * ‖z - x‖
          ≤ |b - a| * (a + b) / (a ^ 2 * b ^ 2) * b := by gcongr
        _ = |b - a| * (1 / (a * b) + 1 / a ^ 2) := by field_simp
        _ ≤ ‖y - z‖ * (1 / (a * b) + 1 / a ^ 2) := by gcongr
        _ = _ := mul_comm _ _
    calc r ^ 2 * (|b - a| * (a + b) / (a ^ 2 * b ^ 2)) * ‖z - x‖
        = r ^ 2 * (|b - a| * (a + b) / (a ^ 2 * b ^ 2) * ‖z - x‖) := by ring
      _ ≤ r ^ 2 * ((1 / (a * b) + 1 / a ^ 2) * ‖y - z‖) := by gcongr
      _ = _ := by ring
  rw [h1]
  linarith

theorem lipschitzWith_ballRetr {x : E} {r : ℝ} (hr : 0 < r) : LipschitzWith 3 (ballRetr x r) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  have hty : r ≤ max r ‖y - x‖ := le_max_left _ _
  have htz : r ≤ max r ‖z - x‖ := le_max_left _ _
  have hab : |max r ‖z - x‖ - max r ‖y - x‖| ≤ ‖y - z‖ := by
    rw [max_comm r, max_comm r]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show z - x - (y - x) = -(y - z) by abel, norm_neg]
  have key := norm_radial_sub_le (x := x) (y := y) (z := z) hr (lt_of_lt_of_le hr hty)
    (lt_of_lt_of_le hr htz) (le_max_right _ _) (le_max_right _ _) hab
  simp only [ballRetr, dist_eq_norm, add_sub_add_left_eq_sub]
  refine key.trans ?_
  set a := max r ‖y - x‖
  set b := max r ‖z - x‖
  have h1 : r ^ 2 / a ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; gcongr
  have h2 : 1 / (a * b) ≤ 1 / r ^ 2 := by
    gcongr; nlinarith
  have h3 : 1 / a ^ 2 ≤ 1 / r ^ 2 := by gcongr
  have h4 : r ^ 2 * (1 / r ^ 2) = 1 := by field_simp
  have : r ^ 2 / a ^ 2 + r ^ 2 * (1 / (a * b) + 1 / a ^ 2) ≤ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity : (0:ℝ) ≤ r ^ 2)]
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

theorem lipschitzOnWith_ballInv {x : E} {r : ℝ} (hr : 0 < r) :
    LipschitzOnWith 12 (ballInv x r) {z | r / 2 ≤ ‖z - x‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  change r / 2 ≤ ‖y - x‖ at hy
  change r / 2 ≤ ‖z - x‖ at hz
  have hr2 : 0 < r / 2 := by positivity
  have hab : |‖z - x‖ - ‖y - x‖| ≤ ‖y - z‖ := by
    rw [abs_sub_comm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show y - x - (z - x) = y - z by abel]
  have key := norm_radial_sub_le (x := x) (y := y) (z := z) hr (lt_of_lt_of_le hr2 hy)
    (lt_of_lt_of_le hr2 hz) le_rfl le_rfl hab
  simp only [ballInv, dist_eq_norm, add_sub_add_left_eq_sub]
  refine key.trans ?_
  set a := ‖y - x‖
  set b := ‖z - x‖
  have ha : 0 < a := lt_of_lt_of_le hr2 hy
  have hb : 0 < b := lt_of_lt_of_le hr2 hz
  have e4 : 1 / (r / 2) ^ 2 = 4 / r ^ 2 := by field_simp; norm_num
  have h1 : r ^ 2 / a ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : 1 / (a * b) ≤ 4 / r ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_le_mul hy hz hr2.le ha.le]
  have h3 : 1 / a ^ 2 ≤ 4 / r ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h4 : r ^ 2 * (4 / r ^ 2) = 4 := by field_simp
  have : r ^ 2 / a ^ 2 + r ^ 2 * (1 / (a * b) + 1 / a ^ 2) ≤ 12 := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity : (0:ℝ) ≤ r ^ 2)]
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

end BV
