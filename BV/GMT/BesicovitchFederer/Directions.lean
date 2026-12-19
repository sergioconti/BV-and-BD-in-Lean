/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.BesicovitchFederer.Cone
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A chart of directions

Let `e` be a unit vector and `J` a linear isometry of `W` onto `e^⊥`. The vectors
`dirVec J e w = J w + e`, `w ∈ W`, represent all directions not orthogonal to `e`. Small balls
around `w` in `W` correspond to thin cones around the line `ℝ (J w + e)`: this is used in the
proof of Mattila's Lemma 18.7.

## Main declarations

* `dirVec`, `norm_dirVec_sq`, `inner_dirVec_left`.
* `mem_cone_of_dist_lt`: points on lines with direction `dirVec J e w'`, `w'` close to `w`, lie
  in thin cones around `ℝ (dirVec J e w)`.
* `exists_eq_add_smul_dirVec_of_mem_cone`: conversely, points of a thin cone around
  `ℝ (dirVec J e w)` lie on lines with direction `dirVec J e w'`, `w'` close to `w`.
-/

open Set Metric Module
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace BV

variable (J : W →ₗᵢ[ℝ] E) (e : E)

/-- The direction vector `J w + e`. -/
def dirVec (w : W) : E := J w + e

/-- The adjoint of `J`, a left inverse of `J`. -/
def adjIso : E →L[ℝ] W := ContinuousLinearMap.adjoint J.toContinuousLinearMap

variable {J e}

theorem adjIso_apply_map (w : W) : adjIso J (J w) = w := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [adjIso, ContinuousLinearMap.adjoint_inner_left]
  exact J.inner_map_map w y

theorem norm_adjIso_le (x : E) : ‖adjIso J x‖ ≤ ‖x‖ := by
  refine ((adjIso J).le_opNorm x).trans ?_
  rw [adjIso, LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) J.norm_toContinuousLinearMap_le

variable (hJ : range J = ((ℝ ∙ e)ᗮ : Set E))
include hJ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem inner_map_left (w : W) : ⟪e, J w⟫ = 0 := by
  have : J w ∈ ((ℝ ∙ e)ᗮ : Set E) := hJ ▸ mem_range_self w
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 this

theorem adjIso_apply_self : adjIso J e = 0 := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [adjIso, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  exact inner_map_left hJ y

/-- `z = ⟪e, z⟫ e + J (J* z)`. -/
theorem map_adjIso (he : ‖e‖ = 1) (z : E) : J (adjIso J z) = z - ⟪e, z⟫ • e := by
  have hmem : z - ⟪e, z⟫ • e ∈ ((ℝ ∙ e)ᗮ : Set E) := by
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  rw [← hJ] at hmem
  obtain ⟨y, hy⟩ := hmem
  have : adjIso J z = y := by
    have hz : z = J y + ⟪e, z⟫ • e := by rw [hy]; abel
    rw [hz, map_add, map_smul, adjIso_apply_map, adjIso_apply_self hJ, smul_zero, add_zero]
  rw [this, hy]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem inner_dirVec_left (he : ‖e‖ = 1) (w : W) : ⟪e, dirVec J e w⟫ = 1 := by
  rw [dirVec, inner_add_right, inner_map_left hJ, real_inner_self_eq_norm_sq, he]
  norm_num

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem norm_dirVec_sq (he : ‖e‖ = 1) (w : W) : ‖dirVec J e w‖ ^ 2 = ‖w‖ ^ 2 + 1 := by
  rw [dirVec, norm_add_sq_real, real_inner_comm, inner_map_left hJ, J.norm_map, he]
  ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem one_le_norm_dirVec (he : ‖e‖ = 1) (w : W) : 1 ≤ ‖dirVec J e w‖ := by
  have h := norm_dirVec_sq hJ he w
  nlinarith [norm_nonneg (dirVec J e w), sq_nonneg ‖w‖]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem dirVec_ne_zero (he : ‖e‖ = 1) (w : W) : dirVec J e w ≠ 0 := fun h ↦ by
  have := one_le_norm_dirVec hJ he w
  rw [h, norm_zero] at this
  norm_num at this

omit [FiniteDimensional ℝ W] in
omit [FiniteDimensional ℝ E] in
/-- Points on lines with direction `dirVec J e w'` lie in the cone of opening `ρ` around
`ℝ (dirVec J e w)` if `‖w' - w‖ < ρ`. -/
theorem mem_cone_of_dist_lt (he : ‖e‖ = 1) {w w' : W} {ρ : ℝ} (hw : ‖w' - w‖ < ρ) (a : E)
    {t : ℝ} (ht : t ≠ 0) {r : ℝ} (hr : ‖t • dirVec J e w'‖ < r) :
    a + t • dirVec J e w' ∈ cone a r (dirVec J e w) ρ := by
  refine ⟨by rwa [add_sub_cancel_left], ?_⟩
  rw [add_sub_cancel_left]
  have h1 : dirVec J e w' = J (w' - w) + dirVec J e w := by
    simp only [dirVec, map_sub]; abel
  have h2 : projOrth (dirVec J e w) (t • dirVec J e w') =
      t • projOrth (dirVec J e w) (J (w' - w)) := by
    rw [h1, map_smul, map_add, projOrth_self, add_zero]
  rw [h2, norm_smul, norm_smul]
  have h3 := norm_projOrth_le (dirVec J e w) (J (w' - w))
  rw [J.norm_map] at h3
  have h4 := one_le_norm_dirVec hJ he w'
  have ht' : 0 < ‖t‖ := norm_pos_iff.2 ht
  calc ‖t‖ * ‖projOrth (dirVec J e w) (J (w' - w))‖ ≤ ‖t‖ * ‖w' - w‖ := by gcongr
    _ < ‖t‖ * ρ := by gcongr
    _ ≤ ρ * (‖t‖ * ‖dirVec J e w'‖) := by
        have : 0 ≤ ρ := (norm_nonneg _).trans hw.le
        nlinarith [mul_nonneg (mul_nonneg ht'.le this) (sub_nonneg.2 h4)]

/-- Points of a thin cone around `ℝ (dirVec J e w)` lie on lines through `a` with direction
`dirVec J e w'`, `‖w' - w‖ < 4 N (1 + N) s`, `N = ‖dirVec J e w‖`. -/
theorem exists_eq_add_smul_dirVec_of_mem_cone (he : ‖e‖ = 1) {w : W} {s : ℝ}
    (hs : s ≤ 1 / (4 * ‖dirVec J e w‖)) {a x : E} {r : ℝ}
    (hx : x ∈ cone a r (dirVec J e w) s) :
    ∃ w' : W, ‖w' - w‖ < 4 * ‖dirVec J e w‖ * (1 + ‖dirVec J e w‖) * s ∧
      ∃ t : ℝ, x = a + t • dirVec J e w' := by
  set v := dirVec J e w with hv
  set N := ‖v‖ with hN
  have hN1 : 1 ≤ N := one_le_norm_dirVec hJ he w
  have hv0 : v ≠ 0 := dirVec_ne_zero hJ he w
  set z := x - a with hz
  set q := projOrth v z with hq
  have hqz : ‖q‖ < s * ‖z‖ := hx.2
  have hz0 : 0 < ‖z‖ := by
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h, mul_zero] at hqz; exact absurd hqz (not_lt.2 (norm_nonneg _))
    · exact h
  have hs0 : 0 < s := by
    by_contra h
    exact absurd hqz (not_lt.2 ((mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hz0.le).trans
      (norm_nonneg _)))
  have hs4 : s ≤ 1 / 4 := hs.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  -- `z = c v + q` and `τ = ⟪e, z⟫ = c + ⟪e, q⟫`
  set c := ⟪v, z⟫ / N ^ 2 with hc
  have hzdec : z = c • v + q := by rw [hq, projOrth_apply]; abel
  set τ := ⟪e, z⟫ with hτ
  have hτc : τ = c + ⟪e, q⟫ := by
    rw [hτ, hzdec, inner_add_right, real_inner_smul_right, hv, inner_dirVec_left hJ he, mul_one]
  -- lower bound for `|c|`
  have hpy := norm_sq_eq_projOrth hv0 z
  have hc2 : (‖z‖ / 2) ^ 2 ≤ (c * N) ^ 2 := by
    have : c * N = ⟪v, z⟫ / N := by rw [hc]; field_simp
    rw [this]
    nlinarith [mul_le_mul hqz.le hqz.le (norm_nonneg _) (by positivity),
      mul_le_mul hs4 hs4 hs0.le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hcN : ‖z‖ / 2 ≤ |c| * N := by
    have := sq_le_sq.1 hc2
    rwa [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ‖z‖ / 2 by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ N by positivity)] at this
  have heq : |⟪e, q⟫| ≤ ‖q‖ := by
    simpa [he] using abs_real_inner_le_norm e q
  have hsN : s * ‖z‖ ≤ ‖z‖ / (4 * N) := by
    calc s * ‖z‖ ≤ 1 / (4 * N) * ‖z‖ := by gcongr
      _ = ‖z‖ / (4 * N) := by ring
  have hτlow : ‖z‖ / (4 * N) ≤ |τ| := by
    have h1 : ‖z‖ / (2 * N) ≤ |c| := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : |c| - |⟪e, q⟫| ≤ |τ| := by
      rw [hτc]
      have := abs_sub_abs_le_abs_sub c (-⟪e, q⟫)
      rwa [abs_neg, sub_neg_eq_add] at this
    have h3 : ‖z‖ / (4 * N) = ‖z‖ / (2 * N) - ‖z‖ / (4 * N) := by field_simp; ring
    linarith
  have hτ0 : τ ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at hτlow
    exact absurd hτlow (not_le.2 (by positivity))
  have hτpos : 0 < |τ| := abs_pos.2 hτ0
  set w' := τ⁻¹ • adjIso J z with hw'
  have hdir : dirVec J e w' = τ⁻¹ • z := by
    rw [hw', dirVec, map_smul, map_adjIso hJ he, smul_sub, smul_smul, inv_mul_cancel₀ hτ0,
      one_smul]
    abel
  have hadjv : adjIso J v = w := by
    rw [hv, dirVec, map_add, adjIso_apply_map, adjIso_apply_self hJ, add_zero]
  have hdiff : w' - w = τ⁻¹ • adjIso J (q - ⟪e, q⟫ • v) := by
    have : q - ⟪e, q⟫ • v = z - τ • v := by
      rw [hτc, hzdec]; module
    rw [this, map_sub, map_smul, hadjv, smul_sub, smul_smul, inv_mul_cancel₀ hτ0, one_smul, hw']
  refine ⟨w', ?_, τ, ?_⟩
  · rw [hdiff, norm_smul, norm_inv, Real.norm_eq_abs]
    have hb : ‖adjIso J (q - ⟪e, q⟫ • v)‖ ≤ ‖q‖ * (1 + N) := by
      refine (norm_adjIso_le _).trans ((norm_sub_le _ _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_right heq (norm_nonneg v)]
    calc |τ|⁻¹ * ‖adjIso J (q - ⟪e, q⟫ • v)‖ ≤ |τ|⁻¹ * (‖q‖ * (1 + N)) := by gcongr
      _ < |τ|⁻¹ * (s * ‖z‖ * (1 + N)) := by gcongr
      _ ≤ (4 * N / ‖z‖) * (s * ‖z‖ * (1 + N)) := by
          gcongr
          rw [inv_le_comm₀ hτpos (by positivity), inv_div]
          exact hτlow
      _ = 4 * N * (1 + N) * s := by field_simp
  · rw [hdir, smul_smul, mul_inv_cancel₀ hτ0, one_smul, hz]
    abel

end BV
