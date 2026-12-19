/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.BesicovitchFederer.Cone
import BV.GMT.HausdorffNormalization
import BV.ForMathlib.OrthogonalSplit
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Hausdorff measure on hyperplanes

Let `m + 1 = finrank ℝ E` and `v ≠ 0`. On the hyperplane `v^⊥`, `ℋ^m` of a ball of radius `ρ` is
`2^m ρ^m` (Mathlib's Hausdorff measure is not normalized). From this, a covering estimate by the
5r-covering lemma and a packing estimate for disjoint balls.

## Main declarations

* `exists_linearIsometry_range_eq`: an isometry of `ℝ^m` onto `v^⊥`.
* `hausdorffMeasure_ball_inter_orthogonal`, `hausdorffMeasure_ball_inter_orthogonal_le`.
* `exists_countable_disjoint_hausdorffMeasure_le`: covering estimate.
* `tsum_ofReal_pow_le_of_pairwiseDisjoint`: packing estimate.
-/

open MeasureTheory Set Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BV

variable {m : ℕ} {v : E}

/-- An isometry of `ℝ^m` onto `v^⊥`. -/
theorem exists_linearIsometry_range_eq (hm : m + 1 = finrank ℝ E) (hv : v ≠ 0) :
    ∃ J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E, range J = ((ℝ ∙ v)ᗮ : Set E) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  obtain ⟨J, hJ⟩ := exists_isometry_orthogonal hu hm
  refine ⟨J, ?_⟩
  have hle : LinearMap.range J.toLinearMap ≤ (ℝ ∙ v)ᗮ := by
    rintro _ ⟨y, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
    have := hJ y
    rw [real_inner_smul_right, mul_eq_zero] at this
    rcases this with h | h
    · simp [hn] at h
    · rw [real_inner_comm]; exact h
  have : Fact (finrank ℝ E = m + 1) := ⟨hm.symm⟩
  have hfr : finrank ℝ (LinearMap.range J.toLinearMap) = finrank ℝ (ℝ ∙ v)ᗮ := by
    rw [LinearMap.finrank_range_of_inj J.injective,
      Submodule.finrank_orthogonal_span_singleton (n := m) hv,
      finrank_euclideanSpace_fin]
  have := Submodule.eq_of_le_of_finrank_eq hle hfr
  rw [← this]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_orthogonal (v : E) : MeasurableSet ((ℝ ∙ v)ᗮ : Set E) :=
  (Submodule.isClosed_orthogonal _).measurableSet

/-- `ℋ^m` of a ball in `v^⊥`. -/
theorem hausdorffMeasure_ball_inter_orthogonal (hm : m + 1 = finrank ℝ E) (hv : v ≠ 0) {y : E}
    (hy : y ∈ (ℝ ∙ v)ᗮ) {ρ : ℝ} (hρ : 0 < ρ) :
    μH[(m : ℝ)] (ball y ρ ∩ (ℝ ∙ v)ᗮ) = 2 ^ m * ENNReal.ofReal ρ ^ m := by
  obtain ⟨J, hJ⟩ := exists_linearIsometry_range_eq hm hv
  obtain ⟨y', rfl⟩ : y ∈ range J := by rw [hJ]; exact hy
  have himg : ball (J y') ρ ∩ (ℝ ∙ v)ᗮ = J '' ball y' ρ := by
    rw [← hJ]
    ext z
    simp only [mem_inter_iff, mem_ball, mem_range, mem_image]
    constructor
    · rintro ⟨hz, w, rfl⟩
      exact ⟨w, by rwa [dist_eq_norm, ← map_sub, LinearIsometry.norm_map, ← dist_eq_norm] at hz,
        rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by rwa [dist_eq_norm, ← map_sub, LinearIsometry.norm_map, ← dist_eq_norm], w, rfl⟩
  rw [himg, J.isometry.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
  have h := hausdorffMeasure_eq_smul (E := EuclideanSpace ℝ (Fin m)) volume
  rw [finrank_euclideanSpace_fin] at h
  rw [h, smul_apply, Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin,
    smul_eq_mul]
  have h0 : volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≠ 0 :=
    (measure_ball_pos volume 0 one_pos).ne'
  have h1 : volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.ofReal_pow hρ.le, mul_comm (ENNReal.ofReal ρ ^ m), ← mul_assoc, mul_assoc (2 ^ m),
    ENNReal.inv_mul_cancel h0 h1, mul_one]

/-- `ℋ^m` of the intersection of `v^⊥` with any ball of radius `ρ` is at most `2^m ρ^m`. -/
theorem hausdorffMeasure_ball_inter_orthogonal_le (hm : m + 1 = finrank ℝ E) (hv : v ≠ 0) (y : E)
    {ρ : ℝ} (hρ : 0 < ρ) : μH[(m : ℝ)] (ball y ρ ∩ (ℝ ∙ v)ᗮ) ≤ 2 ^ m * ENNReal.ofReal ρ ^ m := by
  rw [← hausdorffMeasure_ball_inter_orthogonal hm hv (projOrth_mem v y) hρ]
  refine measure_mono fun z hz ↦ ⟨?_, hz.2⟩
  rw [mem_ball, dist_eq_norm, ← projOrth_of_mem hz.2, ← map_sub]
  exact (norm_projOrth_le v _).trans_lt (by rw [← dist_eq_norm]; exact hz.1)

/-- **Covering estimate**: if balls with centers in `v^⊥` and bounded radii cover `S ⊆ v^⊥`, then a
countable disjoint subfamily controls `ℋ^m(S)`. -/
theorem exists_countable_disjoint_hausdorffMeasure_le (hm : m + 1 = finrank ℝ E) (hv : v ≠ 0)
    {S : Set E} (hS : S ⊆ (ℝ ∙ v)ᗮ) {ι : Type*} (t : Set ι) (c : ι → E) (ρ : ι → ℝ)
    (hρ : ∀ i ∈ t, 0 < ρ i) {R : ℝ} (hR : ∀ i ∈ t, ρ i ≤ R)
    (hcov : S ⊆ ⋃ i ∈ t, ball (c i) (ρ i)) :
    ∃ u ⊆ t, u.Countable ∧ u.PairwiseDisjoint (fun i ↦ ball (c i) (ρ i)) ∧
      μH[(m : ℝ)] S ≤ 2 ^ m * 5 ^ m * ∑' i : u, ENNReal.ofReal (ρ i) ^ m := by
  obtain ⟨u, hut, hud, hu⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball t c ρ R hR 5 (by norm_num)
  have hc : u.Countable := hud.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    fun i hi ↦ nonempty_ball.2 (hρ i (hut hi))
  refine ⟨u, hut, hc, hud, ?_⟩
  have hcov' : S ⊆ ⋃ i ∈ u, ball (c i) (5 * ρ i) ∩ (ℝ ∙ v)ᗮ := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
    obtain ⟨j, hj, hij⟩ := hu i hi
    exact mem_iUnion₂.2 ⟨j, hj, hij hxi, hS hx⟩
  calc μH[(m : ℝ)] S ≤ μH[(m : ℝ)] (⋃ i ∈ u, ball (c i) (5 * ρ i) ∩ (ℝ ∙ v)ᗮ) := measure_mono hcov'
    _ ≤ ∑' i : u, μH[(m : ℝ)] (ball (c i) (5 * ρ i) ∩ (ℝ ∙ v)ᗮ) := measure_biUnion_le _ hc _
    _ ≤ ∑' i : u, 2 ^ m * 5 ^ m * ENNReal.ofReal (ρ i) ^ m := by
        refine tsum_le_tsum fun i ↦ ?_
        refine (hausdorffMeasure_ball_inter_orthogonal_le hm hv _
          (by have := hρ i (hut i.2); positivity)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_pow, mul_assoc]
    _ = _ := ENNReal.tsum_mul_left

/-- **Packing estimate**: disjoint balls with centers in `v^⊥` inside a ball of radius `R`. -/
theorem tsum_ofReal_pow_le_of_pairwiseDisjoint (hm : m + 1 = finrank ℝ E) (hv : v ≠ 0) {ι : Type*}
    {u : Set ι} (hu : u.Countable) (c : ι → E) (ρ : ι → ℝ) (hρ : ∀ i ∈ u, 0 < ρ i)
    (hc : ∀ i ∈ u, c i ∈ (ℝ ∙ v)ᗮ) (hd : u.PairwiseDisjoint fun i ↦ ball (c i) (ρ i)) (y : E)
    {R : ℝ} (hR : 0 < R) (hsub : ∀ i ∈ u, ball (c i) (ρ i) ⊆ ball y R) :
    ∑' i : u, ENNReal.ofReal (ρ i) ^ m ≤ ENNReal.ofReal R ^ m := by
  have h2 : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← ENNReal.mul_le_mul_iff_right h2 h2', ← ENNReal.tsum_mul_left]
  calc ∑' i : u, 2 ^ m * ENNReal.ofReal (ρ i) ^ m
      = ∑' i : u, μH[(m : ℝ)] (ball (c i) (ρ i) ∩ (ℝ ∙ v)ᗮ) := by
        refine tsum_congr fun i ↦ ?_
        rw [hausdorffMeasure_ball_inter_orthogonal hm hv (hc i i.2) (hρ i i.2)]
    _ = μH[(m : ℝ)] (⋃ i ∈ u, ball (c i) (ρ i) ∩ (ℝ ∙ v)ᗮ) := by
        refine (measure_biUnion hu ?_ fun i _ ↦
          measurableSet_ball.inter (measurableSet_orthogonal v)).symm
        exact hd.mono fun i ↦ inter_subset_left
    _ ≤ μH[(m : ℝ)] (ball y R ∩ (ℝ ∙ v)ᗮ) :=
        measure_mono (iUnion₂_subset fun i hi ↦ inter_subset_inter_left _ (hsub i hi))
    _ ≤ 2 ^ m * ENNReal.ofReal R ^ m := hausdorffMeasure_ball_inter_orthogonal_le hm hv y hR

end BV
