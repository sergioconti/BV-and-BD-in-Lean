/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.HausdorffUpper
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# A non-sharp Hausdorff bound from lower density, for arbitrary sets

If `μ(B̄_r(x)) ≥ t (2r)^k` for arbitrarily small `r` at every `x ∈ Z`, then
`t · μH[k](Z) ≤ 4^k μ(Z)`. Unlike `HausdorffDensity.hausdorffMeasure_mul_le_of_density`, the
constant is not sharp but no σ-finiteness of `μH[k]⌞Z` is needed (Vitali's covering with factor
`4`).

## Main declarations

* `HausdorffDensity.hausdorffMeasure_mul_le_vitali`: `t · μH[k](Z) ≤ 4^k μ(Z)`.
-/

open MeasureTheory Measure Metric Set Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace BV

namespace HausdorffDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If each point of `Z` is the center of one ball in `U` of radius at most `δ / 8` with
`μ(B_r) ≥ t (2r)^k`, then the `δ`-premeasure of `Z` is at most `4^k μ(U) / t`. -/
theorem pre_mul_le_of_exists (μ : Measure E) (k : ℕ) (Z : Set E) (t : ℝ≥0∞) {U : Set E} {δ : ℝ}
    (h : ∀ x ∈ Z, ∃ r : ℝ, 0 < r ∧ r ≤ δ / 8 ∧ closedBall x r ⊆ U ∧
      t * ENNReal.ofReal (2 * r) ^ k ≤ μ (closedBall x r)) :
    t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) Z ≤ 4 ^ k * μ U := by
  set T : Set (E × ℝ) := {a | a.1 ∈ Z ∧ 0 < a.2 ∧ a.2 ≤ δ / 8 ∧ closedBall a.1 a.2 ⊆ U ∧
    t * ENNReal.ofReal (2 * a.2) ^ k ≤ μ (closedBall a.1 a.2)} with hT
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    T Prod.fst Prod.snd (δ / 8) (fun a ha ↦ ha.2.2.1) 4 (by norm_num)
  have hucount : u.Countable :=
    hdisj.countable_of_nonempty_interior fun a ha ↦ by
      have := (huT ha).2.1
      rw [interior_closedBall _ this.ne']; exact ⟨a.1, mem_ball_self this⟩
  have hZcov : Z ⊆ ⋃ a ∈ u, closedBall a.1 (4 * a.2) := by
    intro x hx
    obtain ⟨r, hr0, hr1, hr2, hr3⟩ := h x hx
    have hrT : (x, r) ∈ T := ⟨hx, hr0, hr1, hr2, hr3⟩
    obtain ⟨b, hb, hsub⟩ := hcov _ hrT
    exact mem_biUnion hb (hsub (mem_closedBall_self hr0.le))
  have hball : ∀ a ∈ u, t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ)
      (closedBall a.1 (4 * a.2)) ≤ 4 ^ k * μ (closedBall a.1 a.2) := by
    intro a ha
    obtain ⟨-, hr0, hrδ, -, hrμ⟩ := huT ha
    have hd : ENNReal.ofReal (2 * (4 * a.2)) ≤ ENNReal.ofReal δ :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h1 : HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) (closedBall a.1 (4 * a.2)) ≤
        ENNReal.ofReal (2 * (4 * a.2)) ^ k := by
      refine (OuterMeasure.mkMetric'.pre_le ?_).trans ?_
      · exact (HausdorffUpper.ediam_closedBall_le a.1 (by positivity)).trans hd
      · rw [← ENNReal.rpow_natCast]
        exact ENNReal.rpow_le_rpow (HausdorffUpper.ediam_closedBall_le a.1 (by positivity))
          (by positivity)
    have h2 : ENNReal.ofReal (2 * (4 * a.2)) ^ k = 4 ^ k * ENNReal.ofReal (2 * a.2) ^ k := by
      rw [← mul_pow]; congr 1
      rw [show 2 * (4 * a.2) = 4 * (2 * a.2) by ring, ENNReal.ofReal_mul (by norm_num)]
      simp
    calc t * _ ≤ t * (4 ^ k * ENNReal.ofReal (2 * a.2) ^ k) := by gcongr; exact h1.trans h2.le
      _ = 4 ^ k * (t * ENNReal.ofReal (2 * a.2) ^ k) := by ring
      _ ≤ 4 ^ k * μ (closedBall a.1 a.2) := by gcongr
  have hsub : (⋃ a ∈ u, closedBall a.1 a.2) ⊆ U := iUnion₂_subset fun a ha ↦ (huT ha).2.2.2.1
  calc t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) Z
      ≤ t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) (⋃ a ∈ u, closedBall a.1 (4 * a.2)) := by
        gcongr
    _ ≤ t * ∑' a : u, HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ)
          (closedBall a.1.1 (4 * a.1.2)) := by
        gcongr; exact measure_biUnion_le _ hucount _
    _ = ∑' a : u, t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ)
          (closedBall a.1.1 (4 * a.1.2)) := by rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' a : u, 4 ^ k * μ (closedBall a.1.1 a.1.2) := tsum_le_tsum fun a ↦ hball a.1 a.2
    _ = 4 ^ k * μ (⋃ a ∈ u, closedBall a.1 a.2) := by
        rw [ENNReal.tsum_mul_left, measure_biUnion hucount hdisj
          (fun a _ ↦ isClosed_closedBall.measurableSet)]
    _ ≤ 4 ^ k * μ U := by gcongr

theorem pre_mul_le_vitali (μ : Measure E) (k : ℕ) (Z : Set E) (t : ℝ≥0∞)
    (h : ∀ x ∈ Z, ∃ᶠ r in 𝓝[>] (0 : ℝ), t * ENNReal.ofReal (2 * r) ^ k ≤ μ (closedBall x r))
    {U : Set E} (hU : IsOpen U) (hZU : Z ⊆ U) {δ : ℝ} (hδ : 0 < δ) :
    t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) Z ≤ 4 ^ k * μ U := by
  refine pre_mul_le_of_exists μ k Z t fun x hx ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x (hZU hx)
  obtain ⟨r, hr1, hr2⟩ := ((h x hx).and_eventually
    (Ioo_mem_nhdsGT (lt_min (by linarith : 0 < δ / 8) (by linarith : 0 < ε / 2)))).exists
  refine ⟨r, hr2.1, (hr2.2.trans_le (min_le_left _ _)).le, ?_, hr1⟩
  refine (closedBall_subset_ball ?_).trans hεU
  have := hr2.2.trans_le (min_le_right (δ / 8) (ε / 2)); linarith

/-- The Hausdorff measure is the supremum of the premeasures `preH k (1 / (j + 1))`. -/
theorem hausdorffMeasure_mul_le_of_preH {k : ℕ} {Z : Set E} {t b : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) Z ≤ b) :
    t * μH[k] Z ≤ b := by
  have h1 : μH[k] Z = OuterMeasure.mkMetric (fun r : ℝ≥0∞ ↦ r ^ (k : ℝ)) Z := by
    rw [Measure.hausdorffMeasure, ← Measure.coe_toOuterMeasure, Measure.mkMetric_toOuterMeasure]
  rw [h1]
  unfold OuterMeasure.mkMetric
  rw [OuterMeasure.mkMetric'.eq_iSup_nat, OuterMeasure.iSup_apply, ENNReal.mul_iSup]
  refine iSup_le fun j ↦ ?_
  refine (mul_le_mul' le_rfl (OuterMeasure.mkMetric'.mono_pre_nat _ (Nat.le_succ j) Z)).trans ?_
  have : ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
    simp
  have h2 := h (1 / ((j : ℝ) + 1)) (by positivity)
  rw [← this] at h2
  exact h2

/-- **Lower density bound implies a Hausdorff measure bound**, with the constant `4^k`, for
arbitrary sets. -/
theorem hausdorffMeasure_mul_le_vitali (μ : Measure E) [μ.OuterRegular] (k : ℕ) (Z : Set E)
    (t : ℝ≥0∞)
    (h : ∀ x ∈ Z, ∃ᶠ r in 𝓝[>] (0 : ℝ), t * ENNReal.ofReal (2 * r) ^ k ≤ μ (closedBall x r)) :
    t * μH[k] Z ≤ 4 ^ k * μ Z := by
  have key : ∀ δ : ℝ, 0 < δ →
      t * HausdorffUpper.preH (k : ℝ) (ENNReal.ofReal δ) Z ≤ 4 ^ k * μ Z := by
    intro δ hδ
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hb' : μ Z < b / 4 ^ k := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by simp))]
      rwa [mul_comm]
    obtain ⟨U, hZU, hUo, hUb⟩ := Set.exists_isOpen_lt_of_lt Z _ hb'
    refine (pre_mul_le_vitali μ k Z t h hUo hZU hδ).trans ?_
    calc (4 : ℝ≥0∞) ^ k * μ U ≤ 4 ^ k * (b / 4 ^ k) := by gcongr
      _ = b := ENNReal.mul_div_cancel (by positivity) (by simp)
  exact hausdorffMeasure_mul_le_of_preH key

end HausdorffDensity

end BV
