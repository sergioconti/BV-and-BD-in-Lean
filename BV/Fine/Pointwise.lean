/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Fine.Levels
import BV.Fine.FedererVolpert

/-!
# Pointwise structure of the levels `α ≤ β`

At a point `x` where each `E_t = {f > t}`, `t ∈ T` (`T` dense), has density `0` or `1` or lies in an
abstract set `RB t` where it has density `1/2`: `α ≤ β`, `x ∈ RB t` for `t ∈ T ∩ (α, β)`, `E_t` has
density `1/2` for all real `t ∈ (α, β)`, and density `1/2` of `E_t` forces `t ∈ [α, β]`.

## Main declarations

* `levelAlpha_le_levelBeta`: `α ≤ β`.
* `mem_RB_of_levels`: `x ∈ RB t` for `t ∈ T ∩ (α, β)`.
* `hasDensity_half_of_levels`: `E_t` has density `1/2` for real `t ∈ (α, β)`.
* `levelAlpha_le_of_half`, `le_levelBeta_of_half`: density `1/2` of `E_t` forces `α ≤ t ≤ β`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

section

variable [Nontrivial E] {f : E → ℝ} {M : ℝ} {T : Set ℝ} {x : E}

theorem hd_mono_one {s t : ℝ} (h : s ≤ t)
    (ht : HasDensity 1 {y : E | t < f y} x) : HasDensity 1 {y : E | s < f y} x := by
  rw [hasDensity_iff_ratioD] at ht ⊢
  exact tendsto_ratioD_mono_one (goodFam_closedBall x) (fun y hy ↦ lt_of_le_of_lt h hy) ht

theorem hd_mono_zero {s t : ℝ} (h : s ≤ t)
    (hs : HasDensity 0 {y : E | s < f y} x) : HasDensity 0 {y : E | t < f y} x := by
  rw [hasDensity_iff_ratioD] at hs ⊢
  exact tendsto_ratioD_mono_zero (goodFam_closedBall x) (fun y hy ↦ lt_of_le_of_lt h hy) hs

theorem hd_not_one_zero {S : Set E} (h1 : HasDensity 1 S x) (h0 : HasDensity 0 S x) :
    False := by
  have := tendsto_nhds_unique h1 h0
  norm_num at this

theorem hd_not_one_half {S : Set E} (h1 : HasDensity 1 S x) (h0 : HasDensity (1 / 2) S x) :
    False := by
  have := tendsto_nhds_unique h1 h0
  norm_num at this

theorem hd_not_zero_half {S : Set E} (h1 : HasDensity 0 S x) (h0 : HasDensity (1 / 2) S x) :
    False := by
  have := tendsto_nhds_unique h1 h0
  norm_num at this

theorem hasDensity_one_of_lt (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : t < -M) :
    HasDensity 1 {y : E | t < f y} x := by
  rw [hasDensity_iff_ratioD]
  have : {y : E | t < f y} = univ := by
    ext y; simp only [mem_ofPred_eq, mem_univ, iff_true]
    have := (abs_le.1 (hM y)).1; linarith
  rw [this]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using (ratioD_closedBall_univ x hr).symm

theorem hasDensity_zero_of_ge (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : M ≤ t) :
    HasDensity 0 {y : E | t < f y} x := by
  rw [hasDensity_iff_ratioD]
  have : {y : E | t < f y} = ∅ := by
    ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    have := (abs_le.1 (hM y)).2; linarith
  rw [this, show ratioD (fun r ↦ closedBall x r) (∅ : Set E) = fun _ ↦ 0 from
    funext (ratioD_empty _)]
  exact tendsto_const_nhds

variable (hM : ∀ y, |f y| ≤ M) (hT : Dense T)
include hM hT

theorem levelAlpha_bounds :
    {t | t ∈ T ∧ HasDensity 1 {y : E | t < f y} x}.Nonempty ∧
      BddAbove {t | t ∈ T ∧ HasDensity 1 {y : E | t < f y} x} := by
  refine ⟨?_, ⟨M, fun t ht ↦ ?_⟩⟩
  · obtain ⟨t₁, ht₁T, ht₁⟩ := hT.exists_mem_open isOpen_Iio
      (⟨-M - 1, by simp⟩ : (Iio (-M)).Nonempty)
    exact ⟨t₁, ht₁T, hasDensity_one_of_lt hM ht₁⟩
  · by_contra hlt
    push Not at hlt
    exact hd_not_one_zero ht.2 (hasDensity_zero_of_ge hM hlt.le)

theorem levelBeta_bounds :
    {t | t ∈ T ∧ HasDensity 0 {y : E | t < f y} x}.Nonempty ∧
      BddBelow {t | t ∈ T ∧ HasDensity 0 {y : E | t < f y} x} := by
  refine ⟨?_, ⟨-M, fun t ht ↦ ?_⟩⟩
  · obtain ⟨t₁, ht₁T, ht₁⟩ := hT.exists_mem_open isOpen_Ioi
      (⟨M + 1, by simp⟩ : (Ioi M).Nonempty)
    exact ⟨t₁, ht₁T, hasDensity_zero_of_ge hM ht₁.le⟩
  · by_contra hlt
    push Not at hlt
    exact hd_not_one_zero (hasDensity_one_of_lt hM hlt) ht.2

theorem levelAlpha_le_levelBeta : levelAlpha T f x ≤ levelBeta T f x := by
  obtain ⟨hne1, hb1⟩ := levelAlpha_bounds (x := x) hM hT
  obtain ⟨hne0, hb0⟩ := levelBeta_bounds (x := x) hM hT
  refine csSup_le hne1 fun d hd ↦ le_csInf hne0 fun e he ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hd_not_one_zero (hd_mono_one hlt.le hd.2) he.2

/-- density `1/2` of `E_t` forces `α ≤ t ≤ β`. -/
theorem levelAlpha_le_of_half {t : ℝ} (h : HasDensity (1 / 2) {y : E | t < f y} x) :
    levelAlpha T f x ≤ t := by
  obtain ⟨hne1, hb1⟩ := levelAlpha_bounds (x := x) hM hT
  refine csSup_le hne1 fun d hd ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hd_not_one_half (hd_mono_one hlt.le hd.2) h

theorem le_levelBeta_of_half {t : ℝ} (h : HasDensity (1 / 2) {y : E | t < f y} x) :
    t ≤ levelBeta T f x := by
  obtain ⟨hne0, hb0⟩ := levelBeta_bounds (x := x) hM hT
  refine le_csInf hne0 fun e he ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hd_not_zero_half (hd_mono_zero hlt.le he.2) h

variable {RB : ℝ → Set E}
  (tri : ∀ t ∈ T, x ∈ RB t ∨ HasDensity 1 {y : E | t < f y} x ∨ HasDensity 0 {y : E | t < f y} x)
  (hhalf : ∀ t ∈ T, x ∈ RB t → HasDensity (1 / 2) {y : E | t < f y} x)

include tri in
theorem mem_RB_of_levels {t : ℝ} (htT : t ∈ T) (h1 : levelAlpha T f x < t)
    (h2 : t < levelBeta T f x) : x ∈ RB t := by
  obtain ⟨hne1, hb1⟩ := levelAlpha_bounds (x := x) hM hT
  obtain ⟨hne0, hb0⟩ := levelBeta_bounds (x := x) hM hT
  rcases tri t htT with h | h | h
  · exact h
  · exact absurd (le_csSup hb1 ⟨htT, h⟩) (not_le.2 h1)
  · exact absurd (csInf_le hb0 ⟨htT, h⟩) (not_le.2 h2)

include tri hhalf in
theorem hasDensity_half_of_levels {t : ℝ} (h1 : levelAlpha T f x < t)
    (h2 : t < levelBeta T f x) : HasDensity (1 / 2) {y : E | t < f y} x := by
  obtain ⟨t'', ht''T, ht''1, ht''2⟩ := hT.exists_mem_open isOpen_Ioo
    (⟨(levelAlpha T f x + t) / 2, by constructor <;> linarith⟩ :
      (Ioo (levelAlpha T f x) t).Nonempty)
  obtain ⟨t', ht'T, ht'1, ht'2⟩ := hT.exists_mem_open isOpen_Ioo
    (⟨(levelBeta T f x + t) / 2, by constructor <;> linarith⟩ :
      (Ioo t (levelBeta T f x)).Nonempty)
  have hA := hhalf t'' ht''T (mem_RB_of_levels hM hT tri ht''T ht''1 (ht''2.trans h2))
  have hB := hhalf t' ht'T (mem_RB_of_levels hM hT tri ht'T (h1.trans ht'1) ht'2)
  rw [hasDensity_iff_ratioD] at hA hB ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hB hA ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ratioD_mono (goodFam_closedBall x) (fun y hy ↦ lt_trans ht'1 hy) hr
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ratioD_mono (goodFam_closedBall x) (fun y hy ↦ lt_trans ht''2 hy) hr

end

end BV
