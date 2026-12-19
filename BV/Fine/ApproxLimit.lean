/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Federer
import BV.GMT.ApproxJump

/-!
# From densities of superlevel sets to `L¹` approximate limits (bounded functions)

For a bounded measurable `f` and a family `D r` of sets (balls, half balls), if the superlevel sets
`{t < f}` have density `1` for `t < a` and density `0` for `t > a` (`t` in a dense set), then
`⨍_{D r} |f - a| → 0`.

## Main declarations

* `tendsto_setAverage_abs_of_density`: the statement above, for a general family `D r`.
* `hasApproxLimit_of_levelDensity`, `hasApproxLimitHalf_of_levelDensity`: the cases of balls
  (approximate limit) and of half balls (one-sided approximate limit).
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

/-- The relative measure `|S ∩ D r| / |D r|`. -/
def ratioD (D : ℝ → Set E) (S : Set E) (r : ℝ) : ℝ :=
  (volume (S ∩ D r)).toReal / (volume (D r)).toReal

/-- A family of sets of positive finite measure for `r > 0`. -/
def GoodFam (D : ℝ → Set E) : Prop :=
  ∀ r : ℝ, 0 < r → MeasurableSet (D r) ∧ 0 < volume (D r) ∧ volume (D r) < ∞

section Ratio

variable {D : ℝ → Set E}

theorem ratioD_nonneg (S : Set E) (r : ℝ) : 0 ≤ ratioD D S r :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem ratioD_le_one (hD : GoodFam D) (S : Set E) {r : ℝ} (hr : 0 < r) : ratioD D S r ≤ 1 := by
  obtain ⟨-, h0, h1⟩ := hD r hr
  rw [ratioD, div_le_one (ENNReal.toReal_pos h0.ne' h1.ne)]
  exact ENNReal.toReal_mono h1.ne (measure_mono inter_subset_right)

theorem ratioD_mono (hD : GoodFam D) {S S' : Set E} (h : S ⊆ S') {r : ℝ} (hr : 0 < r) :
    ratioD D S r ≤ ratioD D S' r := by
  obtain ⟨-, h0, h1⟩ := hD r hr
  unfold ratioD
  have hfin : volume (S' ∩ D r) ≠ ∞ := ((measure_mono inter_subset_right).trans_lt h1).ne
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hfin (measure_mono (inter_subset_inter_left _ h)))
    (ENNReal.toReal_pos h0.ne' h1.ne).le

theorem ratioD_union_le (hD : GoodFam D) (S S' : Set E) {r : ℝ} (hr : 0 < r) :
    ratioD D (S ∪ S') r ≤ ratioD D S r + ratioD D S' r := by
  obtain ⟨-, h0, h1⟩ := hD r hr
  unfold ratioD
  rw [← add_div]
  gcongr
  have hf : ∀ T : Set E, volume (T ∩ D r) ≠ ∞ := fun T ↦
    ((measure_mono inter_subset_right).trans_lt h1).ne
  rw [← ENNReal.toReal_add (hf S) (hf S')]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf S, hf S'⟩) ?_
  rw [union_inter_distrib_right]
  exact measure_union_le _ _

theorem ratioD_compl (hD : GoodFam D) {S : Set E} (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r) :
    ratioD D Sᶜ r = 1 - ratioD D S r := by
  obtain ⟨hm, h0, h1⟩ := hD r hr
  have h := measure_inter_add_sdiff (μ := volume) (D r) hS
  have hf : volume (D r) ≠ ∞ := h1.ne
  have e : Sᶜ ∩ D r = D r \ S := by ext y; simp [and_comm]
  have e2 : S ∩ D r = D r ∩ S := inter_comm _ _
  have h3 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ((measure_mono inter_subset_left).trans_lt h1).ne
    ((measure_mono sdiff_subset).trans_lt h1).ne] at h3
  have hpos : (volume (D r)).toReal ≠ 0 := (ENNReal.toReal_pos h0.ne' hf).ne'
  unfold ratioD
  rw [e, e2]
  field_simp
  linarith

theorem tendsto_ratioD_compl (hD : GoodFam D) {S : Set E} (hS : MeasurableSet S)
    (h : Tendsto (ratioD D S) (𝓝[>] 0) (𝓝 1)) : Tendsto (ratioD D Sᶜ) (𝓝[>] 0) (𝓝 0) := by
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (ratioD_compl hD hS hr).symm

theorem tendsto_ratioD_mono_one (hD : GoodFam D) {S S' : Set E} (h : S ⊆ S')
    (h1 : Tendsto (ratioD D S) (𝓝[>] 0) (𝓝 1)) : Tendsto (ratioD D S') (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr using ratioD_mono hD h hr
  · filter_upwards [self_mem_nhdsWithin] with r hr using ratioD_le_one hD S' hr

theorem tendsto_ratioD_mono_zero (hD : GoodFam D) {S S' : Set E} (h : S' ⊆ S)
    (h0 : Tendsto (ratioD D S) (𝓝[>] 0) (𝓝 0)) : Tendsto (ratioD D S') (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · exact Eventually.of_forall fun r ↦ ratioD_nonneg S' r
  · filter_upwards [self_mem_nhdsWithin] with r hr using ratioD_mono hD h hr

end Ratio

section Levels

variable {D : ℝ → Set E} {f : E → ℝ}

theorem measurableSet_bad (hf : Measurable f) (ε a : ℝ) : MeasurableSet {y | ε < |f y - a|} :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf.sub measurable_const))

/-- (G) bounded `f`: bad-set densities tend to zero ⇒ `⨍_{D r} |f - a| → 0`. -/
theorem tendsto_setAverage_abs_of_density (hD : GoodFam D) (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) (a : ℝ)
    (h : ∀ ε > 0, Tendsto (ratioD D {y | ε < |f y - a|}) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ⨍ y in D r, |f y - a|) (𝓝[>] 0) (𝓝 0) := by
  set C : ℝ := M + |a| + 1 with hC
  have hC0 : 0 < C := by
    have : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    positivity
  have hbound : ∀ y, |f y - a| ≤ C := fun y ↦ by
    have := hM y
    have h1 := abs_sub (f y) a
    linarith
  have hmeasf : Measurable fun y ↦ |f y - a| :=
    continuous_abs.measurable.comp (hf.sub measurable_const)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hmeas := measurableSet_bad hf (ε / 2) a
  have hev := (Metric.tendsto_nhds.1 (h (ε / 2) hε2)) (ε / (2 * C)) (by positivity)
  filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
  obtain ⟨hDm, hD0, hD1⟩ := hD r hr0
  have hDpos : 0 < (volume (D r)).toReal := ENNReal.toReal_pos hD0.ne' hD1.ne
  have : IsFiniteMeasure (volume.restrict (D r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD1⟩
  set bad : Set E := {y | ε / 2 < |f y - a|} with hbad
  have hI1 : IntegrableOn (fun y ↦ |f y - a|) (D r) := by
    refine Integrable.mono' (integrable_const C) hmeasf.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]; exact hbound y
  have hind : Integrable (bad.indicator fun _ ↦ (1 : ℝ)) (volume.restrict (D r)) :=
    (integrable_const (1 : ℝ)).indicator hmeas
  have hI2 : IntegrableOn (fun y ↦ ε / 2 + C * bad.indicator (fun _ ↦ (1 : ℝ)) y) (D r) :=
    (integrable_const _).add (hind.const_mul C)
  have hpt : ∀ y, |f y - a| ≤ ε / 2 + C * bad.indicator (fun _ ↦ (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ bad
    · rw [indicator_of_mem hy]; linarith [hbound y]
    · rw [indicator_of_notMem hy]
      have : |f y - a| ≤ ε / 2 := not_lt.1 hy
      linarith
  have hint : ∫ y in D r, |f y - a| ≤ ε / 2 * (volume (D r)).toReal +
      C * (volume (bad ∩ D r)).toReal := by
    calc ∫ y in D r, |f y - a| ≤ ∫ y in D r, (ε / 2 + C * bad.indicator (fun _ ↦ (1 : ℝ)) y) :=
          integral_mono hI1 hI2 hpt
      _ = ε / 2 * (volume (D r)).toReal + C * (volume (bad ∩ D r)).toReal := by
          have e : ∫ y in D r, bad.indicator (fun _ ↦ (1 : ℝ)) y =
              (volume (bad ∩ D r)).toReal := by
            rw [show (fun _ : E ↦ (1 : ℝ)) = (1 : E → ℝ) from rfl, integral_indicator_one hmeas,
              Measure.real, Measure.restrict_apply hmeas]
          rw [integral_add (integrable_const _) (hind.const_mul C), integral_const_mul,
            integral_const, e, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
          ring
  have hnn : 0 ≤ ⨍ y in D r, |f y - a| := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun y ↦ abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hr' : ratioD D bad r < ε / (2 * C) := by
    have := hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ratioD_nonneg _ _)] at this
    exact this
  have hr'' : C * ratioD D bad r < ε / 2 := by
    calc C * ratioD D bad r < C * (ε / (2 * C)) := by gcongr
      _ = ε / 2 := by field_simp
  have hrat : ratioD D bad r = (volume (bad ∩ D r)).toReal / (volume (D r)).toReal := rfl
  rw [setAverage_eq, smul_eq_mul, Measure.real]
  calc (volume (D r)).toReal⁻¹ * ∫ y in D r, |f y - a|
      ≤ (volume (D r)).toReal⁻¹ * (ε / 2 * (volume (D r)).toReal +
          C * (volume (bad ∩ D r)).toReal) := by gcongr
    _ = ε / 2 + C * ratioD D bad r := by rw [hrat]; field_simp
    _ < ε := by linarith

/-- (H) superlevel sets of density `1` below `a` and `0` above `a` (for `t` in a dense set) give
bad sets `{|f - a| > ε}` of density `0`. -/
theorem tendsto_ratioD_bad_of_levels (hD : GoodFam D) (hf : Measurable f) {T : Set ℝ}
    (hT : Dense T) (a : ℝ)
    (h1 : ∀ t ∈ T, t < a → Tendsto (ratioD D {y | t < f y}) (𝓝[>] 0) (𝓝 1))
    (h0 : ∀ t ∈ T, a < t → Tendsto (ratioD D {y | t < f y}) (𝓝[>] 0) (𝓝 0)) :
    ∀ ε > 0, Tendsto (ratioD D {y | ε < |f y - a|}) (𝓝[>] 0) (𝓝 0) := by
  intro ε hε
  obtain ⟨s₁, hs₁T, hs₁⟩ := hT.exists_mem_open (isOpen_Ioo (a := a - ε) (b := a))
    ⟨a - ε / 2, by constructor <;> linarith⟩
  obtain ⟨s₂, hs₂T, hs₂⟩ := hT.exists_mem_open (isOpen_Ioo (a := a) (b := a + ε))
    ⟨a + ε / 2, by constructor <;> linarith⟩
  have hm1 : MeasurableSet {y | s₁ < f y} := measurableSet_lt measurable_const hf
  have c1 := tendsto_ratioD_compl hD hm1 (h1 s₁ hs₁T hs₁.2 |>.congr fun _ ↦ rfl)
  have c2 := h0 s₂ hs₂T hs₂.1
  have hsum := c1.add c2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun r ↦ ratioD_nonneg _ r) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine (ratioD_mono hD (S' := {y | s₁ < f y}ᶜ ∪ {y | s₂ < f y}) ?_ hr).trans
    (ratioD_union_le hD _ _ hr)
  intro y hy
  simp only [mem_ofPred_eq] at hy
  rcases lt_abs.1 hy with h | h
  · right; simp only [mem_ofPred_eq]; linarith [hs₂.2]
  · left; simp only [mem_compl_iff, mem_ofPred_eq, not_lt]; linarith [hs₁.1]

end Levels

section Specializations

variable {f : E → ℝ}

theorem goodFam_closedBall [Nontrivial E] (x : E) : GoodFam (fun r ↦ closedBall x r) :=
  fun _ hr ↦ ⟨measurableSet_closedBall, measure_closedBall_pos _ _ hr, measure_closedBall_lt_top⟩

theorem goodFam_halfBall [Nontrivial E] {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) (x : E) :
    GoodFam (fun r ↦ halfBall x ν r) := by
  intro r hr
  refine ⟨measurableSet_halfBall x ν r, ?_, ?_⟩
  · have h := two_mul_volume_halfBall hν x r
    have hp := measure_closedBall_pos (volume : Measure E) x hr
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at h
    exact hp.ne' h.symm
  · exact (measure_mono (inter_subset_left : halfBall x ν r ⊆ closedBall x r)).trans_lt
      measure_closedBall_lt_top

/-- Level densities on balls give an `L¹` approximate limit (bounded `f`). -/
theorem hasApproxLimit_of_levelDensity [Nontrivial E] (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {T : Set ℝ} (hT : Dense T) (x : E) (a : ℝ)
    (h1 : ∀ t ∈ T, t < a →
      Tendsto (ratioD (fun r ↦ closedBall x r) {y | t < f y}) (𝓝[>] 0) (𝓝 1))
    (h0 : ∀ t ∈ T, a < t →
      Tendsto (ratioD (fun r ↦ closedBall x r) {y | t < f y}) (𝓝[>] 0) (𝓝 0)) :
    HasApproxLimit f x a :=
  tendsto_setAverage_abs_of_density (goodFam_closedBall x) hf hM a
    (tendsto_ratioD_bad_of_levels (goodFam_closedBall x) hf hT a h1 h0)

/-- Level densities on half balls give an `L¹` one-sided approximate limit (bounded `f`). -/
theorem hasApproxLimitHalf_of_levelDensity [Nontrivial E] (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {T : Set ℝ} (hT : Dense T) (x : E) {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0)
    (a : ℝ)
    (h1 : ∀ t ∈ T, t < a →
      Tendsto (ratioD (fun r ↦ halfBall x ν r) {y | t < f y}) (𝓝[>] 0) (𝓝 1))
    (h0 : ∀ t ∈ T, a < t →
      Tendsto (ratioD (fun r ↦ halfBall x ν r) {y | t < f y}) (𝓝[>] 0) (𝓝 0)) :
    HasApproxLimitHalf f x ν a :=
  tendsto_setAverage_abs_of_density (goodFam_halfBall hν x) hf hM a
    (tendsto_ratioD_bad_of_levels (goodFam_halfBall hν x) hf hT a h1 h0)

/-- The ball-ratio `volRatio` is the `closedBall` ratio. -/
theorem volRatio_eq_closedBall [Nontrivial E] (A : Set E) (x : E) (r : ℝ) :
    ratioD (fun r ↦ closedBall x r) A r = volRatio A x r := by
  unfold ratioD volRatio
  rw [volume_inter_closedBall_eq_ball]
  have := volume_inter_closedBall_eq_ball (univ : Set E) x r
  rw [univ_inter, univ_inter] at this
  rw [this]

end Specializations

end BV
