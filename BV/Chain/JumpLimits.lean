/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain
import BV.ForMathlib.Functional
import BV.Vector.JumpSet

/-!
# Approximate upper and lower limits at a jump point

If `f` is integrable near `x` and has an approximate jump at `x` with one-sided limits `a`, `b`
(`IsApproxJump f x a b ν`), then `f⁺(x) = max a b` and `f⁻(x) = min a b`.

By Chebyshev's inequality, the points of the half ball `{ν(y - x) > 0}` where `|f - a| ≥ δ` have
relative volume in `B_r(x)` tending to `0`, and similarly on the other side; the two half balls
cover `B_r(x)` up to a null set. Hence `{f > t}` has density `0` at `x` for `t > max a b` and
density `1` for `t < min a b`, and density `0` fails for `t < max a b`, density `1` for
`t > min a b`.

## Main declarations

* `IsApproxJump.apLimsup_eq_max`, `IsApproxJump.apLiminf_eq_min`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

namespace JumpLimits

/-! ### Relative volumes in balls -/

/-- The relative volume `|A ∩ B_r(x)| / |B_r(x)|`, in `[0, ∞]`. -/
def ballRatio (A : Set E) (x : E) (r : ℝ) : ℝ≥0∞ :=
  volume (A ∩ closedBall x r) / volume (closedBall x r)

theorem ballRatio_le_one (A : Set E) (x : E) (r : ℝ) : ballRatio A x r ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)

theorem ballRatio_ne_top (A : Set E) (x : E) (r : ℝ) : ballRatio A x r ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ballRatio_le_one A x r)

/-- Densities in terms of `ballRatio`. -/
theorem hasDensity_iff_ballRatio [Nontrivial E] {c : ℝ} (hc : 0 ≤ c) {A : Set E} {x : E} :
    HasDensity c A x ↔ Tendsto (ballRatio A x) (𝓝[>] 0) (𝓝 (ENNReal.ofReal c)) := by
  have h : ratioD (fun r ↦ closedBall x r) A = fun r ↦ (ballRatio A x r).toReal :=
    funext fun r ↦ by rw [ballRatio, ENNReal.toReal_div]; rfl
  rw [hasDensity_iff_ratioD, h]
  conv_lhs => rw [← ENNReal.toReal_ofReal hc]
  exact ENNReal.tendsto_toReal_iff (ballRatio_ne_top A x) ENNReal.ofReal_ne_top

theorem ballRatio_add_compl {A : Set E} (hA : MeasurableSet A) (x : E) {r : ℝ} (hr : 0 < r) :
    ballRatio A x r + ballRatio Aᶜ x r = 1 := by
  rw [ballRatio, ballRatio, ENNReal.div_add_div_same, ← measure_union
    (disjoint_compl_right.mono inter_subset_left inter_subset_left)
    (hA.compl.inter measurableSet_closedBall), ← union_inter_distrib_right, union_compl_self,
    univ_inter, ENNReal.div_self (measure_closedBall_pos _ _ hr).ne'
    measure_closedBall_lt_top.ne]

theorem tendsto_ballRatio_compl {A : Set E} (hA : MeasurableSet A) {x : E} {c : ℝ≥0∞}
    (h : Tendsto (ballRatio A x) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (ballRatio Aᶜ x) (𝓝[>] 0) (𝓝 (1 - c)) := by
  refine (ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl ENNReal.one_ne_top)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← ballRatio_add_compl hA x hr, ENNReal.add_sub_cancel_left (ballRatio_ne_top A x r)]

/-- The two open half balls of `B_r(x)` cover it up to a null set. -/
theorem volume_closedBall_diff_halfBalls {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) (x : E) (r : ℝ) :
    volume (closedBall x r \ (halfBall x ν r ∪ halfBall x (-ν) r)) = 0 := by
  have hd : Disjoint (halfBall x ν r) (halfBall x (-ν) r) := Set.disjoint_left.2 fun y h1 h2 ↦ by
    have h1' := (mem_halfBall.1 h1).2
    have h2' := (mem_halfBall.1 h2).2
    rw [neg_apply] at h2'
    linarith
  rw [measure_sdiff (union_subset (halfBall_subset x ν r) (halfBall_subset x (-ν) r))
    ((measurableSet_halfBall x ν r).union (measurableSet_halfBall x (-ν) r)).nullMeasurableSet
    (measure_union_ne_top (volume_halfBall_ne_top ν x r) (volume_halfBall_ne_top (-ν) x r)),
    measure_union hd (measurableSet_halfBall x (-ν) r), volume_halfBall_add hν x r, tsub_self]

/-- **Chebyshev**: if `⨍⁻_{H r} |f - c| → 0` with `H r ⊆ B_r(x)`, then the relative volume of
`{|f - c| ≥ δ} ∩ H r` in `B_r(x)` tends to `0`. -/
theorem tendsto_chebyshev {f : E → ℝ} (hf : Measurable f) {x : E} {H : ℝ → Set E}
    (hH : ∀ r, H r ⊆ closedBall x r) {c : ℝ}
    (hc : Tendsto (fun r ↦ ⨍⁻ y in H r, ‖f y - c‖ₑ) (𝓝[>] 0) (𝓝 0)) {δ : ℝ≥0∞} (hδ : δ ≠ 0)
    (hδ' : δ ≠ ∞) :
    Tendsto (fun r ↦ volume ({y | δ ≤ ‖f y - c‖ₑ} ∩ H r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 0) := by
  have h2 : Tendsto (fun r ↦ (⨍⁻ y in H r, ‖f y - c‖ₑ) / δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const hc (Or.inr hδ)
  have hg : Measurable fun y ↦ ‖f y - c‖ₑ := (hf.sub_const c).eNorm
  have hm : MeasurableSet {y | δ ≤ ‖f y - c‖ₑ} := measurableSet_le measurable_const hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun r ↦ ?_
  calc volume ({y | δ ≤ ‖f y - c‖ₑ} ∩ H r) / volume (closedBall x r)
      ≤ volume ({y | δ ≤ ‖f y - c‖ₑ} ∩ H r) / volume (H r) :=
        ENNReal.div_le_div_left (measure_mono (hH r)) _
    _ ≤ ((∫⁻ y in H r, ‖f y - c‖ₑ) / δ) / volume (H r) := by
        refine ENNReal.div_le_div_right ?_ _
        rw [← Measure.restrict_apply hm]
        exact meas_ge_le_lintegral_div hg.aemeasurable hδ hδ'
    _ = (⨍⁻ y in H r, ‖f y - c‖ₑ) / δ := by rw [setLAverage_eq, ENNReal.div_right_comm]

theorem ofReal_sub_le_of_lt {c t s : ℝ} (hs : t < s) : ENNReal.ofReal (t - c) ≤ ‖s - c‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (s - c)])

theorem ofReal_sub_le_of_le {c t s : ℝ} (hs : s ≤ t) : ENNReal.ofReal (c - t) ≤ ‖s - c‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (c - s)])

theorem ofReal_sub_ne_zero {c t : ℝ} (h : c < t) : ENNReal.ofReal (t - c) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (sub_pos.2 h)).ne'

/-! ### Jump points with averages in `[0, ∞]` -/

/-- An approximate jump of `f` at `x`, with the averages taken in `[0, ∞]`. -/
structure IsLJump (f : E → ℝ) (x : E) (ν : E →L[ℝ] ℝ) (a b : ℝ) : Prop where
  ne_zero : ν ≠ 0
  pos : Tendsto (fun r ↦ ⨍⁻ y in halfBall x ν r, ‖f y - a‖ₑ) (𝓝[>] 0) (𝓝 0)
  neg : Tendsto (fun r ↦ ⨍⁻ y in halfBall x (-ν) r, ‖f y - b‖ₑ) (𝓝[>] 0) (𝓝 0)

theorem _root_.BV.IsApproxJump.isLJump {f : E → ℝ} {x : E} {a b : ℝ} {ν : E →L[ℝ] ℝ}
    (hf : IntegrableNear f x) (h : IsApproxJump f x a b ν) : IsLJump f x ν a b :=
  ⟨ne_zero_of_norm_eq_one h.norm_eq,
    (hf.tendsto_setLAverage_iff (halfBall_subset x ν) a).2 h.pos,
    (hf.tendsto_setLAverage_iff (halfBall_subset x (-ν)) b).2 h.neg⟩

/-- Reversing the normal exchanges the one-sided limits. -/
theorem IsLJump.swap {f : E → ℝ} {x : E} {ν : E →L[ℝ] ℝ} {a b : ℝ} (h : IsLJump f x ν a b) :
    IsLJump f x (-ν) b a :=
  ⟨neg_ne_zero.2 h.ne_zero, h.neg, by simpa only [neg_neg] using h.pos⟩

/-- A set whose points are, on each side, at distance `≥ δ` from the one-sided limit has
density `0` at a jump point. -/
theorem tendsto_ballRatio_zero {f : E → ℝ} (hf : Measurable f) {x : E} {ν : E →L[ℝ] ℝ}
    {a b : ℝ} (h : IsLJump f x ν a b) {A : Set E} {δa δb : ℝ≥0∞} (ha : δa ≠ 0) (ha' : δa ≠ ∞)
    (hb : δb ≠ 0) (hb' : δb ≠ ∞)
    (hA : ∀ y ∈ A, (0 < ν (y - x) → δa ≤ ‖f y - a‖ₑ) ∧ (ν (y - x) < 0 → δb ≤ ‖f y - b‖ₑ)) :
    Tendsto (ballRatio A x) (𝓝[>] 0) (𝓝 0) := by
  have h3 := (tendsto_chebyshev hf (halfBall_subset x ν) h.pos ha ha').add
    (tendsto_chebyshev hf (halfBall_subset x (-ν)) h.neg hb hb')
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ zero_le)
    fun r ↦ ?_
  rw [ballRatio, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  calc volume (A ∩ closedBall x r)
      ≤ volume ((({y | δa ≤ ‖f y - a‖ₑ} ∩ halfBall x ν r) ∪
          ({y | δb ≤ ‖f y - b‖ₑ} ∩ halfBall x (-ν) r)) ∪
          (closedBall x r \ (halfBall x ν r ∪ halfBall x (-ν) r))) := by
        refine measure_mono fun y ⟨hyA, hyB⟩ ↦ ?_
        rcases lt_trichotomy 0 (ν (y - x)) with hp | h0 | hn
        · exact Or.inl (Or.inl ⟨(hA y hyA).1 hp, mem_halfBall.2 ⟨hyB, hp⟩⟩)
        · refine Or.inr ⟨hyB, fun hU ↦ hU.elim (fun h ↦ (mem_halfBall.1 h).2.ne h0) fun h ↦ ?_⟩
          have := (mem_halfBall.1 h).2
          rw [neg_apply, ← h0, neg_zero] at this
          exact lt_irrefl _ this
        · refine Or.inl (Or.inr ⟨(hA y hyA).2 hn, mem_halfBall.2 ⟨hyB, ?_⟩⟩)
          rw [neg_apply]
          linarith
    _ ≤ _ := by
        refine (measure_union_le _ _).trans ?_
        rw [volume_closedBall_diff_halfBalls h.ne_zero, add_zero]
        exact measure_union_le _ _

/-- A set containing, on the positive side, the points at distance `< δ` from the one-sided
limit does not have density `0` at a jump point. -/
theorem not_tendsto_ballRatio_zero {f : E → ℝ} (hf : Measurable f) {x : E} {ν : E →L[ℝ] ℝ}
    {a b : ℝ} (h : IsLJump f x ν a b) {A : Set E} {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ∞)
    (hA : ∀ y ∉ A, δ ≤ ‖f y - a‖ₑ) :
    ¬ Tendsto (ballRatio A x) (𝓝[>] 0) (𝓝 0) := by
  intro hT
  have hb := tendsto_chebyshev hf (halfBall_subset x ν) h.pos hδ hδ'
  have hs := ENNReal.Tendsto.const_mul (a := 2) (hT.add hb) (Or.inr (by simp))
  rw [add_zero, mul_zero] at hs
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    refine ge_of_tendsto hs ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← ENNReal.div_self (measure_closedBall_pos volume x hr).ne'
      measure_closedBall_lt_top.ne, ballRatio, ← ENNReal.add_div, ← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    rw [← two_mul_volume_halfBall h.ne_zero x r]
    gcongr
    refine (measure_mono fun y hy ↦ ?_).trans (measure_union_le _ _)
    by_cases hyA : y ∈ A
    · exact Or.inl ⟨hyA, halfBall_subset x ν r hy⟩
    · exact Or.inr ⟨hA y hyA, hy⟩
  exact absurd h1 (by norm_num)

section Limits

variable [Nontrivial E] {f : E → ℝ} (hf : Measurable f) {x : E} {ν : E →L[ℝ] ℝ} {a b : ℝ}
  (h : IsLJump f x ν a b)
include hf h

theorem hasDensity_zero_of_max_lt {t : ℝ} (ht : max a b < t) : HasDensity 0 {y | t < f y} x := by
  rw [hasDensity_iff_ballRatio le_rfl, ENNReal.ofReal_zero]
  have ha : a < t := (le_max_left a b).trans_lt ht
  have hb : b < t := (le_max_right a b).trans_lt ht
  exact tendsto_ballRatio_zero hf h (ofReal_sub_ne_zero ha) ENNReal.ofReal_ne_top
    (ofReal_sub_ne_zero hb) ENNReal.ofReal_ne_top fun y hy ↦
      ⟨fun _ ↦ ofReal_sub_le_of_lt hy, fun _ ↦ ofReal_sub_le_of_lt hy⟩

theorem hasDensity_one_of_lt_min {t : ℝ} (ht : t < min a b) : HasDensity 1 {y | t < f y} x := by
  rw [hasDensity_iff_ballRatio zero_le_one, ENNReal.ofReal_one]
  have ha : t < a := ht.trans_le (min_le_left a b)
  have hb : t < b := ht.trans_le (min_le_right a b)
  have hm : MeasurableSet {y | t < f y}ᶜ := (measurableSet_lt measurable_const hf).compl
  have h0 := tendsto_ballRatio_zero (A := {y | t < f y}ᶜ) hf h (ofReal_sub_ne_zero ha)
    ENNReal.ofReal_ne_top (ofReal_sub_ne_zero hb) ENNReal.ofReal_ne_top fun y hy ↦
      ⟨fun _ ↦ ofReal_sub_le_of_le (not_lt.1 hy), fun _ ↦ ofReal_sub_le_of_le (not_lt.1 hy)⟩
  simpa using tendsto_ballRatio_compl hm h0

theorem not_hasDensity_zero_of_lt_max {t : ℝ} (ht : t < max a b) :
    ¬ HasDensity 0 {y | t < f y} x := by
  rw [hasDensity_iff_ballRatio le_rfl, ENNReal.ofReal_zero]
  rcases le_total b a with hab | hab
  · rw [max_eq_left hab] at ht
    exact not_tendsto_ballRatio_zero hf h (ofReal_sub_ne_zero ht) ENNReal.ofReal_ne_top
      fun y hy ↦ ofReal_sub_le_of_le (not_lt.1 hy)
  · rw [max_eq_right hab] at ht
    exact not_tendsto_ballRatio_zero hf h.swap (ofReal_sub_ne_zero ht)
      ENNReal.ofReal_ne_top fun y hy ↦ ofReal_sub_le_of_le (not_lt.1 hy)

theorem not_hasDensity_one_of_min_lt {t : ℝ} (ht : min a b < t) :
    ¬ HasDensity 1 {y | t < f y} x := by
  rw [hasDensity_iff_ballRatio zero_le_one, ENNReal.ofReal_one]
  intro h1
  have h0 := tendsto_ballRatio_compl (measurableSet_lt measurable_const hf) h1
  rw [tsub_self] at h0
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at ht
    exact not_tendsto_ballRatio_zero hf h (ofReal_sub_ne_zero ht) ENNReal.ofReal_ne_top
      (fun y hy ↦ ofReal_sub_le_of_lt (not_not.1 hy)) h0
  · rw [min_eq_right hab] at ht
    exact not_tendsto_ballRatio_zero hf h.swap (ofReal_sub_ne_zero ht)
      ENNReal.ofReal_ne_top (fun y hy ↦ ofReal_sub_le_of_lt (not_not.1 hy)) h0

end Limits

end JumpLimits

open JumpLimits

variable {f : E → ℝ} {x : E} {a b : ℝ} {ν : E →L[ℝ] ℝ}

/-- **The approximate upper limit at a jump point**: if `f` is Borel, integrable near `x`, and has
an approximate jump at `x` with one-sided limits `a`, `b`, then `f⁺(x) = max a b`. -/
theorem IsApproxJump.apLimsup_eq_max (hf : Measurable f) (hfi : IntegrableNear f x)
    (h : IsApproxJump f x a b ν) : apLimsup f x = max a b := by
  have hJ := h.isLJump hfi
  have := ContinuousLinearMap.nontrivial_of_ne_zero hJ.ne_zero
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨max a b + 1, trivial, hasDensity_zero_of_max_lt hf hJ (by linarith)⟩
    (fun t ht ↦ le_of_not_gt fun hlt ↦ not_hasDensity_zero_of_lt_max hf hJ hlt ht.2)
    fun w hw ↦ ⟨(max a b + w) / 2, ⟨trivial, hasDensity_zero_of_max_lt hf hJ (by linarith)⟩,
      by linarith⟩

/-- **The approximate lower limit at a jump point**: if `f` is Borel, integrable near `x`, and has
an approximate jump at `x` with one-sided limits `a`, `b`, then `f⁻(x) = min a b`. -/
theorem IsApproxJump.apLiminf_eq_min (hf : Measurable f) (hfi : IntegrableNear f x)
    (h : IsApproxJump f x a b ν) : apLiminf f x = min a b := by
  have hJ := h.isLJump hfi
  have := ContinuousLinearMap.nontrivial_of_ne_zero hJ.ne_zero
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨min a b - 1, trivial, hasDensity_one_of_lt_min hf hJ (by linarith)⟩
    (fun t ht ↦ le_of_not_gt fun hlt ↦ not_hasDensity_one_of_min_lt hf hJ hlt ht.2)
    fun w hw ↦ ⟨(min a b + w) / 2, ⟨trivial, hasDensity_one_of_lt_min hf hJ (by linarith)⟩,
      by linarith⟩

end BV
