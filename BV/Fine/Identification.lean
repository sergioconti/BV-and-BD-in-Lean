/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Fine.JumpModulus

/-!
# `S_f = {α < β}` for bounded `f`

For bounded measurable `f` and a dense set `T`, a point `x` is an approximate discontinuity point of
`f` iff `α(x) < β(x)`, where `α`, `β` are the lower/upper approximate levels (`levelAlpha`,
`levelBeta`).

## Main declarations

* `mem_approxDiscSet_iff`: `S_f = {α < β}`.
* `jumpRegion_identification`: for bounded `f ∈ BV(Ω)`, `Ω ∩ {α < β} = Ω ∩ S_f`, and it agrees
  with `J_f` up to a `μH[n-1]`-null set.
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

/-- Chebyshev: the relative measure of `{|f - a| > ε}` in `B_r(x)` is at most `⨍|f - a| / ε`. -/
theorem ratioD_bad_le (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    {r : ℝ} (hr : 0 < r) :
    ratioD (fun r ↦ closedBall x r) {y | ε < |f y - a|} r ≤
      (⨍ y in closedBall x r, |f y - a|) / ε := by
  set μ : Measure E := volume.restrict (closedBall x r) with hμ
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hint : Integrable (fun y ↦ |f y - a|) μ := by
    refine Integrable.of_bound (C := M + |a|) (hf.sub_const a).abs.aestronglyMeasurable ?_
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    calc |f y - a| ≤ |f y| + |a| := abs_sub _ _
      _ ≤ M + |a| := by linarith [hM y]
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun y ↦ abs_nonneg (f y - a)) hint ε
  have hVpos : 0 < (volume (closedBall x r)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne
  have hbad : (volume ({y | ε < |f y - a|} ∩ closedBall x r)).toReal ≤
      μ.real {y | ε ≤ |f y - a|} := by
    rw [Measure.real, hμ, Measure.restrict_apply'
      (measurableSet_closedBall)]
    refine ENNReal.toReal_mono ?_ (measure_mono ?_)
    · exact ((measure_mono (inter_subset_right (s := {y | ε ≤ |f y - a|}))).trans_lt
        measure_closedBall_lt_top).ne
    · intro y hy; exact ⟨le_of_lt (show ε < _ from hy.1), hy.2⟩
  unfold ratioD
  rw [setAverage_eq, smul_eq_mul, div_le_iff₀ hVpos]
  have hμr : μ.real univ = (volume (closedBall x r)).toReal := by
    rw [Measure.real, hμ, Measure.restrict_apply_univ]
  have h2 : ε * (volume ({y | ε < |f y - a|} ∩ closedBall x r)).toReal ≤
      ∫ y in closedBall x r, |f y - a| := by
    calc ε * (volume ({y | ε < |f y - a|} ∩ closedBall x r)).toReal
        ≤ ε * μ.real {y | ε ≤ |f y - a|} := by gcongr
      _ ≤ _ := hcheb
  have hVr : (volume.real (closedBall x r)) = (volume (closedBall x r)).toReal := rfl
  rw [hVr]
  calc (volume ({y | ε < |f y - a|} ∩ closedBall x r)).toReal
      = ε⁻¹ * (ε * (volume ({y | ε < |f y - a|} ∩ closedBall x r)).toReal) := by
        field_simp
    _ ≤ ε⁻¹ * ∫ y in closedBall x r, |f y - a| := by gcongr
    _ = _ := by
        field_simp

theorem tendsto_ratioD_bad_of_approxLimit (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) {a : ℝ}
    (h : HasApproxLimit f x a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (ratioD (fun r ↦ closedBall x r) {y | ε < |f y - a|}) (𝓝[>] 0) (𝓝 0) := by
  have h2 : Tendsto (fun r : ℝ ↦ (⨍ y in closedBall x r, |f y - a|) / ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.div_const ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun r ↦ ratioD_nonneg _ r) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using ratioD_bad_le hf hM a hε hr

theorem hasDensity_zero_of_lt_approx (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) {a t : ℝ}
    (h : HasApproxLimit f x a) (ht : a < t) : HasDensity 0 {y | t < f y} x := by
  rw [hasDensity_iff_ratioD]
  refine tendsto_ratioD_mono_zero (goodFam_closedBall x) ?_
    (tendsto_ratioD_bad_of_approxLimit hf hM h (sub_pos.2 ht))
  intro y hy
  have : t < f y := hy
  change t - a < |f y - a|
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem hasDensity_one_of_gt_approx (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) {a t : ℝ}
    (h : HasApproxLimit f x a) (ht : t < a) : HasDensity 1 {y | t < f y} x := by
  rw [hasDensity_iff_ratioD]
  have hc : Tendsto (ratioD (fun r ↦ closedBall x r) {y | t < f y}ᶜ) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_ratioD_mono_zero (goodFam_closedBall x) ?_
      (tendsto_ratioD_bad_of_approxLimit hf hM h (half_pos (sub_pos.2 ht)))
    intro y hy
    have : ¬ t < f y := hy
    push Not at this
    change (a - t) / 2 < |f y - a|
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hmeas : MeasurableSet {y | t < f y} := measurableSet_lt measurable_const hf
  have : Tendsto (fun r ↦ 1 - ratioD (fun r ↦ closedBall x r) {y | t < f y}ᶜ r) (𝓝[>] 0)
      (𝓝 (1 - 0)) := tendsto_const_nhds.sub hc
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [ratioD_compl (goodFam_closedBall x) hmeas hr]; ring

variable (hM : ∀ y, |f y| ≤ M) (hT : Dense T) (hf : Measurable f)
include hM hT hf

/-- For bounded measurable `f` and dense `T`: `S_f = {α < β}`. -/
theorem mem_approxDiscSet_iff : x ∈ approxDiscSet f ↔ levelAlpha T f x < levelBeta T f x := by
  obtain ⟨hne1, hb1⟩ := levelAlpha_bounds (x := x) hM hT
  obtain ⟨hne0, hb0⟩ := levelBeta_bounds (x := x) hM hT
  have hle := levelAlpha_le_levelBeta (x := x) hM hT
  constructor
  · intro hS
    by_contra hlt
    have heq : levelAlpha T f x = levelBeta T f x := le_antisymm hle (not_lt.1 hlt)
    refine hS ⟨levelAlpha T f x, hasApproxLimit_of_levelDensity hf hM hT x _ ?_ ?_⟩
    · intro t _ ht
      obtain ⟨s, ⟨-, hs⟩, hts⟩ := exists_lt_of_lt_csSup hne1 ht
      rw [hasDensity_iff_ratioD] at hs
      exact tendsto_ratioD_mono_one (goodFam_closedBall x) (fun y hy ↦ lt_trans hts hy) hs
    · intro t _ ht
      rw [heq] at ht
      obtain ⟨s, ⟨-, hs⟩, hst⟩ := exists_lt_of_csInf_lt hne0 ht
      rw [hasDensity_iff_ratioD] at hs
      exact tendsto_ratioD_mono_zero (goodFam_closedBall x) (fun y hy ↦ lt_trans hst hy) hs
  · intro hlt ⟨a, ha⟩
    have h1 : levelBeta T f x ≤ a := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨t, htT, ht⟩ := hT.exists_mem_open isOpen_Ioo
        (⟨a + ε / 2, by constructor <;> linarith⟩ : (Ioo a (a + ε)).Nonempty)
      exact lt_of_le_of_lt (csInf_le hb0 ⟨htT, hasDensity_zero_of_lt_approx hf hM ha ht.1⟩) ht.2
    have h2 : a ≤ levelAlpha T f x := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨t, htT, ht⟩ := hT.exists_mem_open isOpen_Ioo
        (⟨a - ε / 2, by constructor <;> linarith⟩ : (Ioo (a - ε) a).Nonempty)
      have : t ≤ levelAlpha T f x := le_csSup hb1 ⟨htT, hasDensity_one_of_gt_approx hf hM ha ht.2⟩
      linarith [ht.1]
    linarith

end

section

variable {Ω : TopologicalSpace.Opens E} {f : E → ℝ} {M : ℝ} {T : Set ℝ}

/-- **Identification of the jump region** for bounded `BV` functions: `Ω ∩ {α < β}` equals
`Ω ∩ S_f`, and agrees with the approximate jump set `J_f` up to `μH[n-1]`-null sets. -/
theorem jumpRegion_identification (hf : Measurable f) (hM : ∀ y, |f y| ≤ M)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) (hT : Dense T) :
    {x | x ∈ (Ω : Set E) ∧ levelAlpha T f x < levelBeta T f x} =
        {x | x ∈ (Ω : Set E) ∧ x ∈ approxDiscSet f} ∧
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
        ({x | x ∈ (Ω : Set E) ∧ levelAlpha T f x < levelBeta T f x} \ jumpSet f) = 0 ∧
      (Ω : Set E) ∩ jumpSet f ⊆ {x | x ∈ (Ω : Set E) ∧ levelAlpha T f x < levelBeta T f x} := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have heq : {x | x ∈ (Ω : Set E) ∧ levelAlpha T f x < levelBeta T f x} =
      {x | x ∈ (Ω : Set E) ∧ x ∈ approxDiscSet f} := by
    ext x; simp only [mem_ofPred_eq, mem_approxDiscSet_iff hM hT hf]
  have hloc : LocallyIntegrable f := by
    intro x
    exact ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
      Measure.integrableOn_of_bounded (M := M) measure_closedBall_lt_top.ne
        hf.aestronglyMeasurable (ae_of_all _ fun y ↦ by simpa using hM y)⟩
  refine ⟨heq, ?_, fun x hx ↦ ?_⟩
  · rw [heq]; exact (federerVolpert_bounded' hf hM hfi hV hp).choose_spec.2.2
  · refine ⟨hx.1, ?_⟩
    rw [← mem_approxDiscSet_iff hM hT hf]
    exact jumpSet_subset_approxDiscSet hloc hx.2

end

end BV
