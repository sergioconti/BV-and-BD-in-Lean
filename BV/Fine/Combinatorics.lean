/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Fine.ApproxLimit
import BV.Fine.SuperlevelSets

/-!
# The pointwise combinatorics of superlevel-set densities

At a point `x`, suppose every superlevel set `E_t = {f > t}`, `t ∈ T` (`T` dense), either has
density `1` or `0` at `x`, or `x` lies in an abstract set `RB t` (the reduced boundary) at which
`E_t` has density `1/2` and half-ball densities `1`/`0` in a common direction. Then either `f` has
an approximate limit at `x`, or `x ∈ RB t` for some `t` and `x` is an approximate jump point of `f`.

## Main declarations

* `pointwise_dichotomy`: the statement above.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

section Half

variable [Nontrivial E] {ν : E →L[ℝ] ℝ} {x : E}

theorem ratioD_halfBall_le (hν : ν ≠ 0) (S : Set E) {r : ℝ} (hr : 0 < r) :
    ratioD (fun r ↦ halfBall x ν r) S r ≤ 2 * ratioD (fun r ↦ closedBall x r) S r := by
  have h := two_mul_volume_halfBall hν x r
  have hfin : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hfin' : volume (halfBall x ν r) ≠ ∞ :=
    ((measure_mono (inter_subset_left : halfBall x ν r ⊆ closedBall x r)).trans_lt
      measure_closedBall_lt_top).ne
  have h2 : 2 * (volume (halfBall x ν r)).toReal = (volume (closedBall x r)).toReal := by
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have hpos : 0 < (volume (closedBall x r)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' hfin
  have hle : (volume (S ∩ halfBall x ν r)).toReal ≤ (volume (S ∩ closedBall x r)).toReal :=
    ENNReal.toReal_mono ((measure_mono inter_subset_right).trans_lt
      measure_closedBall_lt_top).ne
      (measure_mono (inter_subset_inter_right _ (inter_subset_left)))
  have hh : 0 < (volume (halfBall x ν r)).toReal := by linarith
  unfold ratioD
  have : 2 * ((volume (S ∩ closedBall x r)).toReal / (volume (closedBall x r)).toReal) =
      (volume (S ∩ closedBall x r)).toReal / (volume (halfBall x ν r)).toReal := by
    rw [← h2]; field_simp
  rw [this]
  gcongr

theorem tendsto_halfBall_zero_of_ball (hν : ν ≠ 0) {S : Set E}
    (h : Tendsto (ratioD (fun r ↦ closedBall x r) S) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (ratioD (fun r ↦ halfBall x ν r) S) (𝓝[>] 0) (𝓝 0) := by
  have h2 := h.const_mul 2
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun r ↦ ratioD_nonneg S r) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using ratioD_halfBall_le hν S hr

theorem tendsto_halfBall_one_of_ball (hν : ν ≠ 0) {S : Set E} (hS : MeasurableSet S)
    (h : Tendsto (ratioD (fun r ↦ closedBall x r) S) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (ratioD (fun r ↦ halfBall x ν r) S) (𝓝[>] 0) (𝓝 1) := by
  have h1 := tendsto_halfBall_zero_of_ball (x := x) hν
    (tendsto_ratioD_compl (goodFam_closedBall x) hS h)
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have := ratioD_compl (goodFam_halfBall hν x) hS.compl hr
  rw [compl_compl] at this
  exact this.symm

theorem ratioD_closedBall_univ (x : E) {r : ℝ} (hr : 0 < r) :
    ratioD (fun r ↦ closedBall x r) (univ : Set E) r = 1 := by
  unfold ratioD
  rw [univ_inter]
  exact div_self (ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne'
    measure_closedBall_lt_top.ne).ne'

theorem ratioD_empty (D : ℝ → Set E) (r : ℝ) : ratioD D (∅ : Set E) r = 0 := by
  simp [ratioD]

end Half

section Pointwise

variable [Nontrivial E] {f : E → ℝ} {M : ℝ} {T : Set ℝ} {x : E}

private theorem Et_antitone {s t : ℝ} (h : s ≤ t) : {y : E | t < f y} ⊆ {y | s < f y} :=
  fun _ hy ↦ lt_of_le_of_lt h hy

private theorem not_both {S : Set E}
    (h1 : Tendsto (ratioD (fun r ↦ closedBall x r) S) (𝓝[>] 0) (𝓝 1))
    (h0 : Tendsto (ratioD (fun r ↦ closedBall x r) S) (𝓝[>] 0) (𝓝 0)) : False := by
  have := tendsto_nhds_unique h1 h0
  norm_num at this

private theorem not_half_one {S : Set E}
    (h1 : Tendsto (ratioD (fun r ↦ closedBall x r) S) (𝓝[>] 0) (𝓝 1))
    (h0 : Tendsto (ratioD (fun r ↦ closedBall x r) S) (𝓝[>] 0) (𝓝 (1 / 2))) : False := by
  have := tendsto_nhds_unique h1 h0
  norm_num at this

private theorem not_half_zero {S : Set E}
    (h1 : Tendsto (ratioD (fun r ↦ closedBall x r) S) (𝓝[>] 0) (𝓝 0))
    (h0 : Tendsto (ratioD (fun r ↦ closedBall x r) S) (𝓝[>] 0) (𝓝 (1 / 2))) : False := by
  have := tendsto_nhds_unique h1 h0
  norm_num at this

theorem pointwise_dichotomy (hf : Measurable f) (hM : ∀ y, |f y| ≤ M) (hT : Dense T)
    (RB : ℝ → Set E) (nrm : ℝ → E →L[ℝ] ℝ)
    (tri : ∀ t ∈ T, x ∈ RB t ∨
      Tendsto (ratioD (fun r ↦ closedBall x r) {y | t < f y}) (𝓝[>] 0) (𝓝 1) ∨
      Tendsto (ratioD (fun r ↦ closedBall x r) {y | t < f y}) (𝓝[>] 0) (𝓝 0))
    (hhalf : ∀ t ∈ T, x ∈ RB t →
      Tendsto (ratioD (fun r ↦ closedBall x r) {y | t < f y}) (𝓝[>] 0) (𝓝 (1 / 2)))
    (hnrm : ∀ s ∈ T, ∀ t ∈ T, s < t → x ∈ RB s → x ∈ RB t → nrm s = nrm t)
    (hn0 : ∀ t ∈ T, x ∈ RB t → nrm t ≠ 0)
    (hone : ∀ t ∈ T, x ∈ RB t →
      Tendsto (ratioD (fun r ↦ halfBall x (nrm t) r) {y | t < f y}) (𝓝[>] 0) (𝓝 1))
    (hzero : ∀ t ∈ T, x ∈ RB t →
      Tendsto (ratioD (fun r ↦ halfBall x (-nrm t) r) {y | t < f y}) (𝓝[>] 0) (𝓝 0)) :
    x ∈ approxDiscSet f → (∃ t ∈ T, x ∈ RB t) ∧ x ∈ jumpSet f := by
  intro hS
  have hD := goodFam_closedBall (E := E) x
  have hmeas : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  -- notation
  set P1 : ℝ → Prop := fun t ↦
    Tendsto (ratioD (fun r ↦ closedBall x r) {y | t < f y}) (𝓝[>] 0) (𝓝 1) with hP1
  set P0 : ℝ → Prop := fun t ↦
    Tendsto (ratioD (fun r ↦ closedBall x r) {y | t < f y}) (𝓝[>] 0) (𝓝 0) with hP0
  have mono1 : ∀ s t, s ≤ t → P1 t → P1 s := fun s t h ht ↦
    tendsto_ratioD_mono_one hD (Et_antitone h) ht
  have mono0 : ∀ s t, s ≤ t → P0 s → P0 t := fun s t h hs ↦
    tendsto_ratioD_mono_zero hD (Et_antitone h) hs
  have bot1 : ∀ t, t < -M → P1 t := by
    intro t ht
    have : {y : E | t < f y} = univ := by
      ext y; simp only [mem_ofPred_eq, mem_univ, iff_true]
      have := (abs_le.1 (hM y)).1; linarith
    change Tendsto (ratioD (fun r ↦ closedBall x r) {y | t < f y}) _ _
    rw [this]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (ratioD_closedBall_univ x hr).symm
  have top0 : ∀ t, M ≤ t → P0 t := by
    intro t ht
    have : {y : E | t < f y} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have := (abs_le.1 (hM y)).2; linarith
    change Tendsto (ratioD (fun r ↦ closedBall x r) {y | t < f y}) _ _
    rw [this, show ratioD (fun r ↦ closedBall x r) (∅ : Set E) = fun _ ↦ 0 from
      funext (ratioD_empty _)]
    exact tendsto_const_nhds
  -- the set of levels at which `x` is in the reduced boundary
  by_cases hTH : ∃ t ∈ T, x ∈ RB t
  swap
  · -- no jump: approximate limit exists
    exfalso
    push Not at hTH
    set D : Set ℝ := {t ∈ T | P1 t} with hDdef
    obtain ⟨t₁, ht₁T, ht₁⟩ :=
      hT.exists_mem_open isOpen_Iio (⟨-M - 1, by simp⟩ : (Iio (-M)).Nonempty)
    have hne : D.Nonempty := ⟨t₁, ht₁T, bot1 t₁ ht₁⟩
    have hbdd : BddAbove D := ⟨M, fun t ht ↦ by
      by_contra hlt
      push Not at hlt
      exact not_both ht.2 (top0 t hlt.le)⟩
    set a := sSup D with ha
    refine hS ⟨a, hasApproxLimit_of_levelDensity hf hM hT x a ?_ ?_⟩
    · intro t htT hta
      obtain ⟨d, hd, htd⟩ := exists_lt_of_lt_csSup hne hta
      exact mono1 t d htd.le hd.2
    · intro t htT hat
      rcases tri t htT with h | h | h
      · exact absurd h (hTH t htT)
      · exact absurd (le_csSup hbdd ⟨htT, h⟩) (not_le.2 hat)
      · exact h
  · obtain ⟨t₀, ht₀T, ht₀⟩ := hTH
    refine ⟨⟨t₀, ht₀T, ht₀⟩, ?_⟩
    set TH : Set ℝ := {t ∈ T | x ∈ RB t} with hTHdef
    have hTHne : TH.Nonempty := ⟨t₀, ht₀T, ht₀⟩
    have hbounds : ∀ t ∈ TH, -M ≤ t ∧ t < M := by
      intro t ht
      refine ⟨?_, ?_⟩
      · by_contra h
        push Not at h
        exact not_half_one (bot1 t h) (hhalf t ht.1 ht.2)
      · by_contra h
        push Not at h
        exact not_half_zero (top0 t h) (hhalf t ht.1 ht.2)
    have hbddB : BddBelow TH := ⟨-M, fun t ht ↦ (hbounds t ht).1⟩
    have hbddA : BddAbove TH := ⟨M, fun t ht ↦ (hbounds t ht).2.le⟩
    set α := sInf TH with hα
    set β := sSup TH with hβ
    have hαβ : α ≤ β := (csInf_le hbddB hTHne.some_mem).trans (le_csSup hbddA hTHne.some_mem)
    have hαt : ∀ t ∈ TH, α ≤ t := fun t ht ↦ csInf_le hbddB ht
    have htβ : ∀ t ∈ TH, t ≤ β := fun t ht ↦ le_csSup hbddA ht
    set ν := nrm t₀ with hν
    have hνt : ∀ t ∈ TH, nrm t = ν := by
      intro t ht
      rcases lt_trichotomy t t₀ with h | h | h
      · exact hnrm t ht.1 t₀ ht₀T h ht.2 ht₀
      · rw [h]
      · exact (hnrm t₀ ht₀T t ht.1 h ht₀ ht.2).symm
    have hν0 : ν ≠ 0 := hn0 t₀ ht₀T ht₀
    have hnν0 : -ν ≠ 0 := neg_ne_zero.2 hν0
    -- consequences of monotonicity
    have hlow : ∀ t ∈ T, (∃ u ∈ TH, t < u) → x ∈ RB t ∨ P1 t := by
      rintro t htT ⟨u, hu, htu⟩
      rcases tri t htT with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (mono0 t u htu.le h) (fun h0 ↦ not_half_zero h0 (hhalf u hu.1 hu.2))
    have hhigh : ∀ t ∈ T, (∃ u ∈ TH, u < t) → x ∈ RB t ∨ P0 t := by
      rintro t htT ⟨u, hu, hut⟩
      rcases tri t htT with h | h | h
      · exact Or.inl h
      · exact absurd (mono1 u t hut.le h) (fun h1 ↦ not_half_one h1 (hhalf u hu.1 hu.2))
      · exact Or.inr h
    -- one-sided level densities
    have plus1 : ∀ t ∈ T, t < β →
        Tendsto (ratioD (fun r ↦ halfBall x ν r) {y | t < f y}) (𝓝[>] 0) (𝓝 1) := by
      intro t htT htβ'
      obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup hTHne htβ'
      rcases hlow t htT ⟨u, hu, htu⟩ with h | h
      · have := hone t htT h
        rwa [hνt t ⟨htT, h⟩] at this
      · exact tendsto_halfBall_one_of_ball hν0 (hmeas t) h
    have plus0 : ∀ t ∈ T, β < t →
        Tendsto (ratioD (fun r ↦ halfBall x ν r) {y | t < f y}) (𝓝[>] 0) (𝓝 0) := by
      intro t htT hβt
      rcases hhigh t htT ⟨t₀, ⟨ht₀T, ht₀⟩, lt_of_le_of_lt (htβ t₀ ⟨ht₀T, ht₀⟩) hβt⟩ with h | h
      · exact absurd (htβ t ⟨htT, h⟩) (not_le.2 hβt)
      · exact tendsto_halfBall_zero_of_ball hν0 h
    have minus1 : ∀ t ∈ T, t < α →
        Tendsto (ratioD (fun r ↦ halfBall x (-ν) r) {y | t < f y}) (𝓝[>] 0) (𝓝 1) := by
      intro t htT htα
      rcases hlow t htT ⟨t₀, ⟨ht₀T, ht₀⟩, lt_of_lt_of_le htα (hαt t₀ ⟨ht₀T, ht₀⟩)⟩ with h | h
      · exact absurd (hαt t ⟨htT, h⟩) (not_le.2 htα)
      · exact tendsto_halfBall_one_of_ball hnν0 (hmeas t) h
    have minus0 : ∀ t ∈ T, α < t →
        Tendsto (ratioD (fun r ↦ halfBall x (-ν) r) {y | t < f y}) (𝓝[>] 0) (𝓝 0) := by
      intro t htT hαt'
      obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt hTHne hαt'
      rcases hhigh t htT ⟨u, hu, hut⟩ with h | h
      · have := hzero t htT h
        rwa [hνt t ⟨htT, h⟩] at this
      · exact tendsto_halfBall_zero_of_ball hnν0 h
    by_cases hαβ' : α = β
    · -- no jump: approximate limit
      exfalso
      refine hS ⟨α, hasApproxLimit_of_levelDensity hf hM hT x α ?_ ?_⟩
      · intro t htT htα
        rcases hlow t htT ⟨t₀, ⟨ht₀T, ht₀⟩, lt_of_lt_of_le htα (hαt t₀ ⟨ht₀T, ht₀⟩)⟩ with h | h
        · exact absurd (hαt t ⟨htT, h⟩) (not_le.2 htα)
        · exact h
      · intro t htT hαt'
        rcases hhigh t htT ⟨t₀, ⟨ht₀T, ht₀⟩, lt_of_le_of_lt (htβ t₀ ⟨ht₀T, ht₀⟩)
          (hαβ' ▸ hαt' : β < t)⟩ with h | h
        · exact absurd (htβ t ⟨htT, h⟩) (not_le.2 (hαβ' ▸ hαt' : β < t))
        · exact h
    · exact ⟨ν, hν0, β, α, fun h ↦ hαβ' h.symm,
        hasApproxLimitHalf_of_levelDensity hf hM hT x hν0 β plus1 plus0,
        hasApproxLimitHalf_of_levelDensity hf hM hT x hnν0 α minus1 minus0⟩

end Pointwise

end BV
