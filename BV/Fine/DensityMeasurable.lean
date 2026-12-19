/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Fine.ApproxLimit
import BV.Fine.Levels

/-!
# Measurability of density sets and of the level functions `α`, `β`

## Main declarations

* `measurableSet_hasDensity`: `{x | HasDensity c A x}` is measurable for measurable `A`.
* `levelAlpha`, `levelBeta`: `α(x) = sup{t ∈ T : {f>t} has density 1 at x}`,
  `β(x) = inf{t ∈ T : {f>t} has density 0 at x}`; both are measurable for bounded measurable `f`
  (`measurable_levelAlpha`, `measurable_levelBeta`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

theorem measurable_volume_inter_ball {A : Set E} (hA : MeasurableSet A) (r : ℝ) :
    Measurable fun x : E ↦ volume (A ∩ ball x r) := by
  have hs : MeasurableSet {p : E × E | p.2 ∈ A ∧ dist p.2 p.1 < r} :=
    (measurable_snd hA).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have := measurable_measure_prodMk_left (ν := (volume : Measure E)) hs
  have heq : (fun x : E ↦ volume (A ∩ ball x r)) =
      fun x ↦ volume (Prod.mk x ⁻¹' {p : E × E | p.2 ∈ A ∧ dist p.2 p.1 < r}) := by
    funext x
    congr 1
  rw [heq]; exact this

theorem measurable_volRatio {A : Set E} (hA : MeasurableSet A) (r : ℝ) :
    Measurable fun x : E ↦ volRatio A x r := by
  have : (fun x : E ↦ volRatio A x r) =
      fun x ↦ (volume (A ∩ ball x r)).toReal / (volume (ball (0 : E) r)).toReal := by
    funext x; simp [volRatio, Measure.addHaar_ball_center]
  rw [this]
  exact (measurable_volume_inter_ball hA r).ennreal_toReal.div_const _

theorem hasDensity_iff_rat [Nontrivial E] {A : Set E} {x : E} {c : ℝ} :
    HasDensity c A x ↔ ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ ∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) < δ →
      |volRatio A x r - c| ≤ ε := by
  constructor
  · intro h ε hε
    have := Metric.tendsto_nhdsWithin_nhds.1 h (ε : ℝ) (by exact_mod_cast hε)
    obtain ⟨δ, hδ, hδ'⟩ := this
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hδ
    refine ⟨q, by exact_mod_cast hq0, fun r hr hrq ↦ ?_⟩
    have := hδ' (x := (r : ℝ)) (by exact hr) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  · intro h
    rw [HasDensity, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨ε', hε'0, hε'⟩ := exists_rat_btwn (half_pos hε)
    obtain ⟨δ, hδ0, hδ⟩ := h ε' (by exact_mod_cast hε'0)
    refine ⟨δ, by exact_mod_cast hδ0, fun r hr hrδ ↦ ?_⟩
    have hr0 : 0 < r := hr
    have hrδ' : r < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hr0] at hrδ
    rw [Real.dist_eq]
    by_contra hcon
    push Not at hcon
    have hcont : ContinuousAt (fun s ↦ |volRatio A x s - c|) r :=
      ((continuousOn_volRatio A x).continuousAt (Ioi_mem_nhds hr0)).sub_const c |>.abs
    have hev : ∀ᶠ s in 𝓝 r, (ε' : ℝ) < |volRatio A x s - c| :=
      hcont.eventually (lt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ s in 𝓝 r, s ∈ Ioo 0 (δ : ℝ) :=
      Ioo_mem_nhds hr0 hrδ'
    obtain ⟨U, hUsub, hUo, hrU⟩ := _root_.mem_nhds_iff.1 (hev.and hev2)
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hUo ⟨r, hrU⟩
    have := hUsub hq
    have h2 := hδ q this.2.1 this.2.2
    linarith [this.1]

theorem measurableSet_hasDensity [Nontrivial E] {A : Set E} (hA : MeasurableSet A) (c : ℝ) :
    MeasurableSet {x | HasDensity c A x} := by
  have : {x | HasDensity c A x} = ⋂ ε : ℚ, ⋂ (_ : 0 < ε), ⋃ δ : ℚ, ⋃ (_ : 0 < δ),
      ⋂ r : ℚ, ⋂ (_ : 0 < (r : ℝ)), ⋂ (_ : (r : ℝ) < δ),
        {x | |volRatio A x r - c| ≤ ε} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, hasDensity_iff_rat]
    constructor
    · intro h ε hε
      obtain ⟨δ, hδ, hδ'⟩ := h ε hε
      exact ⟨δ, hδ, fun r hr hrδ ↦ hδ' r hr hrδ⟩
    · intro h ε hε
      obtain ⟨δ, hδ, hδ'⟩ := h ε hε
      exact ⟨δ, hδ, fun r hr hrδ ↦ hδ' r hr hrδ⟩
  rw [this]
  refine MeasurableSet.iInter fun ε ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun δ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le
    (continuous_abs.measurable.comp ((measurable_volRatio hA r).sub_const c)) measurable_const

section Levels

variable [Nontrivial E] {T : Set ℝ} {f : E → ℝ} {M : ℝ}

theorem volRatio_univ (x : E) {r : ℝ} (hr : 0 < r) : volRatio (univ : Set E) x r = 1 := by
  unfold volRatio
  rw [univ_inter]
  exact div_self (volume_ball_toReal_pos x hr).ne'

theorem volRatio_empty (x : E) (r : ℝ) : volRatio (∅ : Set E) x r = 0 := by
  simp [volRatio]

theorem dm_hasDensity_one_of_lt (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : t < -M) (x : E) :
    HasDensity 1 {y | t < f y} x := by
  have : {y : E | t < f y} = univ := by
    ext y; simp only [mem_ofPred_eq, mem_univ, iff_true]
    have := (abs_le.1 (hM y)).1; linarith
  rw [this, HasDensity]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using (volRatio_univ x hr).symm

theorem dm_hasDensity_zero_of_ge (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : M ≤ t) (x : E) :
    HasDensity 0 {y | t < f y} x := by
  have : {y : E | t < f y} = ∅ := by
    ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    have := (abs_le.1 (hM y)).2; linarith
  rw [this, HasDensity, show volRatio (∅ : Set E) x = fun _ ↦ 0 from funext (volRatio_empty x)]
  exact tendsto_const_nhds

theorem not_hasDensity_one_zero {A : Set E} {x : E} (h1 : HasDensity 1 A x)
    (h0 : HasDensity 0 A x) : False := by
  have := tendsto_nhds_unique h1 h0
  norm_num at this

variable (hTd : Dense T) (hM : ∀ y, |f y| ≤ M)
include hTd hM

theorem levelAlpha_set_nonempty (x : E) :
    {t | t ∈ T ∧ HasDensity 1 {y | t < f y} x}.Nonempty := by
  obtain ⟨t, htT, ht⟩ := hTd.exists_mem_open isOpen_Iio (⟨-M - 1, by simp⟩ : (Iio (-M)).Nonempty)
  exact ⟨t, htT, dm_hasDensity_one_of_lt hM ht x⟩

theorem levelAlpha_set_bddAbove (x : E) :
    BddAbove {t | t ∈ T ∧ HasDensity 1 {y | t < f y} x} := by
  refine ⟨M, fun t ht ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact not_hasDensity_one_zero ht.2 (dm_hasDensity_zero_of_ge hM hlt.le x)

theorem levelBeta_set_nonempty (x : E) :
    {t | t ∈ T ∧ HasDensity 0 {y | t < f y} x}.Nonempty := by
  obtain ⟨t, htT, ht⟩ := hTd.exists_mem_open isOpen_Ioi (⟨M + 1, by simp⟩ : (Ioi M).Nonempty)
  exact ⟨t, htT, dm_hasDensity_zero_of_ge hM (le_of_lt ht) x⟩

theorem levelBeta_set_bddBelow (x : E) :
    BddBelow {t | t ∈ T ∧ HasDensity 0 {y | t < f y} x} := by
  refine ⟨-M, fun t ht ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact not_hasDensity_one_zero (dm_hasDensity_one_of_lt hM hlt x) ht.2

variable (hT : T.Countable) (hf : Measurable f)
include hT hf

theorem measurable_levelAlpha : Measurable (levelAlpha T f) := by
  refine measurable_of_Ioi fun a ↦ ?_
  have : levelAlpha T f ⁻¹' Ioi a =
      ⋃ t ∈ T, ({y | a < t} ∩ {x | HasDensity 1 {y | t < f y} x}) := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
    unfold levelAlpha
    constructor
    · intro h
      obtain ⟨t, ht, hat⟩ := exists_lt_of_lt_csSup (levelAlpha_set_nonempty hTd hM x) h
      exact ⟨t, ht.1, hat, ht.2⟩
    · rintro ⟨t, htT, hat, ht⟩
      exact lt_of_lt_of_le hat (le_csSup (levelAlpha_set_bddAbove hTd hM x) ⟨htT, ht⟩)
  rw [this]
  refine MeasurableSet.biUnion hT fun t _ ↦ ?_
  exact (MeasurableSet.const _).inter
    (measurableSet_hasDensity (measurableSet_lt measurable_const hf) 1)

theorem measurable_levelBeta : Measurable (levelBeta T f) := by
  refine measurable_of_Iio fun a ↦ ?_
  have : levelBeta T f ⁻¹' Iio a = ⋃ t ∈ T, ({y | t < a} ∩ {x | HasDensity 0 {y | t < f y} x}) := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
    unfold levelBeta
    constructor
    · intro h
      obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt (levelBeta_set_nonempty hTd hM x) h
      exact ⟨t, ht.1, hta, ht.2⟩
    · rintro ⟨t, htT, hta, ht⟩
      exact lt_of_le_of_lt (csInf_le (levelBeta_set_bddBelow hTd hM x) ⟨htT, ht⟩) hta
  rw [this]
  refine MeasurableSet.biUnion hT fun t _ ↦ ?_
  exact (MeasurableSet.const _).inter
    (measurableSet_hasDensity (measurableSet_lt measurable_const hf) 0)

theorem measurableSet_lt_levelAlpha_levelBeta :
    MeasurableSet {x | levelAlpha T f x < levelBeta T f x} :=
  measurableSet_lt (measurable_levelAlpha hTd hM hT hf) (measurable_levelBeta hTd hM hT hf)

theorem measurableSet_levelAlpha_lt_lt_levelBeta :
    MeasurableSet {p : E × ℝ | levelAlpha T f p.1 < p.2 ∧ p.2 < levelBeta T f p.1} :=
  (measurableSet_lt ((measurable_levelAlpha hTd hM hT hf).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_levelBeta hTd hM hT hf).comp measurable_fst))

end Levels

end BV
