/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Federer
import BV.GMT.ApproxJump

/-!
# Normals of nested sets and half-ball densities on the reduced boundary

## Main declarations

* `reducedNormal_eq_of_subset`: if `A ⊆ B` and `x ∈ ∂*A ∩ ∂*B`, the two normals agree.
* `reducedNormal_eq_neg_of_disjoint`: if `A ∩ B = ∅` and `x ∈ ∂*A ∩ ∂*B`, the normals are opposite.
* `tendsto_halfBall_density_one`, `tendsto_halfBall_density_zero`: at `x ∈ ∂*A` with normal `ν`,
  the density of `A` in the half balls `{ν(y-x) > 0}` is `1` and in `{-ν(y-x) > 0}` it is `0`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem volume_diff_halfSpace_eq_zero {νA νB : E →L[ℝ] ℝ}
    (h : ∀ R : ℝ, volume ({y : E | 0 < νA y} \ {y : E | 0 < νB y} ∩ ball (0 : E) R) = 0) :
    ∀ y, 0 < νA y → 0 ≤ νB y := by
  intro y hy
  by_contra hcon
  push Not at hcon
  have hopen : IsOpen ({y : E | 0 < νA y} ∩ {y : E | νB y < 0} ∩ ball (0 : E) (‖y‖ + 1)) :=
    ((isOpen_lt continuous_const νA.continuous).inter
      (isOpen_lt νB.continuous continuous_const)).inter isOpen_ball
  have hne : ({y : E | 0 < νA y} ∩ {y : E | νB y < 0} ∩ ball (0 : E) (‖y‖ + 1)).Nonempty :=
    ⟨y, ⟨hy, hcon⟩, by simp⟩
  have hpos := hopen.measure_pos volume hne
  refine hpos.ne' (measure_mono_null ?_ (h (‖y‖ + 1)))
  rintro z ⟨⟨hz1, hz2⟩, hz3⟩
  exact ⟨⟨hz1, fun h' ↦ by simp only [mem_ofPred_eq] at hz2 h'; linarith⟩, hz3⟩

theorem eq_of_forall_pos_nonneg {νA νB : E →L[ℝ] ℝ} (hA : ‖νA‖ = 1) (hB : ‖νB‖ = 1)
    (h : ∀ y, 0 < νA y → 0 ≤ νB y) : νA = νB := by
  obtain ⟨y', hy'⟩ := exists_apply_eq_one_of_ne_zero νA (by
    intro h0; rw [h0, norm_zero] at hA; exact zero_ne_one hA)
  have hker : ∀ y, νA y = 0 → νB y = 0 := by
    intro y hy
    by_contra hne
    have := h (y' + (-(νB y' + 1) / νB y) • y) (by simp [hy, hy'])
    simp only [map_add, map_smul, smul_eq_mul] at this
    field_simp at this
    linarith
  have hc : νB = (νB y') • νA := by
    ext z
    have := hker (z - νA z • y') (by simp [hy'])
    simp only [map_sub, map_smul, smul_eq_mul] at this
    simp only [smul_apply, smul_eq_mul]
    linarith
  have hc0 : 0 ≤ νB y' := h y' (by rw [hy']; norm_num)
  have hn : ‖νB y'‖ = 1 := by
    have := congrArg norm hc
    rw [norm_smul, hA, mul_one, hB] at this
    exact this.symm
  have : νB y' = 1 := by rwa [Real.norm_of_nonneg hc0] at hn
  rw [hc, this, one_smul]

/-- Nested sets of finite perimeter have the same normal at common reduced boundary points. -/
theorem reducedNormal_eq_of_subset {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfA : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) (hfB : MemBV Ω (B.indicator fun _ ↦ (1 : ℝ)))
    (hAB : A ⊆ B) {x : E} (hxA : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hxB : x ∈ reducedBoundary Ω (B.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x =
      reducedNormal Ω (B.indicator fun _ ↦ (1 : ℝ)) x := by
  set νA := reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x with hνA
  set νB := reducedNormal Ω (B.indicator fun _ ↦ (1 : ℝ)) x with hνB
  refine eq_of_forall_pos_nonneg (norm_reducedNormal hxA) (norm_reducedNormal hxB) ?_
  refine volume_diff_halfSpace_eq_zero fun R ↦ ?_
  have hsum := (blowup_tendsto_halfSpace hA hfA hxA hp R).add
    (blowup_tendsto_halfSpace hB hfB hxB hp R)
  rw [add_zero] at hsum
  refine le_antisymm (ge_of_tendsto hsum ?_) bot_le
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro y ⟨⟨hy1, hy2⟩, hy3⟩
  by_cases hyA : y ∈ blowupSet A x r
  · right
    exact ⟨Or.inl ⟨hAB hyA, hy2⟩, hy3⟩
  · left
    exact ⟨Or.inr ⟨hy1, hyA⟩, hy3⟩

/-- Disjoint sets of finite perimeter have opposite normals at common reduced boundary points. -/
theorem reducedNormal_eq_neg_of_disjoint {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hfA : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hfB : MemBV Ω (B.indicator fun _ ↦ (1 : ℝ))) (hAB : Disjoint A B) {x : E}
    (hxA : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hxB : x ∈ reducedBoundary Ω (B.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x =
      -reducedNormal Ω (B.indicator fun _ ↦ (1 : ℝ)) x := by
  set νA := reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x with hνA
  set νB := reducedNormal Ω (B.indicator fun _ ↦ (1 : ℝ)) x with hνB
  refine eq_of_forall_pos_nonneg (norm_reducedNormal hxA)
    ((norm_neg _).trans (norm_reducedNormal hxB)) fun y hy ↦ ?_
  by_contra hcon
  have hcon' : 0 < νB y := by simpa using hcon
  set W : Set E := {z | 0 < νA z} ∩ {z | 0 < νB z} ∩ ball (0 : E) (‖y‖ + 1) with hW
  have hopen : IsOpen W := ((isOpen_lt continuous_const νA.continuous).inter
    (isOpen_lt continuous_const νB.continuous)).inter isOpen_ball
  refine (hopen.measure_pos volume ⟨y, ⟨hy, hcon'⟩, by simp⟩).ne' ?_
  have hsum := (blowup_tendsto_halfSpace hA hfA hxA hp (‖y‖ + 1)).add
    (blowup_tendsto_halfSpace hB hfB hxB hp (‖y‖ + 1))
  rw [add_zero] at hsum
  refine le_antisymm (ge_of_tendsto hsum (Eventually.of_forall fun r ↦ ?_)) bot_le
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro z ⟨⟨hz1, hz2⟩, hz3⟩
  by_cases hzA : z ∈ blowupSet A x r
  · exact Or.inr ⟨Or.inr ⟨hz2, fun hzB ↦ disjoint_left.1 hAB hzA hzB⟩, hz3⟩
  · exact Or.inl ⟨Or.inr ⟨hz1, hzA⟩, hz3⟩

theorem toReal_volume_halfBall_ratio {ν : E →L[ℝ] ℝ} (A : Set E) (x : E) {r : ℝ} (hr : 0 < r) :
    (volume (A ∩ halfBall x ν r)).toReal / (volume (halfBall x ν r)).toReal =
      (volume (blowupSet A x r ∩ halfBall 0 ν 1)).toReal / (volume (halfBall 0 ν 1)).toReal := by
  have hpre : ∀ S : Set E, volume {y : E | x + r • y ∈ S} =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) * volume S := fun S ↦
    volume_preimage_dilate x hr S
  have hset : ∀ S : Set E, {y : E | x + r • y ∈ S ∩ halfBall x ν r} =
      {y : E | x + r • y ∈ S} ∩ halfBall 0 ν 1 := by
    intro S; ext y
    simp only [halfBall, mem_ofPred_eq, mem_inter_iff, mem_closedBall, dist_eq_norm,
      add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hr.le, sub_zero, map_smul, smul_eq_mul]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (mul_le_iff_le_one_right hr).1 h2, (mul_pos_iff_of_pos_left hr).1 h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (mul_le_iff_le_one_right hr).2 h2, mul_pos hr h3⟩
  have h1 := hpre (A ∩ halfBall x ν r)
  have h2 := hpre (univ ∩ halfBall x ν r)
  rw [hset] at h1 h2
  have hu : {y : E | x + r • y ∈ (univ : Set E)} = univ := by ext; simp
  rw [hu] at h2
  simp only [univ_inter] at h2
  have hbs : blowupSet A x r = {y : E | x + r • y ∈ A} := rfl
  rw [hbs]
  have hpos : (0 : ℝ) < r ^ Module.finrank ℝ E := by positivity
  have e1 := congrArg ENNReal.toReal h1
  have e2 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at e1 e2
  rw [e1, e2] at *
  field_simp

theorem volume_halfBall_zero_one_toReal_pos [Nontrivial E] {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) :
    0 < (volume (halfBall 0 ν 1)).toReal := by
  have h := two_mul_volume_halfBall hν (0 : E) 1
  have hlt : volume (halfBall 0 ν 1) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne
  refine ENNReal.toReal_pos ?_ hlt
  intro h0
  rw [h0, mul_zero] at h
  exact (measure_closedBall_pos volume (0 : E) one_pos).ne' h.symm

theorem volume_halfBall_ne_top (ν : E →L[ℝ] ℝ) (x : E) (r : ℝ) : volume (halfBall x ν r) ≠ ∞ :=
  ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne

/-- At a point of the reduced boundary, the density of `A` in the half ball on the side of the
normal is `1`. -/
theorem tendsto_halfBall_density_one {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    Tendsto (fun r : ℝ ↦
        (volume (A ∩ halfBall x (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) r)).toReal /
      (volume (halfBall x (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) r)).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set ν := reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x with hν
  have hν0 : ν ≠ 0 := by
    intro h; have := norm_reducedNormal hx; rw [← hν, h, norm_zero] at this; exact zero_ne_one this
  have hV := volume_halfBall_zero_one_toReal_pos hν0
  set V := (volume (halfBall 0 ν 1)).toReal with hVdef
  have hs := blowup_tendsto_halfSpace hA hf hx hp 2
  have hd := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
  rw [ENNReal.toReal_zero] at hd
  have hlim : Tendsto (fun r : ℝ ↦ 1 - (ENNReal.toReal ∘ fun r : ℝ ↦
      volume (symmDiff (blowupSet A x r) {y | 0 < ν y} ∩ ball 0 2)) r / V) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hd.div_const V)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [toReal_volume_halfBall_ratio A x hr, ← hVdef]
    simp only [Function.comp_apply]
    rw [le_div_iff₀ hV, sub_mul, div_mul_cancel₀ _ hV.ne']
    have hsub : halfBall 0 ν 1 ⊆ (blowupSet A x r ∩ halfBall 0 ν 1) ∪
        (symmDiff (blowupSet A x r) {y | 0 < ν y} ∩ ball 0 2) := by
      intro y hy
      by_cases hyb : y ∈ blowupSet A x r
      · exact Or.inl ⟨hyb, hy⟩
      · right
        refine ⟨Or.inr ⟨?_, hyb⟩, ?_⟩
        · simpa using hy.2
        · exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy.1).trans_lt one_lt_two)
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨((measure_mono inter_subset_right).trans_lt (volume_halfBall_ne_top ν 0 1).lt_top).ne,
        ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
    rw [ENNReal.toReal_add (((measure_mono inter_subset_right).trans_lt
      (volume_halfBall_ne_top ν 0 1).lt_top).ne) (((measure_mono inter_subset_right).trans_lt
      measure_ball_lt_top).ne)] at h1
    linarith
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [toReal_volume_halfBall_ratio A x hr, ← hVdef, div_le_one hV]
    exact ENNReal.toReal_mono (volume_halfBall_ne_top ν 0 1) (measure_mono inter_subset_right)

/-- On the opposite side the density of `A` is `0`. -/
theorem tendsto_halfBall_density_zero {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    Tendsto (fun r : ℝ ↦
        (volume (A ∩ halfBall x (-reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) r)).toReal /
      (volume (halfBall x (-reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) r)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set ν := reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x with hν
  have hν0 : -ν ≠ 0 := by
    intro h; have := norm_reducedNormal hx; rw [← hν, neg_eq_zero.1 h, norm_zero] at this
    exact zero_ne_one this
  have hV := volume_halfBall_zero_one_toReal_pos hν0
  set V := (volume (halfBall 0 (-ν) 1)).toReal with hVdef
  have hs := blowup_tendsto_halfSpace hA hf hx hp 2
  have hd := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
  rw [ENNReal.toReal_zero] at hd
  have hlim : Tendsto (fun r : ℝ ↦ (ENNReal.toReal ∘ fun r : ℝ ↦ volume (symmDiff (blowupSet A x r)
      {y | 0 < ν y} ∩ ball 0 2)) r / V) (𝓝[>] 0) (𝓝 0) := by
    simpa using hd.div_const V
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [toReal_volume_halfBall_ratio A x hr]
    exact div_nonneg ENNReal.toReal_nonneg hV.le
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [toReal_volume_halfBall_ratio A x hr, ← hVdef]
    simp only [Function.comp_apply]
    refine div_le_div_of_nonneg_right ?_ hV.le
    refine ENNReal.toReal_mono ((measure_mono inter_subset_right).trans_lt
      measure_ball_lt_top).ne (measure_mono ?_)
    rintro y ⟨hy1, hy2, hy3⟩
    refine ⟨Or.inl ⟨hy1, ?_⟩, ?_⟩
    · intro h
      have : 0 < ν y := h
      have hy3' : 0 < (-ν) (y - 0) := hy3
      simp only [neg_apply, sub_zero] at hy3'
      linarith
    · exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy2).trans_lt one_lt_two)

end BV
