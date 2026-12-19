/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain

/-!
# Normals at jump points of bounded `BV` functions

Let `Ω` and `f ∈ BV(Ω)` be bounded.

## Main declarations

* At `μH[n-1]`-a.e. `x ∈ S_f` the polar density `ν_f(x)` of `Df` is the normal of all the sets
  `{f > τ}`, `f⁻(x) < τ < f⁺(x)`, and `f` has the limits `f⁺(x)` and `f⁻(x)` on the half balls
  `{± ν_f(x)(y - x) > 0}` (`MemBV.ae_halfLimits_of_bounded`).
* Two sets of finite perimeter have normals `ν_A = ± ν_B` at `μH[n-1]`-a.e. common boundary point
  (`ae_reducedNormal_eq_or_eq_neg`); hence `ν_f = ± ν_g` at `μH[n-1]`-a.e. `x ∈ S_f ∩ S_g`
  (`MemBV.ae_polarExt_eq_or_eq_neg_of_bounded`).
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-! ### Two sets of finite perimeter -/

theorem memBV_posPart_comp {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f) {c : ℝ}
    (hc : 0 ≤ c) : MemBV Ω fun x ↦ max (f x - c) 0 := by
  refine MemBV.comp_lipschitz (φ := fun t ↦ max (t - c) 0) (K := 1) ?_ (by simp [hc]) hf hfBV
  have h : LipschitzWith 1 fun t : ℝ ↦ t - c := by
    simpa using LipschitzWith.id.sub (LipschitzWith.const c)
  exact h.max_const 0

theorem memBV_indicator_inter {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfA : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) (hfB : MemBV Ω (B.indicator fun _ ↦ (1 : ℝ))) :
    MemBV Ω ((A ∩ B).indicator fun _ ↦ (1 : ℝ)) := by
  have h := memBV_posPart_comp ((measurable_const.indicator hA).add (measurable_const.indicator hB))
    (hfA.add hfB) zero_le_one
  convert h using 1
  funext x
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

theorem memBV_indicator_sdiff {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfA : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) (hfB : MemBV Ω (B.indicator fun _ ↦ (1 : ℝ))) :
    MemBV Ω ((A \ B).indicator fun _ ↦ (1 : ℝ)) := by
  have h := memBV_posPart_comp ((measurable_const.indicator hA).sub (measurable_const.indicator hB))
    (hfA.sub hfB) le_rfl
  convert h using 1
  funext x
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

/-- **The normals of two sets of finite perimeter agree up to the sign** `μH[n-1]`-a.e. on the
intersection of the reduced boundaries: otherwise, the density of `A ∩ B` or of `A ∖ B` would not be
in `{0, 1/2, 1}`. -/
theorem ae_reducedNormal_eq_or_eq_neg {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfA : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) (hfB : MemBV Ω (B.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)],
      x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) →
      x ∈ reducedBoundary Ω (B.indicator fun _ ↦ (1 : ℝ)) →
      reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x =
          reducedNormal Ω (B.indicator fun _ ↦ (1 : ℝ)) x ∨
        reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x =
          -reducedNormal Ω (B.indicator fun _ ↦ (1 : ℝ)) x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hC := memBV_indicator_inter hA hB hfA hfB
  have hD := memBV_indicator_sdiff hA hB hfA hfB
  have hCn := hausdorff_null_essentialBoundary_sdiff (hA.inter hB) hC hp
  have hDn := hausdorff_null_essentialBoundary_sdiff (hA.diff hB) hD hp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hCn, measure_eq_zero_iff_ae_notMem.1 hDn] with
    x h1 h2 hxA hxB
  have hG := goodFam_closedBall (E := E) x
  have hAh := hasDensity_half_of_mem_reducedBoundary hA hfA hxA hp
  have hno1 : ∀ S ⊆ A, ¬ HasDensity 1 S x := fun S hS h ↦
    hd_not_one_half (hasDensity_iff_ratioD.2
      (tendsto_ratioD_mono_one hG hS (hasDensity_iff_ratioD.1 h))) hAh
  by_cases hxC : x ∈ reducedBoundary Ω ((A ∩ B).indicator fun _ ↦ (1 : ℝ))
  · left
    rw [← reducedNormal_eq_of_subset (hA.inter hB) hA hC hfA inter_subset_left hxC hxA hp,
      reducedNormal_eq_of_subset (hA.inter hB) hB hC hfB inter_subset_right hxC hxB hp]
  by_cases hxD : x ∈ reducedBoundary Ω ((A \ B).indicator fun _ ↦ (1 : ℝ))
  · right
    rw [← reducedNormal_eq_of_subset (hA.diff hB) hA hD hfA sdiff_subset hxD hxA hp,
      reducedNormal_eq_neg_of_disjoint (hA.diff hB) hB hD hfB disjoint_sdiff_left hxD hxB hp]
  exfalso
  have hC0 : HasDensity 0 (A ∩ B) x := by
    by_contra h
    exact h1 ⟨⟨hxA.1, h, hno1 _ inter_subset_left⟩, hxC⟩
  have hD0 : HasDensity 0 (A \ B) x := by
    by_contra h
    exact h2 ⟨⟨hxA.1, h, hno1 _ sdiff_subset⟩, hxD⟩
  refine not_hasDensity_zero_of_half hAh (hasDensity_iff_ratioD.2 ?_)
  have hsum := (hasDensity_iff_ratioD.1 hC0).add (hasDensity_iff_ratioD.1 hD0)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun r ↦ ratioD_nonneg _ r) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h := ratioD_union_le hG (A ∩ B) (A \ B) hr
  rwa [inter_union_sdiff] at h

/-! ### Limits on half balls -/

/-- If, for `f⁻ < t < f⁺`, the level sets `{f > t}` have density `1` in `{ν > 0}` and `0` in
`{ν < 0}`, then `f⁺` and `f⁻` are the limits of `f` on the two half balls. -/
theorem hasApproxLimitHalf_of_levels [Nontrivial E] {f : E → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {T : Set ℝ} (hT : Dense T) {x : E}
    (hlt : levelAlpha T f x < levelBeta T f x) {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0)
    (h1 : ∀ t ∈ T, levelAlpha T f x < t → t < levelBeta T f x →
      Tendsto (ratioD (fun r ↦ halfBall x ν r) {y | t < f y}) (𝓝[>] 0) (𝓝 1))
    (h0 : ∀ t ∈ T, levelAlpha T f x < t → t < levelBeta T f x →
      Tendsto (ratioD (fun r ↦ halfBall x (-ν) r) {y | t < f y}) (𝓝[>] 0) (𝓝 0)) :
    HasApproxLimitHalf f x ν (levelBeta T f x) ∧
      HasApproxLimitHalf f x (-ν) (levelAlpha T f x) := by
  have hν' : -ν ≠ 0 := neg_ne_zero.2 hν
  have hG := goodFam_halfBall hν x
  have hG' := goodFam_halfBall hν' x
  obtain ⟨hne1, -⟩ := levelAlpha_bounds (x := x) hM hT
  obtain ⟨hne0, -⟩ := levelBeta_bounds (x := x) hM hT
  have mono : ∀ {s t : ℝ}, s < t → {y : E | t < f y} ⊆ {y | s < f y} := fun h y hy ↦ lt_trans h hy
  refine ⟨hasApproxLimitHalf_of_levelDensity hf hM hT x hν _ (fun t _ ht ↦ ?_) fun t _ ht ↦ ?_,
    hasApproxLimitHalf_of_levelDensity hf hM hT x hν' _ (fun t _ ht ↦ ?_) fun t _ ht ↦ ?_⟩
  · obtain ⟨s, hsT, hs1, hs2⟩ := hT.exists_between (max_lt ht hlt)
    exact tendsto_ratioD_mono_one hG (mono ((le_max_left _ _).trans_lt hs1))
      (h1 s hsT ((le_max_right _ _).trans_lt hs1) hs2)
  · obtain ⟨s, ⟨-, hs⟩, hst⟩ := exists_lt_of_csInf_lt hne0 ht
    exact tendsto_ratioD_mono_zero hG (mono hst)
      (tendsto_halfBall_zero_of_ball hν (hasDensity_iff_ratioD.1 hs))
  · obtain ⟨s, ⟨-, hs⟩, hst⟩ := exists_lt_of_lt_csSup hne1 ht
    exact tendsto_ratioD_mono_one hG' (mono hst) (tendsto_halfBall_one_of_ball hν'
      (measurableSet_lt measurable_const hf) (hasDensity_iff_ratioD.1 hs))
  · obtain ⟨s, hsT, hs1, hs2⟩ := hT.exists_between (lt_min ht hlt)
    exact tendsto_ratioD_mono_zero hG' (mono (hs2.trans_le (min_le_left _ _)))
      (h0 s hsT hs1 (hs2.trans_le (min_le_right _ _)))

section Bounded

variable (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Measurable f) {M : ℝ}
  (hM : ∀ y, |f y| ≤ M) (hfBV : MemBV Ω f) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
include hΩ hf hM hfBV hp

/-- At a.e. jump point, `ν_f` is the normal of all the level sets between `f⁻` and `f⁺`. -/
theorem MemBV.ae_reducedNormal_eq_polarExt {T : Set ℝ} (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → ∀ τ ∈ T,
      levelAlpha T f x < τ → τ < levelBeta T f x →
      x ∈ reducedBoundary Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) ∧
        reducedNormal Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x = polarExt Ω f x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hmeas : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  have hN := hausdorff_levelNull hf hTc hTBV hp
  set b := Module.finBasis ℝ E
  have hdir : ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], ∀ τ ∈ T, ∀ i,
      x ∈ {x | x ∈ (Ω : Set E) ∧ levelAlpha T f x < τ ∧ τ < levelBeta T f x} →
      polarExt Ω f x (b i) =
        polarExt Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x (b i) := by
    refine (ae_ball_iff hTc).2 fun τ hτ ↦ ae_all_iff.2 fun i ↦ ?_
    have hP : MeasurableSet
        {x | x ∈ (Ω : Set E) ∧ levelAlpha T f x < τ ∧ τ < levelBeta T f x} :=
      Ω.isOpen.measurableSet.inter
        ((measurableSet_lt (measurable_levelAlpha hTd hM hTc hf) measurable_const).inter
          (measurableSet_lt measurable_const (measurable_levelBeta hTd hM hTc hf)))
    exact (ae_restrict_iff' hP).1
      (jumpDirection hΩ hf hM hfBV.1 hfBV.2.ne hp hTc hTd hTBV hτ (b i))
  have hhalf : ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], ∀ τ ∈ T,
      x ∈ halfSet Ω {y : E | τ < f y} →
      x ∈ reducedBoundary Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) ∧
        reducedNormal Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x =
          polarExt Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x :=
    (ae_ball_iff hTc).2 fun τ hτ ↦ (ae_restrict_iff' (measurableSet_halfSet (hmeas τ))).1
      (ae_restrict_halfSet (hmeas τ) (hTBV τ hτ) hp)
  filter_upwards [hdir, hhalf, measure_eq_zero_iff_ae_notMem.1 hN] with x h1 h2 h3 hxΩ τ hτ ha hb
  have tri := tri_of_not_mem_levelNull hxΩ h3
  have hxR : x ∈ reducedBoundary Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) :=
    mem_RB_of_levels (RB := fun s ↦ reducedBoundary Ω ({y | s < f y}.indicator fun _ ↦ (1 : ℝ)))
      hM hTd (fun s hs ↦ tri s hs) hτ ha hb
  obtain ⟨-, h4⟩ := h2 τ hτ
    ⟨hxΩ, hasDensity_half_of_mem_reducedBoundary (hmeas τ) (hTBV τ hτ) hxR hp⟩
  refine ⟨hxR, h4.trans (ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_))⟩
  exact (h1 τ hτ i ⟨hxΩ, ha, hb⟩).symm

/-- **At a.e. jump point, `f⁺` and `f⁻` are the limits of `f` on the half balls determined by the
polar density `ν_f` of `Df`.** -/
theorem MemBV.ae_halfLimits_of_bounded :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → x ∈ approxDiscSet f →
      ‖polarExt Ω f x‖ = 1 ∧ HasApproxLimitHalf f x (polarExt Ω f x) (apLimsup f x) ∧
        HasApproxLimitHalf f x (-polarExt Ω f x) (apLiminf f x) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hmeas : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  obtain ⟨T, hTc, hTd, hTBV⟩ := exists_countable_dense_good_levels hΩ hf hfBV.1 hfBV.2.ne
  filter_upwards [hfBV.ae_reducedNormal_eq_polarExt hΩ hf hM hp hTc hTd hTBV] with x h hxΩ hxS
  have hlt := (mem_approxDiscSet_iff hM hTd hf).1 hxS
  have h' := h hxΩ
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := hTd.exists_between hlt
  have hn : ‖polarExt Ω f x‖ = 1 := by
    obtain ⟨h1, h2⟩ := h' τ hτ hτ1 hτ2
    rw [← h2, norm_reducedNormal h1]
  rw [← levelAlpha_eq_apLiminf hM hTd x, ← levelBeta_eq_apLimsup hM hTd x]
  refine ⟨hn, hasApproxLimitHalf_of_levels hf hM hTd hlt (norm_ne_zero_iff.1 (by simp [hn]))
    (fun t ht h1 h2 ↦ ?_) fun t ht h1 h2 ↦ ?_⟩
  · obtain ⟨h3, h4⟩ := h' t ht h1 h2
    rw [← h4]
    exact tendsto_halfBall_density_one (hmeas t) (hTBV t ht) h3 hp
  · obtain ⟨h3, h4⟩ := h' t ht h1 h2
    rw [← h4]
    exact tendsto_halfBall_density_zero (hmeas t) (hTBV t ht) h3 hp

/-- **At a.e. common jump point the polar densities of `Df` and `Dg` agree up to the sign.** -/
theorem MemBV.ae_polarExt_eq_or_eq_neg_of_bounded {g : E → ℝ} (hg : Measurable g) {M' : ℝ}
    (hM' : ∀ y, |g y| ≤ M') (hgBV : MemBV Ω g) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → x ∈ approxDiscSet f →
      x ∈ approxDiscSet g →
      polarExt Ω f x = polarExt Ω g x ∨ polarExt Ω f x = -polarExt Ω g x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨T, hTc, hTd, hTBV⟩ := exists_countable_dense_good_levels hΩ hf hfBV.1 hfBV.2.ne
  obtain ⟨T', hTc', hTd', hTBV'⟩ := exists_countable_dense_good_levels hΩ hg hgBV.1 hgBV.2.ne
  have hpar := (ae_ball_iff hTc).2 fun s hs ↦ (ae_ball_iff hTc').2 fun t ht ↦
    ae_reducedNormal_eq_or_eq_neg (measurableSet_lt measurable_const hf)
      (measurableSet_lt measurable_const hg) (hTBV s hs) (hTBV' t ht) hp
  filter_upwards [hpar, hfBV.ae_reducedNormal_eq_polarExt hΩ hf hM hp hTc hTd hTBV,
    hgBV.ae_reducedNormal_eq_polarExt hΩ hg hM' hp hTc' hTd' hTBV'] with x h1 h2 h3 hxΩ hxf hxg
  obtain ⟨s, hs, hs1, hs2⟩ := hTd.exists_between ((mem_approxDiscSet_iff hM hTd hf).1 hxf)
  obtain ⟨t, ht, ht1, ht2⟩ := hTd'.exists_between ((mem_approxDiscSet_iff hM' hTd' hg).1 hxg)
  obtain ⟨h4, h5⟩ := h2 hxΩ s hs hs1 hs2
  obtain ⟨h6, h7⟩ := h3 hxΩ t ht ht1 ht2
  rw [← h5, ← h7]
  exact h1 s hs t ht h4 h6

end Bounded

end BV
