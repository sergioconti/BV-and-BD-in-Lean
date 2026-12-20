/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Federer
import BV.DeGiorgi.GaussGreen
import BV.Trace.LipschitzDomain

/-!
# The boundary of a Lipschitz domain

## Main declarations

* `isLipschitzDomain_iff`, `isLipschitzDomain_iff_ball`: the usual definitions of Lipschitz domains
  (above a Lipschitz graph near each boundary point).
* `IsLipschitzDomain.exists_balls`: cone condition at boundary points, hence
  `IsLipschitzDomain.not_hasDensity_zero`, `IsLipschitzDomain.not_hasDensity_one`.
* `IsLipschitzDomain.hausdorff_frontier_diff_reducedBoundary`: `μH[n-1](∂Ω ∖ ∂*Ω) = 0`.
* `IsLipschitzDomain.hausdorff_frontier_lt_top`: `μH[n-1](∂Ω) < ∞` for bounded `Ω`.
* `mem_frontier_of_hasDensity_half`, `reducedBoundary_subset_frontier'`: `∂*A ⊆ ∂A` for open `A`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem not_hasDensity_zero_of_balls [Nontrivial E] {A : Set E} {x : E} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ z, ball z (c * r) ⊆ A ∩ ball x r) : ¬ HasDensity 0 A x := by
  intro h0
  have hB : 0 < (volume (ball (0 : E) 1)).toReal := volume_ball_toReal_pos 0 one_pos
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), c ^ Module.finrank ℝ E ≤ volRatio A x r := by
    filter_upwards [h, self_mem_nhdsWithin] with r ⟨z, hz⟩ hr
    have hr0 : 0 < r := hr
    rw [volRatio, le_div_iff₀ (volume_ball_toReal_pos x hr0)]
    have h2 := ENNReal.toReal_mono ((measure_mono inter_subset_right).trans_lt
      (measure_ball_lt_top (μ := volume) (x := x) (r := r))).ne (measure_mono (μ := volume) hz)
    refine le_trans (le_of_eq ?_) h2
    rw [Measure.addHaar_ball_of_pos _ _ hr0, Measure.addHaar_ball_of_pos _ _ (mul_pos hc hr0),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have h2 := ge_of_tendsto h0 h1
  exact absurd h2 (not_le.2 (by positivity))

theorem HasDensity.compl [Nontrivial E] {A : Set E} (hA : MeasurableSet A) {x : E} {t : ℝ}
    (h : HasDensity t A x) : HasDensity (1 - t) Aᶜ x := by
  refine (h.const_sub 1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hV := volume_ball_toReal_pos x hr
  have h1 := measure_inter_add_sdiff (μ := volume) (ball x r) hA
  have h2 : ∀ S : Set E, volume (S ∩ ball x r) ≠ ∞ := fun S ↦
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  rw [inter_comm, Set.sdiff_eq, inter_comm (ball x r)] at h1
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (h2 _) (h2 _)] at h3
  rw [volRatio, volRatio, ← h3, eq_div_iff (by rw [h3]; exact hV.ne'), sub_mul, one_mul,
    div_mul_cancel₀ _ (by rw [h3]; exact hV.ne')]
  ring

open scoped RealInnerProductSpace in
/-- `IsLipschitzDomain` is the usual definition: near each boundary point, `Ω` is the set above the
graph of a Lipschitz function `g` of the variables orthogonal to a unit vector `ν`. -/
theorem isLipschitzDomain_iff : IsLipschitzDomain Ω ↔ ∀ x ∈ frontier (Ω : Set E),
    ∃ (U : Opens E) (ν : E) (g : E → ℝ) (K : ℝ≥0), x ∈ U ∧ ‖ν‖ = 1 ∧ LipschitzWith K g ∧
      (∀ y (t : ℝ), g (y + t • ν) = g y) ∧ ∀ y ∈ U, y ∈ Ω ↔ g y < ⟪y, ν⟫ := by
  refine forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, h, e, K, hxU, hK, hh, hU⟩
    have he : e ≠ 0 := by
      rintro rfl
      have := hh 0 1
      simp at this
    have hn : 0 < ‖e‖ := norm_pos_iff.2 he
    have hi : LipschitzWith 1 fun y ↦ ⟪y, ‖e‖⁻¹ • e⟫ := by
      refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
      rw [Real.dist_eq, ← inner_sub_left, NNReal.coe_one, one_mul, dist_eq_norm]
      refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', mul_one]
    have hh' : LipschitzWith (‖e‖₊ * K) fun y ↦ ‖e‖ * h y := by
      refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_norm, ← Real.dist_eq]
      push_cast
      rw [mul_assoc]
      gcongr
      exact hK.dist_le_mul y z
    refine ⟨U, ‖e‖⁻¹ • e, fun y ↦ ⟪y, ‖e‖⁻¹ • e⟫ - ‖e‖ * h y, _, hxU, ?_, hi.sub hh',
      fun y t ↦ ?_, fun y hy ↦ ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · beta_reduce
      have h1 : ⟪‖e‖⁻¹ • e, ‖e‖⁻¹ • e⟫ = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne',
          one_pow]
      rw [inner_add_left, real_inner_smul_left, h1, smul_smul, hh]
      field_simp
      ring
    · rw [hU y hy, sub_lt_self_iff]
      exact (mul_pos_iff_of_pos_left hn).symm
  · rintro ⟨U, ν, g, K, hxU, hν, hg, hgν, hU⟩
    have hi : LipschitzWith 1 fun y ↦ ⟪y, ν⟫ := by
      refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
      rw [Real.dist_eq, ← inner_sub_left, NNReal.coe_one, one_mul, dist_eq_norm]
      simpa [hν] using abs_real_inner_le_norm (y - z) ν
    refine ⟨U, fun y ↦ ⟪y, ν⟫ - g y, ν, _, hxU, hi.sub hg, fun y t ↦ ?_, fun y hy ↦ ?_⟩
    · beta_reduce
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, hgν]
      ring
    · rw [hU y hy, sub_pos]

/-- For a unit vector `ν`, `y` is the sum of its projection onto `ν^⊥` and `⟪y, ν⟫ ν`. -/
theorem eq_orthogonalProjectionOnto_add {ν : E} (hν : ‖ν‖ = 1) (y : E) :
    y = ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto y : E) + inner ℝ y ν • ν := by
  change y = (ℝ ∙ ν)ᗮ.starProjection y + inner ℝ y ν • ν
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton, hν,
    real_inner_comm]
  simp

/-- The projection onto `ν^⊥` does not see the direction `ν`. -/
theorem orthogonalProjectionOnto_add_smul (ν y : E) (t : ℝ) :
    (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto (y + t • ν) = (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto y := by
  have h : (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto ν = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.2
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self ν))
  rw [map_add, map_smul, h, smul_zero, add_zero]

/-- **Lipschitz domains, textbook form**: near each boundary point `x`, in a ball `B_r(x)`, `Ω` is
the region `{y | g (P y) < ⟪y, ν⟫}` above the graph of a Lipschitz function `g` on the hyperplane
`ν^⊥`, where `ν` is a unit vector and `P` the orthogonal projection onto `ν^⊥`. -/
theorem isLipschitzDomain_iff_ball : IsLipschitzDomain Ω ↔ ∀ x ∈ frontier (Ω : Set E),
    ∃ r > 0, ∃ ν : E, ‖ν‖ = 1 ∧ ∃ (g : (ℝ ∙ ν)ᗮ → ℝ) (K : ℝ≥0), LipschitzWith K g ∧
      ∀ y ∈ ball x r, y ∈ Ω ↔ g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto y) < inner ℝ y ν := by
  rw [isLipschitzDomain_iff]
  refine forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, ν, g, K, hxU, hν, hg, hgν, hU⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 U.isOpen x hxU
    refine ⟨r, hr, ν, hν, fun z ↦ g z, K * 1,
      hg.comp (LipschitzWith.subtype_val _), fun y hy ↦ ?_⟩
    have h1 : g y = g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto y) := by
      conv_lhs => rw [eq_orthogonalProjectionOnto_add hν y]
      exact hgν _ _
    rw [hU y (hrU hy), h1]
  · rintro ⟨r, hr, ν, hν, g, K, hg, hU⟩
    refine ⟨⟨ball x r, isOpen_ball⟩, ν, fun y ↦ g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto y), K * 1,
      mem_ball_self hr, hν, hg.comp (Submodule.lipschitzWith_orthogonalProjectionOnto _),
      fun y t ↦ by simp only [orthogonalProjectionOnto_add_smul], hU⟩

/-- Boundary points lie on the graph. -/
theorem eq_zero_of_mem_frontier {h : E → ℝ} (hc : Continuous h) {U : Opens E}
    (hU : ∀ y ∈ U, y ∈ Ω ↔ 0 < h y) {x : E} (hxU : x ∈ U) (hx : x ∈ frontier (Ω : Set E)) :
    h x = 0 := by
  refine le_antisymm (not_lt.1 fun h' ↦ ?_) ?_
  · rw [Ω.isOpen.frontier_eq] at hx
    exact hx.2 ((hU x hxU).2 h')
  · have hx' := mem_closure_iff_nhdsWithin_neBot.1 hx.1
    refine ge_of_tendsto (hc.continuousAt.mono_left
      (nhdsWithin_le_nhds (s := (Ω : Set E)))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hxU)]
      with y hy hyU using ((hU y hyU).1 hy).le

/-- **Cone condition**: at a boundary point both `Ω` and its complement contain balls of radius
comparable to `r` in `B_r(x)`. -/
theorem IsLipschitzDomain.exists_balls (hΩ : IsLipschitzDomain Ω) {x : E}
    (hx : x ∈ frontier (Ω : Set E)) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∃ z, ball z (c * r) ⊆ (Ω : Set E) ∩ ball x r) ∧
        ∃ z, ball z (c * r) ⊆ (Ω : Set E)ᶜ ∩ ball x r := by
  obtain ⟨U, h, e, K, hxU, hK, hh, hU⟩ := hΩ x hx
  have hh0 : h x = 0 := eq_zero_of_mem_frontier hK.continuous hU hxU hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 U.isOpen x hxU
  set c : ℝ := 1 / ((‖e‖ + 2) * (K + 1)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
  have hr0 : 0 < r := hr
  set s : ℝ := r / (‖e‖ + 2) with hs
  have hs0 : 0 < s := by positivity
  have hcr : c * r = s / (K + 1) := by rw [hc, hs]; field_simp
  have hsr : s * (‖e‖ + 2) = r := by rw [hs]; field_simp
  have hK1 : s / (K + 1) ≤ s := div_le_self hs0.le (by simp)
  have hKs : K * (s / (K + 1)) < s := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have key : ∀ σ : ℝ, |σ| = s → ∀ y ∈ ball (x + σ • e) (c * r), y ∈ ball x r ∧ |h y - σ| < s := by
    intro σ hσ y hy
    rw [hcr, mem_ball] at hy
    refine ⟨?_, ?_⟩
    · rw [mem_ball]
      calc dist y x ≤ dist y (x + σ • e) + dist (x + σ • e) x := dist_triangle _ _ _
        _ < s + s * ‖e‖ := by
            rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, hσ]; linarith
        _ ≤ r := by nlinarith
    · have h1 := hK.dist_le_mul y (x + σ • e)
      rw [hh, hh0, zero_add, Real.dist_eq] at h1
      exact h1.trans_lt ((mul_le_mul_of_nonneg_left hy.le K.coe_nonneg).trans_lt hKs)
  have hsub : ball x r ⊆ (U : Set E) := (ball_subset_ball hrR.le).trans hRU
  refine ⟨⟨x + s • e, fun y hy ↦ ?_⟩, ⟨x + (-s) • e, fun y hy ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := key s (abs_of_pos hs0) y hy
    exact ⟨(hU y (hsub h1)).2 (by linarith [(abs_lt.1 h2).1]), h1⟩
  · obtain ⟨h1, h2⟩ := key (-s) (by rw [abs_neg, abs_of_pos hs0]) y hy
    refine ⟨fun h3 ↦ ?_, h1⟩
    have := (hU y (hsub h1)).1 h3
    linarith [(abs_lt.1 h2).2]

theorem IsLipschitzDomain.not_hasDensity_zero [Nontrivial E] (hΩ : IsLipschitzDomain Ω) {x : E}
    (hx : x ∈ frontier (Ω : Set E)) : ¬ HasDensity 0 (Ω : Set E) x := by
  obtain ⟨c, hc, h⟩ := hΩ.exists_balls hx
  exact not_hasDensity_zero_of_balls hc (h.mono fun _ h ↦ h.1)

theorem IsLipschitzDomain.not_hasDensity_one [Nontrivial E] (hΩ : IsLipschitzDomain Ω) {x : E}
    (hx : x ∈ frontier (Ω : Set E)) : ¬ HasDensity 1 (Ω : Set E) x := by
  obtain ⟨c, hc, h⟩ := hΩ.exists_balls hx
  intro h1
  refine not_hasDensity_zero_of_balls hc (h.mono fun _ h ↦ h.2) ?_
  simpa using h1.compl Ω.isOpen.measurableSet


/-- A point of density `1/2` of an open set lies on its boundary. -/
theorem mem_frontier_of_hasDensity_half [Nontrivial E] {A : Set E} (hA : IsOpen A) {x : E}
    (h : HasDensity (1 / 2) A x) : x ∈ frontier A := by
  rw [hA.frontier_eq]
  refine ⟨by_contra fun hcl ↦ not_hasDensity_zero_of_half h ?_, fun hxA ↦
    not_hasDensity_one_of_half h ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨R, hR, hRs⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hcl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr
    have : A ∩ ball x r = ∅ := eq_empty_iff_forall_notMem.2 fun y hy ↦
      hRs (ball_subset_ball (le_of_lt hr) hy.2) (subset_closure hy.1)
    rw [volRatio, this, measure_empty, ENNReal.toReal_zero, zero_div]
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨R, hR, hRs⟩ := Metric.isOpen_iff.1 hA x hxA
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR), self_mem_nhdsWithin] with r hr h0
    have : A ∩ ball x r = ball x r :=
      inter_eq_right.2 ((ball_subset_ball (le_of_lt hr)).trans hRs)
    rw [volRatio, this, div_self (volume_ball_toReal_pos x h0).ne']

/-- The reduced boundary of an open set is contained in the topological boundary. -/
theorem reducedBoundary_subset_frontier' {Ω' : Opens E} {A : Set E} (hA : IsOpen A) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    (hf : MemBV Ω' (A.indicator fun _ ↦ (1 : ℝ))) :
    reducedBoundary Ω' (A.indicator fun _ ↦ (1 : ℝ)) ⊆ frontier A := fun _ hx ↦ by
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  exact mem_frontier_of_hasDensity_half hA
    (hasDensity_half_of_mem_reducedBoundary hA.measurableSet hf hx hp)

/-- The reduced boundary of an open set is contained in the topological boundary. -/
theorem reducedBoundary_subset_frontier {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    (hf : MemBV (⊤ : Opens E) ((Ω : Set E).indicator fun _ ↦ (1 : ℝ))) :
    reducedBoundary (⊤ : Opens E) ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) ⊆
      frontier (Ω : Set E) :=
  reducedBoundary_subset_frontier' Ω.isOpen hp hf

variable (hΩ : IsLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)

include hΩ hb hp

/-- **The boundary of a bounded Lipschitz domain is the reduced boundary, up to a null set.** -/
theorem IsLipschitzDomain.hausdorff_frontier_diff_reducedBoundary :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (frontier (Ω : Set E) \
      reducedBoundary (⊤ : Opens E) ((Ω : Set E).indicator fun _ ↦ (1 : ℝ))) = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  refine measure_mono_null (fun x hx ↦ ?_) (hausdorff_null_essentialBoundary_sdiff
    Ω.isOpen.measurableSet (hΩ.memBV_indicator_one hb) hp)
  exact ⟨⟨trivial, hΩ.not_hasDensity_zero hx.1, hΩ.not_hasDensity_one hx.1⟩, hx.2⟩

/-- **The boundary of a bounded Lipschitz domain has finite `(n-1)`-dimensional measure.** -/
theorem IsLipschitzDomain.hausdorff_frontier_lt_top :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (frontier (Ω : Set E)) < ∞ := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set R := reducedBoundary (⊤ : Opens E) ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) with hR
  have h1 := varPush_eq_smul_restrict Ω.isOpen.measurableSet (hΩ.memBV_indicator_one hb) hp
  have h2 : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] R < ∞ := by
    have h3 := congrArg (fun m : Measure E ↦ m univ) h1
    simp only [smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h3
    by_contra hcon
    rw [← hR, not_lt_top_iff.1 hcon, ENNReal.mul_top (ENNReal.ofReal_pos.2 gaussGreenConst_pos).ne']
      at h3
    exact measure_ne_top _ _ h3
  calc _ ≤ μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (R ∪ (frontier (Ω : Set E) \ R)) :=
        measure_mono fun x hx ↦ by by_cases h : x ∈ R <;> simp [h, hx]
    _ ≤ _ := measure_union_le _ _
    _ < ∞ := by rw [hΩ.hausdorff_frontier_diff_reducedBoundary hb hp, add_zero]; exact h2

end BV
