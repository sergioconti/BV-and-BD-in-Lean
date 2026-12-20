/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Trace.Boundary
import BV.Trace.OneSided
import BV.GMT.GraphChart
import BV.GMT.GraphMeasure

/-!
# Gauss–Green for the region above a Lipschitz graph

Let `Γ = lipGraph e g` with `‖e‖ = 1` and `g` Lipschitz, `h = graphHeight e g`, and
`U = {h > 0}` the region above `Γ` (`epigraph`). Then `1_U` has locally finite perimeter, its
reduced boundary in a bounded open set `Ω'` is `Γ ∩ Ω'` up to an `ℋ^{n-1}`-null set, the reduced
normal is the normal `ν_Γ = ∇h / |∇h|` of the graph (`graphNormal`), and

  `∫_U ∂_v ψ = - c ∫_Γ ψ ⟨ν_Γ, v⟩ dℋ^{n-1}`,   `c = gaussGreenConst E`,

for smooth `ψ` with compact support: `D 1_U = c ν_Γ ℋ^{n-1} ⌞ Γ`. Here `ℋ^{n-1}` is Mathlib's
unnormalized Hausdorff measure, so `c ℋ^{n-1}` is the normalized one on `ℝⁿ`.

## Proof

`U` is a Lipschitz domain (`IsLipschitzDomain`), so every point of `Γ = ∂U` has neither density `0`
nor density `1`, and Federer's theorem gives `ℋ^{n-1}(Γ ∩ Ω' ∖ ∂*U) = 0`; points of `∂*U` have
density `1/2`, so they lie on `Γ`. At a point of `∂*U` where `h` is differentiable, `Γ` is flat
with normal `ν_Γ` (`flat_graphNormal`), so `1_U` has an approximate jump with normal `ν_Γ`; the
jump triple is unique (`IsApproxJump.unique`), so the reduced normal is `ν_Γ`. Then De Giorgi's
Gauss–Green formula applies. Finite perimeter in `Ω'`: `ψ 1_U ∈ BV(E)` for a bump `ψ = 1` on `Ω'`
(`exists_variation_indicator_epigraph_le`).

## Main declarations

* `lipschitzWith_graphHeight`, `isGraphFun_graphHeight`, `isLipschitzDomain_epigraph`,
  `frontier_epigraph_graphHeight`.
* `memBV_indicator_epigraph`: `1_U ∈ BV(Ω')` for bounded open `Ω'`.
* `reducedBoundary_epigraph_subset`, `hausdorffMeasure_lipGraph_diff_reducedBoundary`.
* `isApproxJump_indicator_of_flat`, `reducedNormal_epigraph`: the reduced normal is `ν_Γ`.
* `gaussGreen_epigraph`: the Gauss–Green formula in `Ω'`; `gaussGreen_subgraph`: for smooth `ψ`
  with compact support.
* `integral_graphChart`, `map_graphChart`: the **area formula in a chart** `Ψ` adapted to the graph
  in a transversal direction `ξ` (`exists_graphChart`):
  `(y ↦ Ψ(y, 0))_* dy = c ⟨ν_Γ, ξ⟩ ℋ^{n-1} ⌞ Γ`.

## The area formula

Computing `∫_U ∂_ξ φ` a second time in the chart, by Fubini and the fundamental theorem of calculus
on the half lines `t ↦ Ψ(y, t)`, `t > 0`, gives `-∫_W φ(Ψ(y, 0)) dy`; comparing with Gauss–Green
identifies the two measures on smooth test functions (`Measure.ext_of_integral_contDiff_eq`).
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology Module
open scoped Distributions ENNReal NNReal RealInnerProductSpace Pointwise ContDiff

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BV

section Haar

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-! ### Approximate jump from flatness -/

/-- The average of an indicator is a volume ratio. -/
theorem setAverage_indicator_one {S B : Set E} (hB : MeasurableSet B) :
    ⨍ y in S, B.indicator (fun _ ↦ (1 : ℝ)) y = (volume (S ∩ B)).toReal / (volume S).toReal := by
  rw [setAverage_eq, integral_indicator hB, Measure.restrict_restrict hB, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, inter_comm, measureReal_def, measureReal_def,
    div_eq_inv_mul]

/-- The volume of the image of `S` under the homothety `w ↦ x + r w`. -/
theorem volume_image_add_smul (x : E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    volume ((fun w ↦ x + r • w) '' S) = ENNReal.ofReal (r ^ finrank ℝ E) * volume S := by
  have : (fun w ↦ x + r • w) '' S = (fun y ↦ x + y) '' (r • S) := by
    rw [← image_smul, image_image]
  rw [this, image_add_left, measure_preimage_add, Measure.addHaar_smul_of_nonneg _ hr]


/-- A thin slab of the unit half ball. -/
def halfSlab (ν : E) (η : ℝ) : Set E := closedBall 0 1 ∩ {w | 0 < ⟪w, ν⟫ ∧ ⟪w, ν⟫ ≤ η}

/-- The thin slabs `halfSlab ν (1/(k+1))` shrink to the empty set. -/
theorem tendsto_volume_halfSlab (ν : E) :
    Tendsto (fun k : ℕ ↦ volume (halfSlab ν (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
  have hm : Antitone fun k : ℕ ↦ halfSlab ν (1 / ((k : ℝ) + 1)) := by
    intro i j hij w hw
    refine ⟨hw.1, hw.2.1, hw.2.2.trans ?_⟩
    gcongr
  have hmeas : ∀ k : ℕ, NullMeasurableSet (halfSlab ν (1 / ((k : ℝ) + 1))) volume := fun k ↦ by
    have hc : Measurable fun w : E ↦ ⟪w, ν⟫ := (continuous_id.inner continuous_const).measurable
    rw [halfSlab, ofPred_and]
    exact (measurableSet_closedBall.inter ((measurableSet_lt measurable_const hc).inter
      (measurableSet_le hc measurable_const))).nullMeasurableSet
  have := tendsto_measure_iInter_atTop hmeas hm
    ⟨0, ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne⟩
  have h0 : (⋂ k : ℕ, halfSlab ν (1 / ((k : ℝ) + 1))) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun w hw ↦ ?_
    rw [mem_iInter] at hw
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hw 0).2.1
    exact (hw k).2.2.not_gt hk
  rwa [h0, measure_empty] at this

/-- If no point of `B` in `B_r(x₀)` lies above the slab `⟨x - x₀, ν⟩ ≤ η r` (for every `η > 0` and
small `r`), then `B` has density `0` in the half balls on the side of `ν`. -/
theorem tendsto_setAverage_indicator_halfBall {B : Set E} (hB : MeasurableSet B) {x₀ ν : E}
    (hν : ‖ν‖ = 1)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r, η * r < ⟪x - x₀, ν⟫ → x ∉ B) :
    Tendsto (fun r ↦ ⨍ y in halfBall x₀ (innerSL ℝ ν) r, B.indicator (fun _ ↦ (1 : ℝ)) y)
      (𝓝[>] 0) (𝓝 0) := by
  have hν0 : innerSL ℝ ν ≠ 0 := by
    intro h0
    have := congrArg (fun f ↦ f ν) h0
    simp [hν] at this
  set V := volume (closedBall (0 : E) 1)
  have hV0 : V ≠ 0 := (measure_closedBall_pos volume _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have hVr : 0 < V.toReal := ENNReal.toReal_pos hV0 hVt
  -- the volume of a half ball
  have hH : ∀ r, 0 ≤ r → volume (halfBall x₀ (innerSL ℝ ν) r) * 2 =
      ENNReal.ofReal (r ^ finrank ℝ E) * V := fun r hr ↦ by
    rw [← Measure.addHaar_closedBall' volume x₀ hr, ← volume_halfBall_add hν0,
      volume_halfBall_neg, mul_two]
  -- the bound at scale `r`
  have key : ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ⨍ y in halfBall x₀ (innerSL ℝ ν) r, B.indicator (fun _ ↦ (1 : ℝ)) y ≤
        2 * (volume (halfSlab ν η)).toReal / V.toReal := by
    intro η hη
    obtain ⟨R, hR, hRsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h (η / 2) (half_pos hη))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with r hr
    have hr0 : 0 < r := hr.1
    have hP : ∀ x ∈ ball x₀ (2 * r), η / 2 * (2 * r) < ⟪x - x₀, ν⟫ → x ∉ B :=
      hRsub (show 2 * r ∈ Ioo 0 R from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    set H := halfBall x₀ (innerSL ℝ ν) r
    have hsub : H ∩ B ⊆ (fun w ↦ x₀ + r • w) '' halfSlab ν η := by
      rintro y ⟨⟨hy1, hy2⟩, hyB⟩
      have hy2' : 0 < ⟪y - x₀, ν⟫ := by
        rw [real_inner_comm]; simpa using hy2
      have hle : ⟪y - x₀, ν⟫ ≤ η * r := by
        by_contra hlt
        refine hP y ?_ (by have := not_le.1 hlt; linarith) hyB
        rw [mem_ball]; rw [mem_closedBall] at hy1; linarith
      refine ⟨r⁻¹ • (y - x₀), ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
          ← dist_eq_norm, inv_mul_le_one₀ hr0]
        exact hy1
      · rw [real_inner_smul_left]; positivity
      · rw [real_inner_smul_left, inv_mul_le_iff₀ hr0]; linarith
      · simp only
        rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
    have h1 : volume (H ∩ B) ≤ ENNReal.ofReal (r ^ finrank ℝ E) * volume (halfSlab ν η) :=
      (measure_mono hsub).trans (volume_image_add_smul x₀ hr0.le _).le
    have hSt : volume (halfSlab ν η) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne
    have hHr : (volume H).toReal = r ^ finrank ℝ E * V.toReal / 2 := by
      have := congrArg ENNReal.toReal (hH r hr0.le)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      simp only [ENNReal.toReal_ofNat] at this
      linarith
    have hpos : 0 < r ^ finrank ℝ E * V.toReal / 2 := by positivity
    rw [setAverage_indicator_one hB, hHr, div_le_div_iff₀ hpos hVr]
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    calc (volume (H ∩ B)).toReal * V.toReal
        ≤ r ^ finrank ℝ E * (volume (halfSlab ν η)).toReal * V.toReal := by gcongr
      _ = 2 * (volume (halfSlab ν η)).toReal * (r ^ finrank ℝ E * V.toReal / 2) := by ring
  -- conclusion
  have hS := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_volume_halfSlab ν)
  rw [ENNReal.toReal_zero] at hS
  have hS' : Tendsto (fun k : ℕ ↦ 2 * (volume (halfSlab ν (1 / ((k : ℝ) + 1)))).toReal / V.toReal)
      atTop (𝓝 0) := by
    simpa using (hS.const_mul 2).div_const V.toReal
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun r ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [setAverage_indicator_one hB]
    exact ha.trans_le (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · obtain ⟨k, hk⟩ := (hS'.eventually (gt_mem_nhds hε)).exists
    filter_upwards [key _ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))] with r hr
    exact hr.trans_lt hk


/-- **An approximate jump from flatness**: if `A` contains the points of `B_r(x₀)` above the slab
`|⟨x - x₀, ν⟩| ≤ η r` and misses those below it (for every `η > 0` and small `r`), then `1_A` has
an approximate jump at `x₀` with limits `1`, `0` and normal `⟨ν, ·⟩`. -/
theorem isApproxJump_indicator_of_flat {A : Set E} (hA : MeasurableSet A) {x₀ ν : E}
    (hν : ‖ν‖ = 1)
    (hflat : ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r,
      (η * r < ⟪x - x₀, ν⟫ → x ∈ A) ∧ (⟪x - x₀, ν⟫ < -(η * r) → x ∉ A)) :
    IsApproxJump (A.indicator fun _ ↦ (1 : ℝ)) x₀ 1 0 (innerSL ℝ ν) := by
  refine ⟨by rw [innerSL_apply_norm, hν], one_ne_zero, ?_, ?_⟩
  · have h := tendsto_setAverage_indicator_halfBall hA.compl hν fun η hη ↦
      (hflat η hη).mono fun r hr x hx hlt hxA ↦ hxA ((hr x hx).1 hlt)
    refine h.congr fun r ↦ setAverage_congr_fun (measurableSet_halfBall _ _ _)
      (Eventually.of_forall fun y _ ↦ ?_)
    by_cases hy : y ∈ A <;> simp [hy]
  · have hν' : ‖-ν‖ = 1 := by rw [norm_neg, hν]
    have h := tendsto_setAverage_indicator_halfBall hA hν' fun η hη ↦
      (hflat η hη).mono fun r hr x hx hlt ↦ (hr x hx).2 (by rw [inner_neg_right] at hlt; linarith)
    rw [← map_neg]
    refine h.congr fun r ↦ setAverage_congr_fun (measurableSet_halfBall _ _ _)
      (Eventually.of_forall fun y _ ↦ ?_)
    by_cases hy : y ∈ A <;> simp [hy]

variable {e : E} {g : E → ℝ} {L : ℝ≥0}

/-! ### The region above the graph -/

/-- The height `graphHeight e g` is `(1 + L)`-Lipschitz. -/
theorem lipschitzWith_graphHeight (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    LipschitzWith (1 + L) (graphHeight e g) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hP : dist (projOrth e x) (projOrth e y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact norm_projOrth_le e _
  rw [Real.dist_eq, graphHeight, graphHeight]
  calc |⟪e, x⟫ - g (projOrth e x) - (⟪e, y⟫ - g (projOrth e y))|
      = |⟪e, x - y⟫ - (g (projOrth e x) - g (projOrth e y))| := by
        rw [inner_sub_right]; ring_nf
    _ ≤ |⟪e, x - y⟫| + |g (projOrth e x) - g (projOrth e y)| := abs_sub _ _
    _ ≤ ‖x - y‖ + L * dist x y := by
        gcongr
        · exact (abs_real_inner_le_norm _ _).trans (by rw [he, one_mul])
        · rw [← Real.dist_eq]; exact (hg.dist_le_mul _ _).trans (by gcongr)
    _ = ((1 + L : ℝ≥0) : ℝ) * dist x y := by rw [dist_eq_norm]; push_cast; ring

theorem isGraphFun_graphHeight (he : ‖e‖ = 1) (g : E → ℝ) : IsGraphFun (graphHeight e g) e :=
  graphHeight_add_smul he g

/-- The region `{graphHeight e g > 0}` above the graph is a Lipschitz domain. -/
theorem isLipschitzDomain_epigraph (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    IsLipschitzDomain (epigraph (lipschitzWith_graphHeight he hg).continuous) :=
  fun _ _ ↦ ⟨⊤, graphHeight e g, e, 1 + L, trivial, lipschitzWith_graphHeight he hg,
    isGraphFun_graphHeight he g, fun _ _ ↦ Iff.rfl⟩

/-- The boundary of the region above the graph is the graph. -/
theorem frontier_epigraph_graphHeight (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    frontier {x | 0 < graphHeight e g x} = lipGraph e g := by
  have hc := (lipschitzWith_graphHeight he hg).continuous
  refine subset_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have := frontier_lt_subset_eq continuous_const hc hx
    exact this.symm
  · have hx0 : graphHeight e g x = 0 := hx
    rw [(isOpen_lt continuous_const hc).frontier_eq]
    refine ⟨?_, fun h ↦ by simp [hx0] at h⟩
    have ht : Tendsto (fun t : ℝ ↦ x + t • e) (𝓝[>] 0) (𝓝 x) := by
      have : Tendsto (fun t : ℝ ↦ x + t • e) (𝓝 0) (𝓝 (x + (0 : ℝ) • e)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const e)
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < graphHeight e g (x + t • e)
    rw [graphHeight_add_smul he, hx0, zero_add]
    exact ht

/-- **Locally finite perimeter**: `1_U ∈ BV(Ω')` for every bounded open `Ω'`. -/
theorem memBV_indicator_epigraph (he : ‖e‖ = 1) (hg : LipschitzWith L g) {Ω' : Opens E}
    (hb : Bornology.IsBounded (Ω' : Set E)) :
    MemBV Ω' ({x | 0 < graphHeight e g x}.indicator fun _ ↦ (1 : ℝ)) := by
  have hlip := lipschitzWith_graphHeight he hg
  set U := epigraph hlip.continuous
  have hUm : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  obtain ⟨R, hR, hΩR⟩ := hb.subset_closedBall_lt 0 0
  let ψ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  have hψ1 : ∀ x ∈ (Ω' : Set E), ψ x = 1 := fun x hx ↦ ψ.one_of_mem_closedBall (hΩR hx)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport
    (ψ.contDiff (n := 1)) one_ne_zero
  have hψBV : MemBV U ψ := ((hK.memBV_variation_le ψ.hasCompactSupport).1).mono le_top
  obtain ⟨C, -, hC⟩ := exists_variation_indicator_epigraph_le (E := E)
  have hV := hC hlip (isGraphFun_graphHeight he g) hψBV
  have hBV : MemBV (⊤ : Opens E) ((U : Set E).indicator ψ) := by
    refine ⟨?_, hV.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψBV.2)⟩
    exact (((ψ.contDiff (n := 0)).continuous.integrable_of_hasCompactSupport
      ψ.hasCompactSupport).indicator hUm).integrableOn
  refine (hBV.mono le_top).congr_ae (ae_restrict_of_forall_mem Ω'.isOpen.measurableSet
    fun x hx ↦ ?_)
  have e1 : ((U : Set E)) = {x | 0 < graphHeight e g x} := rfl
  rw [← e1]
  by_cases hxU : x ∈ (U : Set E)
  · rw [indicator_of_mem hxU, indicator_of_mem hxU, hψ1 x hx]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]

variable {p : ℝ≥0} (hp : NNReal.HolderConjugate (finrank ℝ E) p)
include hp

/-- The reduced boundary of `U` in `Ω'` lies on the graph. -/
theorem reducedBoundary_epigraph_subset (he : ‖e‖ = 1) (hg : LipschitzWith L g) {Ω' : Opens E}
    (hb : Bornology.IsBounded (Ω' : Set E)) :
    reducedBoundary Ω' ({x | 0 < graphHeight e g x}.indicator fun _ ↦ (1 : ℝ)) ⊆
      lipGraph e g ∩ Ω' := fun x hx ↦ by
  have hc := (lipschitzWith_graphHeight he hg).continuous
  refine ⟨?_, hx.1⟩
  rw [← frontier_epigraph_graphHeight he hg]
  exact reducedBoundary_subset_frontier' (isOpen_lt continuous_const hc) hp
    (memBV_indicator_epigraph he hg hb) hx

/-- `ℋ^{n-1}`-almost every point of `Γ ∩ Ω'` is in the reduced boundary of `U`. -/
theorem hausdorffMeasure_lipGraph_diff_reducedBoundary (he : ‖e‖ = 1) (hg : LipschitzWith L g)
    {Ω' : Opens E} (hb : Bornology.IsBounded (Ω' : Set E)) :
    μH[((finrank ℝ E - 1 : ℕ) : ℝ)] ((lipGraph e g ∩ Ω') \
      reducedBoundary Ω' ({x | 0 < graphHeight e g x}.indicator fun _ ↦ (1 : ℝ))) = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hlip := lipschitzWith_graphHeight he hg
  have hD := isLipschitzDomain_epigraph he hg
  have hfr : frontier ((epigraph hlip.continuous : Opens E) : Set E) = lipGraph e g :=
    frontier_epigraph_graphHeight he hg
  refine measure_mono_null (fun x hx ↦ ?_) (hausdorff_null_essentialBoundary_sdiff
    (isOpen_lt continuous_const hlip.continuous).measurableSet
    (memBV_indicator_epigraph he hg hb) hp)
  obtain ⟨⟨hxΓ, hxΩ⟩, hxR⟩ := hx
  rw [← hfr] at hxΓ
  exact ⟨⟨hxΩ, hD.not_hasDensity_zero hxΓ, hD.not_hasDensity_one hxΓ⟩, hxR⟩

/-! ### The normal and the Gauss–Green formula -/


/-- **The reduced normal of `U` is the normal of the graph** at points of `∂*U` where the height is
differentiable. -/
theorem reducedNormal_epigraph (he : ‖e‖ = 1) (hg : LipschitzWith L g) {Ω' : Opens E}
    (hb : Bornology.IsBounded (Ω' : Set E)) {x : E}
    (hx : x ∈ reducedBoundary Ω' ({x | 0 < graphHeight e g x}.indicator fun _ ↦ (1 : ℝ)))
    (hd : DifferentiableAt ℝ (graphHeight e g) x) :
    reducedNormal Ω' ({x | 0 < graphHeight e g x}.indicator fun _ ↦ (1 : ℝ)) x =
      innerSL ℝ (graphNormal e g x) := by
  have hc := (lipschitzWith_graphHeight he hg).continuous
  have hUm : MeasurableSet {x | 0 < graphHeight e g x} :=
    (isOpen_lt continuous_const hc).measurableSet
  have hBV := memBV_indicator_epigraph he hg hb
  have hxΓ := (reducedBoundary_epigraph_subset hp he hg hb hx).1
  have h1 := (hasApproxLimitHalfVec_indicator_of_mem_reducedBoundary hUm hBV hp hx).1
  have h2 := isApproxJump_indicator_of_flat hUm (norm_graphNormal he hd)
    fun η hη ↦ (flat_graphNormal he hd hxΓ η hη).mono fun r hr y hy ↦
      ⟨(hr y hy).1, fun hlt ↦ (hr y hy).2 hlt |>.not_gt⟩
  rcases h1.unique (integrableNear_of_mem hBV.1 hx.1) h2 with h | h
  · exact h.2.2
  · exact absurd h.1 one_ne_zero

/-- **Gauss–Green formula** in a bounded open set `Ω'`: for `ψ ∈ 𝓓(Ω')`,
`∫_U ∂_v ψ = - c ∫_{Γ ∩ Ω'} ψ ⟨ν_Γ, v⟩ dℋ^{n-1}`. -/
theorem gaussGreen_epigraph (he : ‖e‖ = 1) (hg : LipschitzWith L g) {Ω' : Opens E}
    (hb : Bornology.IsBounded (Ω' : Set E)) (ψ : 𝓓(Ω', ℝ)) (v : E) :
    ∫ y in {x | 0 < graphHeight e g x}, lineDeriv ℝ ψ y v =
      -(gaussGreenConst E * ∫ y in lipGraph e g ∩ Ω', ψ y * ⟪graphNormal e g y, v⟫
        ∂μH[((finrank ℝ E - 1 : ℕ) : ℝ)]) := by
  have hc := (lipschitzWith_graphHeight he hg).continuous
  have hUm : MeasurableSet {x | 0 < graphHeight e g x} :=
    (isOpen_lt continuous_const hc).measurableSet
  rw [gaussGreen hUm (memBV_indicator_epigraph he hg hb) hp ψ v]
  congr 2
  set R := reducedBoundary Ω' ({x | 0 < graphHeight e g x}.indicator fun _ ↦ (1 : ℝ))
  have hsub := reducedBoundary_epigraph_subset hp he hg hb
  have hnull := hausdorffMeasure_lipGraph_diff_reducedBoundary hp he hg hb
  have hset : R =ᵐ[μH[((finrank ℝ E - 1 : ℕ) : ℝ)]] (lipGraph e g ∩ Ω' : Set E) :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub, measure_empty], hnull⟩
  rw [setIntegral_congr_set hset]
  have hm : finrank ℝ E - 1 + 1 = finrank ℝ E := by
    have : 0 < finrank ℝ E := by exact_mod_cast hp.pos
    omega
  have hnd := hausdorffMeasure_lipGraph_not_differentiableAt hm he hg
  have hΓ : IsClosed (lipGraph e g) := isClosed_eq (lipschitzWith_graphHeight he hg).continuous
    continuous_const
  refine setIntegral_congr_ae (hΓ.measurableSet.inter Ω'.isOpen.measurableSet) ?_
  have h2 : ∀ᵐ x ∂μH[((finrank ℝ E - 1 : ℕ) : ℝ)], x ∉ (lipGraph e g ∩ Ω') \ R :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  have h3 : ∀ᵐ x ∂μH[((finrank ℝ E - 1 : ℕ) : ℝ)],
      x ∉ {x | x ∈ lipGraph e g ∧ ¬ DifferentiableAt ℝ (graphHeight e g) x} :=
    measure_eq_zero_iff_ae_notMem.1 hnd
  filter_upwards [h2, h3] with x hx2 hx3 hx
  have hxR : x ∈ R := by_contra fun h ↦ hx2 ⟨hx, h⟩
  have hxd : DifferentiableAt ℝ (graphHeight e g) x := by_contra fun h ↦ hx3 ⟨hx.1, h⟩
  rw [reducedNormal_epigraph hp he hg hb hxR hxd, innerSL_apply_apply]

/-- **Gauss–Green for the region above a Lipschitz graph**: for smooth `ψ` with compact support,
`∫_U ∂_v ψ = - c ∫_Γ ψ ⟨ν_Γ, v⟩ dℋ^{n-1}`, i.e. `D 1_U = c ν_Γ ℋ^{n-1} ⌞ Γ`. -/
theorem gaussGreen_subgraph (he : ‖e‖ = 1) (hg : LipschitzWith L g) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (v : E) :
    ∫ y in {x | 0 < graphHeight e g x}, lineDeriv ℝ ψ y v =
      -(gaussGreenConst E * ∫ y in lipGraph e g, ψ y * ⟪graphNormal e g y, v⟫
        ∂μH[((finrank ℝ E - 1 : ℕ) : ℝ)]) := by
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_ball 0
  let Ω' : Opens E := ⟨ball 0 R, isOpen_ball⟩
  let ψ' : 𝓓(Ω', ℝ) := ⟨ψ, hψ, hψc, hR⟩
  have h := gaussGreen_epigraph hp he hg (Ω' := Ω') isBounded_ball ψ' v
  change ∫ y in {x | 0 < graphHeight e g x}, lineDeriv ℝ ψ y v =
    -(gaussGreenConst E * ∫ y in lipGraph e g ∩ ball 0 R, ψ y * ⟪graphNormal e g y, v⟫
      ∂μH[((finrank ℝ E - 1 : ℕ) : ℝ)]) at h
  have hΓ : MeasurableSet (lipGraph e g) :=
    (isClosed_eq (lipschitzWith_graphHeight he hg).continuous continuous_const).measurableSet
  rw [h, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (t := lipGraph e g) hΓ
    inter_subset_left]
  rintro x ⟨hx, hx'⟩
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx' ⟨hx, hR h⟩), zero_mul]

end Haar

/-! ### The area formula in a chart

Here `E` carries the volume of its inner product structure, as in `exists_graphChart`. -/

section Chart

variable [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {e : E} {g : E → ℝ} {L : ℝ≥0}

/-- The integral identity behind the area formula: for a chart `Ψ` adapted to the graph in the
direction `ξ`, `∫_W φ(Ψ(y, 0)) dy = c ∫_Γ φ ⟨ν_Γ, ξ⟩ dℋ^{n-1}`. -/
theorem integral_graphChart {p : ℝ≥0} (hp : NNReal.HolderConjugate (finrank ℝ E) p)
    (he : ‖e‖ = 1) (hg : LipschitzWith L g) {ξ : E} (hξ : ‖ξ‖ = 1) (Ψ : W × ℝ ≃ₜ E)
    (hΨ : MeasurePreserving Ψ (volume : Measure (W × ℝ)) (volume : Measure E))
    (hadd : ∀ y t s, Ψ (y, t) + s • ξ = Ψ (y, t + s))
    (hsign : ∀ q, 0 < graphHeight e g (Ψ q) ↔ 0 < q.2)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ y, φ (Ψ (y, 0)) = gaussGreenConst E *
      ∫ x in lipGraph e g, φ x * ⟪graphNormal e g x, ξ⟫ ∂μH[((finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hGG := gaussGreen_subgraph hp he hg hφ hφc ξ
  set U := {x | 0 < graphHeight e g x}
  have hU : MeasurableSet U :=
    (isOpen_lt continuous_const (lipschitzWith_graphHeight he hg).continuous).measurableSet
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  set f : E → ℝ := fun x ↦ fderiv ℝ φ x ξ
  have hfc : Continuous f := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfs : HasCompactSupport f := hφc.fderiv_apply (𝕜 := ℝ) ξ
  have hfi : Integrable (U.indicator f) := (hfc.integrable_of_hasCompactSupport hfs).indicator hU
  have h1 : ∫ x in U, lineDeriv ℝ φ x ξ = ∫ q, U.indicator f (Ψ q) := by
    rw [hΨ.integral_comp Ψ.measurableEmbedding, integral_indicator hU]
    exact setIntegral_congr_fun hU fun x _ ↦ (hd x).lineDeriv_eq_fderiv
  -- the inner integrals
  have hline : ∀ y : W, ∫ t, U.indicator f (Ψ (y, t)) = -φ (Ψ (y, 0)) := by
    intro y
    have hiso : Isometry fun t : ℝ ↦ Ψ (y, 0) + t • ξ := by
      refine Isometry.of_dist_eq fun s t ↦ ?_
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hξ, mul_one,
        Real.dist_eq, Real.norm_eq_abs]
    have hcomp : ∀ t, Ψ (y, t) = Ψ (y, 0) + t • ξ := fun t ↦ by rw [hadd, zero_add]
    have hind : ∀ t, U.indicator f (Ψ (y, t)) = (Ioi 0).indicator (fun t ↦ f (Ψ (y, t))) t := by
      intro t
      by_cases ht : 0 < t
      · rw [indicator_of_mem (show Ψ (y, t) ∈ U from (hsign (y, t)).2 ht),
          indicator_of_mem (show t ∈ Ioi 0 from ht)]
      · rw [indicator_of_notMem (show Ψ (y, t) ∉ U from fun h ↦ ht ((hsign (y, t)).1 h)),
          indicator_of_notMem (show t ∉ Ioi 0 from ht)]
    simp_rw [hind]
    rw [integral_indicator measurableSet_Ioi]
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun t ↦ φ (Ψ (y, 0) + t • ξ)) (f (Ψ (y, t))) t := by
      intro t _
      have := (hd (Ψ (y, 0) + t • ξ)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const ξ).const_add (Ψ (y, 0)))
      rw [one_smul] at this
      rw [hcomp t]
      exact this
    have hint : IntegrableOn (fun t ↦ f (Ψ (y, t))) (Ioi 0) := by
      have : (fun t ↦ f (Ψ (y, t))) = fun t ↦ f (Ψ (y, 0) + t • ξ) :=
        funext fun t ↦ by rw [hcomp t]
      rw [this]
      exact ((hfc.comp hiso.continuous).integrable_of_hasCompactSupport
        (hfs.comp_isClosedEmbedding hiso.isClosedEmbedding)).integrableOn
    have hlim : Tendsto (fun t ↦ φ (Ψ (y, 0) + t • ξ)) atTop (𝓝 0) :=
      (hφc.comp_isClosedEmbedding hiso.isClosedEmbedding).is_zero_at_infty.mono_left
        atTop_le_cocompact
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim, zero_smul, add_zero, zero_sub]
  have h2 : ∫ q, U.indicator f (Ψ q) = ∫ y, -φ (Ψ (y, 0)) := by
    rw [Measure.volume_eq_prod, integral_prod _ ?_]
    · exact integral_congr_ae (Eventually.of_forall hline)
    · rw [← Measure.volume_eq_prod]
      exact (hΨ.integrable_comp_emb Ψ.measurableEmbedding).2 hfi
  rw [h1, h2, integral_neg] at hGG
  linarith

/-- **Area formula in the chart**: the image of Lebesgue measure under `y ↦ Ψ(y, 0)` is
`c ⟨ν_Γ, ξ⟩ ℋ^{n-1} ⌞ Γ`. -/
theorem map_graphChart {p : ℝ≥0} (hp : NNReal.HolderConjugate (finrank ℝ E) p)
    (he : ‖e‖ = 1) (hg : LipschitzWith L g) {ξ : E} (hξ : ‖ξ‖ = 1) (htr : IsTransversal e L ξ)
    (Ψ : W × ℝ ≃ₜ E) (hΨ : MeasurePreserving Ψ (volume : Measure (W × ℝ)) (volume : Measure E))
    (hadd : ∀ y t s, Ψ (y, t) + s • ξ = Ψ (y, t + s))
    (hsign : ∀ q, 0 < graphHeight e g (Ψ q) ↔ 0 < q.2) :
    (volume : Measure W).map (fun y ↦ Ψ (y, 0)) =
      (μH[((finrank ℝ E - 1 : ℕ) : ℝ)].restrict (lipGraph e g)).withDensity
        fun x ↦ ENNReal.ofReal (gaussGreenConst E * ⟪graphNormal e g x, ξ⟫) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hm : finrank ℝ E - 1 + 1 = finrank ℝ E := by
    have : 0 < finrank ℝ E := by exact_mod_cast hp.pos
    omega
  have hc0 := gaussGreenConst_pos (E := E)
  have hΓ : MeasurableSet (lipGraph e g) :=
    (isClosed_eq (lipschitzWith_graphHeight he hg).continuous continuous_const).measurableSet
  have hf : Continuous fun y : W ↦ Ψ (y, 0) := Ψ.continuous.comp (by fun_prop)
  set ρ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (gaussGreenConst E * ⟪graphNormal e g x, ξ⟫)
  have hρm : Measurable ρ := ENNReal.measurable_ofReal.comp
    (measurable_const.mul ((measurable_graphNormal e g).inner measurable_const))
  have hρle : ∀ x, ρ x ≤ ENNReal.ofReal (gaussGreenConst E) := fun x ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have : ⟪graphNormal e g x, ξ⟫ ≤ 1 := (real_inner_le_norm _ _).trans (by
      rw [hξ, mul_one]; exact norm_graphNormal_le e g x)
    nlinarith
  -- local finiteness of both sides
  have : IsFiniteMeasureOnCompacts ((volume : Measure W).map fun y ↦ Ψ (y, 0)) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply hf.measurable hK.measurableSet]
    have hsub : (fun y ↦ Ψ (y, 0)) ⁻¹' K ⊆ Prod.fst '' (Ψ.symm '' K) := fun y hy ↦
      ⟨(y, 0), ⟨Ψ (y, 0), hy, Ψ.symm_apply_apply _⟩, rfl⟩
    exact (measure_mono hsub).trans_lt ((hK.image Ψ.symm.continuous).image
      continuous_fst).measure_lt_top
  have hfin := isFiniteMeasureOnCompacts_restrict_lipGraph hm he hg
  have : IsFiniteMeasureOnCompacts ((μH[((finrank ℝ E - 1 : ℕ) : ℝ)].restrict
      (lipGraph e g)).withDensity ρ) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [withDensity_apply _ hK.measurableSet]
    calc ∫⁻ x in K, ρ x ∂μH[((finrank ℝ E - 1 : ℕ) : ℝ)].restrict (lipGraph e g)
        ≤ ∫⁻ _ in K, ENNReal.ofReal (gaussGreenConst E)
            ∂μH[((finrank ℝ E - 1 : ℕ) : ℝ)].restrict (lipGraph e g) := lintegral_mono hρle
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin.lt_top_of_isCompact hK)
  refine Measure.ext_of_integral_contDiff_eq fun φ hφ hφc ↦ ?_
  rw [integral_map hf.aemeasurable hφ.continuous.aestronglyMeasurable,
    integral_graphChart hp he hg hξ Ψ hΨ hadd hsign hφ hφc,
    integral_withDensity_eq_integral_toReal_smul₀ hρm.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_ae hΓ ?_
  have hnd := hausdorffMeasure_lipGraph_not_differentiableAt hm he hg
  have h3 : ∀ᵐ x ∂μH[((finrank ℝ E - 1 : ℕ) : ℝ)],
      x ∉ {x | x ∈ lipGraph e g ∧ ¬ DifferentiableAt ℝ (graphHeight e g) x} :=
    measure_eq_zero_iff_ae_notMem.1 hnd
  filter_upwards [h3] with x hx3 hx
  have hxd : DifferentiableAt ℝ (graphHeight e g) x := by_contra fun h ↦ hx3 ⟨hx, h⟩
  rw [ENNReal.toReal_ofReal (mul_pos hc0 (inner_graphNormal_pos hg htr hxd)).le, smul_eq_mul]
  ring

end Chart

end BV
