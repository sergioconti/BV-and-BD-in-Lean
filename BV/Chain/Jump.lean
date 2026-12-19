/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Fine

/-!
# The chain rule on the jump set

Weighted version of the jump formula: for a bounded `f ∈ BV(Ω)` (`Ω` bounded), a Borel set
`S ⊆ Σ = Ω ∩ {α < β}` and a bounded Borel weight `h`,
`∫ h(t) D_v (levelFun f t)(S) dt = c ∫_S (∫_α^β h) ν_f v dμH[n-1]`.

## Main declarations

* `integral_mul_lineDerivMeasure_levelFun_jump`
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- Good points of `Σ`: off a `μH[n-1]`-null set, every `x ∈ {α < τ < β}` (`τ ∈ T`) lies in `∂*E_τ`
and the polar density of `Df` at `x` agrees with the normal of `E_τ`. -/
theorem ae_goodPoint_jump (hΩ : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfi : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    {T : Set ℝ} (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) (v : E) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∉ levelNull Ω f T ∧
      ∀ τ ∈ T, x ∈ (Ω : Set E) → levelAlpha T f x < τ → τ < levelBeta T f x →
        x ∈ reducedBoundary Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) ∧
        polarExt Ω f x v = reducedNormal Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x v := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hk
  have hαm : Measurable (levelAlpha T f) := measurable_levelAlpha hTd hM hTc hf
  have hβm : Measurable (levelBeta T f) := measurable_levelBeta hTd hM hTc hf
  have hmeasE : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  have hN : μH[k] (levelNull Ω f T) = 0 := hausdorff_levelNull hf hTc hTBV hp
  have hNae : ∀ᵐ x ∂μH[k], x ∉ levelNull Ω f T := by
    rw [ae_iff]; simpa using hN
  have hall : ∀ τ ∈ T, ∀ᵐ x ∂μH[k], x ∉ levelNull Ω f T → x ∈ (Ω : Set E) →
      levelAlpha T f x < τ → τ < levelBeta T f x →
        x ∈ reducedBoundary Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) ∧
        polarExt Ω f x v = reducedNormal Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x v := by
    intro τ hτT
    have hP : MeasurableSet {x | x ∈ (Ω : Set E) ∧ levelAlpha T f x < τ ∧ τ < levelBeta T f x} :=
      Ω.isOpen.measurableSet.inter ((measurableSet_lt hαm measurable_const).inter
        (measurableSet_lt measurable_const hβm))
    have hJ := jumpDirection hΩ hf hM hfi hV hp hTc hTd hTBV hτT v
    rw [ae_restrict_iff' hP] at hJ
    have hMτ : MeasurableSet (halfSet Ω {y : E | τ < f y}) := measurableSet_halfSet (hmeasE τ)
    have hH := ae_restrict_halfSet (hmeasE τ) (hTBV τ hτT) hp
    rw [ae_restrict_iff' hMτ] at hH
    filter_upwards [hJ, hH] with x hxJ hxH hxN hxΩ hxα hxβ
    have tri := tri_of_not_mem_levelNull hxΩ hxN
    have hxR : x ∈ reducedBoundary Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) :=
      mem_RB_of_levels (RB := fun s ↦ reducedBoundary Ω ({y | s < f y}.indicator fun _ ↦ (1 : ℝ)))
        hM hTd (fun s hs ↦ tri s hs) hτT hxα hxβ
    have hxM : x ∈ halfSet Ω {y : E | τ < f y} :=
      ⟨hxΩ, hasDensity_half_of_mem_reducedBoundary (hmeasE τ) (hTBV τ hτT) hxR hp⟩
    refine ⟨hxR, ?_⟩
    rw [hxJ ⟨hxΩ, hxα, hxβ⟩, (hxH hxM).2]
  have hall' := (ae_ball_iff hTc).2 hall
  filter_upwards [hall', hNae] with x hx hxN
  exact ⟨hxN, fun τ hτ ↦ hx τ hτ hxN⟩

/-- At a good point of `Σ`, `|ν_f(x) v| ≤ ‖v‖`. -/
theorem abs_polarExt_le_of_goodPoint {f : E → ℝ}
    {T : Set ℝ} (hTd : Dense T) (v : E) {x : E} (hxΩ : x ∈ (Ω : Set E))
    (hxJ : levelAlpha T f x < levelBeta T f x)
    (hx : ∀ τ ∈ T, x ∈ (Ω : Set E) → levelAlpha T f x < τ → τ < levelBeta T f x →
        x ∈ reducedBoundary Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) ∧
        polarExt Ω f x v = reducedNormal Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x v) :
    |polarExt Ω f x v| ≤ ‖v‖ := by
  obtain ⟨τ, hτT, hατ, hτβ⟩ := hTd.exists_mem_open isOpen_Ioo
    (⟨(levelAlpha T f x + levelBeta T f x) / 2, by constructor <;> linarith⟩ :
      (Ioo (levelAlpha T f x) (levelBeta T f x)).Nonempty)
  obtain ⟨hxR, he⟩ := hx τ hτT hxΩ hατ hτβ
  rw [he, ← Real.norm_eq_abs]
  calc ‖reducedNormal Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x v‖
      ≤ ‖reducedNormal Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x‖ * ‖v‖ :=
        (reducedNormal Ω _ x).le_opNorm v
    _ = ‖v‖ := by rw [norm_reducedNormal hxR, one_mul]

/-- **Slice formula on `Σ`**: for a good level `t` and a Borel `S ⊆ Σ`,
`D_v (levelFun f t)(S) = c ∫_{{α < t < β} ∩ S} ν_f v dμH[n-1]`. -/
theorem levelFun_slice_eq_jump (hΩ : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfi : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    {T : Set ℝ} (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) (v : E) {S : Set E}
    (hS : MeasurableSet S) (hSJ : S ⊆ (Ω : Set E) ∩ {x | levelAlpha T f x < levelBeta T f x})
    {t : ℝ} (hl : MemBV Ω (levelFun f t))
    (hα0 : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (S ∩ {x | levelAlpha T f x = t}) = 0)
    (hβ0 : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (S ∩ {x | levelBeta T f x = t}) = 0) :
    lineDerivMeasure Ω (levelFun f t) v (Subtype.val ⁻¹' S) =
      gaussGreenConst E * ∫ x in {x | levelAlpha T f x < t ∧ t < levelBeta T f x} ∩ S,
        polarExt Ω f x v ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hk
  set α := levelAlpha T f with hα
  set β := levelBeta T f with hβ
  have hmeasE : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  have hindt := memBV_indicator_superlevel_of_levelFun hΩ hl
  rw [lineDerivMeasure_levelFun_eq_ind hf hl hindt,
    lineDerivMeasure_ind_eq (hmeasE t) hindt hp v hS]
  congr 1
  have hMt : MeasurableSet (halfSet Ω {y : E | t < f y}) := measurableSet_halfSet (hmeasE t)
  have hSΩ : S ⊆ (Ω : Set E) := fun x hx ↦ (hSJ hx).1
  have hfed := (federer (hmeasE t) hindt hp).2
  have hsl := slice_ae_eq hΩ hf hM hp hTc hTd hTBV hindt hα0 hβ0 hSΩ
  have hset : (S ∩ halfSet Ω {y : E | t < f y} : Set E) =ᵐ[μH[k]]
      ({x | α x < t ∧ t < β x} ∩ S) := by
    refine EventuallyEqSet.trans ?_ hsl
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_) hfed
      exact ⟨hx.1.2, fun h ↦ hx.2 ⟨hx.1.1, h⟩⟩
    · have : (S ∩ reducedBoundary Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) \
          (S ∩ halfSet Ω {y : E | t < f y}) = ∅ := by
        ext x
        simp only [Set.mem_sdiff, mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hxS, hxR⟩, hxn⟩
        exact hxn ⟨hxS, (federer (hmeasE t) hindt hp).1 hxR⟩
      rw [this]; exact measure_empty
  rw [← setIntegral_congr_set hset]
  refine setIntegral_congr_ae (hS.inter hMt) ?_
  have ht1 := ae_restrict_halfSet (hmeasE t) hindt hp
  rw [ae_restrict_iff' hMt] at ht1
  filter_upwards [ht1, ae_goodPoint_jump hΩ hf hM hfi hV hp hTc hTd hTBV v]
    with x hxt hxg hxSM
  obtain ⟨hxS, hxM⟩ := hxSM
  obtain ⟨hxRt, hnt'⟩ := hxt hxM
  obtain ⟨hxΩ, hxJ⟩ := hSJ hxS
  obtain ⟨τ, hτT, hατ, hτβ⟩ := hTd.exists_mem_open isOpen_Ioo
    (⟨(α x + β x) / 2, by constructor <;> linarith [hxJ.out]⟩ : (Ioo (α x) (β x)).Nonempty)
  obtain ⟨hxRτ, he⟩ := hxg.2 τ hτT hxΩ hατ hτβ
  have hrn : reducedNormal Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) x =
      reducedNormal Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x := by
    rcases le_total t τ with h | h
    · exact (reducedNormal_eq_of_subset (hmeasE τ) (hmeasE t) (hTBV τ hτT) hindt
        (fun y hy ↦ lt_of_le_of_lt h hy) hxRτ hxRt hp).symm
    · exact reducedNormal_eq_of_subset (hmeasE t) (hmeasE τ) hindt (hTBV τ hτT)
        (fun y hy ↦ lt_of_le_of_lt h hy) hxRt hxRτ hp
  rw [← hnt', hrn, he]

/-- **Weighted jump formula**: on a Borel `S ⊆ Σ = Ω ∩ {α < β}`,
`∫ h(t) D_v (levelFun f t)(S) dt = c ∫_S (∫_{(α, β)} h) ν_f v dμH[n-1]`. -/
theorem integral_mul_lineDerivMeasure_levelFun_jump (hΩ : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfi : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    {T : Set ℝ} (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)))
    {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hb : ∀ t, |h t| ≤ C) (v : E) {S : Set E}
    (hS : MeasurableSet S) (hSJ : S ⊆ (Ω : Set E) ∩ {x | levelAlpha T f x < levelBeta T f x}) :
    ∫ t, h t * lineDerivMeasure Ω (levelFun f t) v (Subtype.val ⁻¹' S) =
      gaussGreenConst E * ∫ x in S, (∫ t in Ioo (levelAlpha T f x) (levelBeta T f x), h t) *
        polarExt Ω f x v ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hk
  set α := levelAlpha T f with hα
  set β := levelBeta T f with hβ
  have hαm : Measurable α := measurable_levelAlpha hTd hM hTc hf
  have hβm : Measurable β := measurable_levelBeta hTd hM hTc hf
  have hQ : MeasurableSet {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1} :=
    measurableSet_levelAlpha_lt_lt_levelBeta hTd hM hTc hf
  have hfBV : MemBV Ω f := ⟨hfi, lt_top_iff_ne_top.2 hV⟩
  set c : ℝ := gaussGreenConst E with hc
  have hc0 : 0 < c := gaussGreenConst_pos
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  -- truncated polar density
  set G : E → ℝ := fun x ↦ polarExt Ω f x v with hG
  have hGm : Measurable G :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hfBV.measurable_polarExt
  set Gc : E → ℝ := fun x ↦ max (-‖v‖) (min ‖v‖ (G x)) with hGc
  have hGcm : Measurable Gc := measurable_const.max (measurable_const.min hGm)
  have hGcb : ∀ x, |Gc x| ≤ ‖v‖ := by
    intro x
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith [norm_nonneg v]) (min_le_left _ _)
  have hGcS : ∀ᵐ x ∂μH[k], x ∈ S → Gc x = G x := by
    filter_upwards [ae_goodPoint_jump hΩ hf hM hfi hV hp hTc hTd hTBV v] with x hx hxS
    obtain ⟨hxΩ, hxJ⟩ := hSJ hxS
    have hbd := abs_polarExt_le_of_goodPoint hTd v hxΩ hxJ hx.2
    rw [hGc]; simp only
    rw [min_eq_right (le_trans (le_abs_self _) hbd),
      max_eq_right (by linarith [neg_abs_le (G x)])]
  -- finiteness of `∫_S (β - α) dμH`
  have hfin : ∫⁻ x in S, ENNReal.ofReal (β x - α x) ∂μH[k] < ∞ := by
    have h := jumpModulus hΩ hf hM hfi hV hp hTc hTd hTBV (B := S) hS
    rw [inter_eq_left.2 hSJ] at h
    have h' : ENNReal.ofReal c * ∫⁻ x in S, ENNReal.ofReal (β x - α x) ∂μH[k] < ∞ := by
      rw [← h]; exact measure_lt_top _ _
    have hcE : ENNReal.ofReal c ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hc0
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.mul_top hcE] at h'
    exact lt_irrefl _ h'
  have hsf := sigmaFinite_restrict_jump hΩ hf hM hp hTc hTd hTBV hS hSJ
  set μS := μH[k].restrict S with hμS
  have hCα : {t : ℝ | 0 < μS {x | α x = t}}.Countable :=
    Measure.countable_meas_level_set_pos hαm
  have hCβ : {t : ℝ | 0 < μS {x | β x = t}}.Countable :=
    Measure.countable_meas_level_set_pos hβm
  set Φ : E → ℝ → ℝ := fun x t ↦ ({x | α x < t ∧ t < β x}).indicator (fun x ↦ h t * Gc x) x
    with hΦ
  have hΦq : Function.uncurry Φ = {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1}.indicator
      (fun q ↦ h q.2 * Gc q.1) := by
    funext q; obtain ⟨x, t⟩ := q; simp [hΦ, Set.indicator]
  have hΦm : Measurable (Function.uncurry Φ) := by
    rw [hΦq]; exact ((hm.comp measurable_snd).mul (hGcm.comp measurable_fst)).indicator hQ
  have hQfin : (μS.prod (volume : Measure ℝ)) {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1} < ∞ := by
    rw [Measure.prod_apply hQ]
    have : ∀ x : E, (volume : Measure ℝ) (Prod.mk x ⁻¹' {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1}) =
        ENNReal.ofReal (β x - α x) := fun x ↦ by
      have : Prod.mk x ⁻¹' {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1} = Ioo (α x) (β x) := by
        ext t; simp
      rw [this, Real.volume_Ioo]
    simp_rw [this]
    exact hfin
  have hΦint : Integrable (Function.uncurry Φ) (μS.prod (volume : Measure ℝ)) := by
    refine Integrable.mono' (g := fun q ↦ (C * ‖v‖) *
      {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1}.indicator (fun _ ↦ (1 : ℝ)) q) ?_
      hΦm.aestronglyMeasurable ?_
    · exact ((integrable_indicator_iff hQ).2 (integrableOn_const hQfin.ne)).const_mul _
    · refine ae_of_all _ fun q ↦ ?_
      rw [hΦq]
      by_cases hq : q ∈ {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1}
      · simp only [Set.indicator_of_mem hq, mul_one, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hb _) (hGcb _) (abs_nonneg _) hC
      · simp [Set.indicator_of_notMem hq]
  have hswap := integral_integral_swap hΦint
  have hinner : ∫ x, ∫ t, Φ x t ∂(volume : Measure ℝ) ∂μS =
      ∫ x in S, (∫ t in Ioo (α x) (β x), h t) * Gc x ∂μH[k] := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have : ∀ t, Φ x t = (Ioo (α x) (β x)).indicator (fun t ↦ h t * Gc x) t := fun t ↦ by
      by_cases ht : α x < t ∧ t < β x <;> simp [hΦ, Set.indicator, ht]
    simp_rw [this]
    rw [integral_indicator measurableSet_Ioo, integral_mul_const]
  have hae : ∀ᵐ t : ℝ, h t * lineDerivMeasure Ω (levelFun f t) v (Subtype.val ⁻¹' S) =
      c * ∫ x, Φ x t ∂μS := by
    filter_upwards [ae_memBV_levelFun hf hfi hV, hCα.ae_notMem (volume : Measure ℝ),
      hCβ.ae_notMem (volume : Measure ℝ)] with t hl h1 h2
    have hα0 : μH[k] (S ∩ {x | α x = t}) = 0 := by
      have : μS {x | α x = t} = 0 := by
        by_contra h; exact h1 (pos_iff_ne_zero.2 h)
      have hm' : MeasurableSet {x | α x = t} := hαm (measurableSet_singleton t)
      rwa [hμS, Measure.restrict_apply hm', inter_comm] at this
    have hβ0 : μH[k] (S ∩ {x | β x = t}) = 0 := by
      have : μS {x | β x = t} = 0 := by
        by_contra h; exact h2 (pos_iff_ne_zero.2 h)
      have hm' : MeasurableSet {x | β x = t} := hβm (measurableSet_singleton t)
      rwa [hμS, Measure.restrict_apply hm', inter_comm] at this
    rw [levelFun_slice_eq_jump hΩ hf hM hfi hV hp hTc hTd hTBV v hS hSJ hl hα0 hβ0]
    have hQt : MeasurableSet {x | α x < t ∧ t < β x} :=
      (measurableSet_lt hαm measurable_const).inter (measurableSet_lt measurable_const hβm)
    have hΦt : ∫ x, Φ x t ∂μS = h t * ∫ x in {x | α x < t ∧ t < β x} ∩ S, Gc x ∂μH[k] := by
      have : ∀ x, Φ x t = ({x | α x < t ∧ t < β x}).indicator (fun x ↦ h t * Gc x) x :=
        fun x ↦ rfl
      simp_rw [this]
      rw [hμS, setIntegral_indicator hQt, inter_comm, integral_const_mul]
    rw [hΦt]
    have hGG : ∫ x in {x | α x < t ∧ t < β x} ∩ S, G x ∂μH[k] =
        ∫ x in {x | α x < t ∧ t < β x} ∩ S, Gc x ∂μH[k] := by
      refine setIntegral_congr_ae (hQt.inter hS) ?_
      filter_upwards [hGcS] with x hx hxQS
      exact (hx hxQS.2).symm
    rw [hGG]; ring
  rw [integral_congr_ae hae, integral_const_mul, ← hswap, hinner]
  congr 1
  refine setIntegral_congr_ae hS ?_
  filter_upwards [hGcS] with x hx hxS
  rw [hx hxS]

end BV
