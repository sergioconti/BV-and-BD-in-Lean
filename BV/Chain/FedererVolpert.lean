/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.JumpNormals
import BV.Chain.Volpert
import BV.Fine.InfiniteLimits
import BV.Chain.JumpLimits

/-!
# The Federer–Vol'pert theorem for unbounded `BV` functions

Let `f ∈ BV(Ω)`, not necessarily bounded, on any open set `Ω`. Then `μH[n-1]`-a.e. point of `S_f` is
a jump point, with one-sided limits `f⁺`, `f⁻` and normal the polar density of `Df`.

The bounded case is applied to `arctan ∘ f`. Three things have to be added.
* `f⁺` and `f⁻` are finite (`MemBV.ae_arctan_limits_mem_Ioo`), as in the boxing inequality.
* Off `S*_f`, `|Df|` has `(n-1)`-density zero, so that the weak limit is one in `L¹`.
* On `{-k < f⁻ ≤ f⁺ < k} ⊆ S*_f` the same holds for `f - T_k f`, which has approximate limit `0`.

## Main declarations

* `MemBV.ae_isApproxJump`: at `μH[n-1]`-a.e. `x ∈ S_f`, `(f⁺, f⁻, ν_f)` is the jump triple of `f`.
* `MemBV.hausdorff_approxDiscSet_diff_jumpSet`: `μH[n-1](S_f ∖ J_f) = 0`.
* `MemBV.exists_rectifiable_approxDiscSet`: `S_f` is countably `(n-1)`-rectifiable.
* `MemBV.ae_polarExt_eq_or_eq_neg`: `ν_f = ± ν_g` a.e. on `S_f ∩ S_g`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- The interval `(-π/2, π/2)`. -/
local notation "Iπ" => Ioo (-(Real.pi / 2)) (Real.pi / 2)

/-- A property that holds `μH`-a.e. on each `Ω ∩ B_k(0)` holds a.e. on `Ω`. -/
theorem ae_of_forall_ballInter {μ : Measure E} {P : E → Prop}
    (h : ∀ k, ∀ᵐ x ∂μ, x ∈ (ballInter Ω k : Set E) → P x) :
    ∀ᵐ x ∂μ, x ∈ (Ω : Set E) → P x := by
  filter_upwards [ae_all_iff.2 h] with x hx hxΩ
  rw [← iUnion_ballInter (Ω := Ω)] at hxΩ
  obtain ⟨k, hk⟩ := mem_iUnion.1 hxΩ
  exact hx k hk

theorem setOf_arctan_lt (f : E → ℝ) (t : ℝ) :
    {y | Real.arctan t < (Real.arctan ∘ f) y} = {y | t < f y} := by
  ext y; exact Real.arctan_lt_arctan_iff

/-- The points with `(n-1)`-density of `|Df|` larger than `1 / (j + 1)` in a `|Df|`-null set are
`μH[n-1]`-null. -/
theorem hausdorff_densSet_inter_eq_zero (f : E → ℝ) (j : ℕ) {B : Set E}
    (h : varPush Ω f (densSet Ω f j ∩ B) = 0) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (densSet Ω f j ∩ B) = 0 := by
  have hv := HausdorffDensity.hausdorffMeasure_mul_le_vitali (varPush Ω f) (Module.finrank ℝ E - 1)
    (densSet Ω f j ∩ B) ((j : ℝ≥0∞) + 1)⁻¹ fun x hx ↦ hx.1
  rw [h, mul_zero] at hv
  exact (mul_eq_zero.1 (le_antisymm hv bot_le)).resolve_left
    (ENNReal.inv_ne_zero.2 (by finiteness))

variable {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
include hf hfBV hp

/-! ### Finiteness of `f⁺` and `f⁻` -/

/-- **`-∞ < f⁻ ≤ f⁺ < ∞` at `μH[n-1]`-a.e. point of `Ω`.** -/
theorem MemBV.ae_arctan_limits_mem_Ioo :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) →
      apLiminf (Real.arctan ∘ f) x ∈ Iπ ∧ apLimsup (Real.arctan ∘ f) x ∈ Iπ := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  refine ae_of_forall_ballInter fun k ↦ ?_
  have hk := hfBV.mono (ballInter_le (Ω := Ω) k)
  obtain ⟨T, hTc, hTd, hTBV⟩ :=
    exists_countable_dense_good_levels (isBounded_ballInter (Ω := Ω) k) hf hk.1 hk.2.ne
  have hM := abs_arctan_le f
  have hN := hausdorff_levelNull hf hTc hTBV hp
  have hup := hausdorff_upperLimit_eq_top hf hk hp (θ := 1 / 4) (by norm_num) (by norm_num)
  have hlo := hausdorff_upperLimit_eq_top hf.neg hk.neg hp (θ := 1 / 4) (by norm_num) (by norm_num)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN, measure_eq_zero_iff_ae_notMem.1 hup,
    measure_eq_zero_iff_ae_notMem.1 hlo] with x h1 h2 h3 hx
  have tri := tri_of_not_mem_levelNull hx h1
  have hhalf : ∀ t ∈ T, x ∈ reducedBoundary (ballInter Ω k) ({y | t < f y}.indicator fun _ ↦ 1) →
      HasDensity (1 / 2) {y | t < f y} x := fun t ht h ↦
    hasDensity_half_of_mem_reducedBoundary (measurableSet_lt measurable_const hf) (hTBV t ht) h hp
  have hmono : ∀ {A B : Set E} {r : ℝ}, A ⊆ B → 0 < r → volRatio A x r ≤ volRatio B x r :=
    fun {A B r} hAB hr ↦ by
      rw [← volRatio_eq_closedBall, ← volRatio_eq_closedBall]
      exact ratioD_mono (goodFam_closedBall x) hAB hr
  obtain ⟨b1, b2, b3⟩ := apLiminf_mem_Icc hM x
  have hpi := Real.pi_pos
  -- `f⁺ < ∞`
  have hlt : apLimsup (Real.arctan ∘ f) x < Real.pi / 2 := by
    refine lt_of_le_of_ne b3 fun heq ↦ h2 ⟨hx, fun t ↦ ?_⟩
    obtain ⟨s, hsT, hs⟩ := hTd.exists_gt t
    have hs0 : ¬ HasDensity 0 {y | s < f y} x := fun h ↦ by
      rw [← setOf_arctan_lt] at h
      have h4 : apLimsup (Real.arctan ∘ f) x ≤ Real.arctan s :=
        csInf_le (levelBeta_bounds (x := x) hM dense_univ).2 ⟨mem_univ _, h⟩
      linarith [Real.arctan_lt_pi_div_two s]
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 / 4 ≤ volRatio {y | s < f y} x r := by
      rcases tri s hsT with h | h | h
      · exact (hhalf s hsT h).eventually (Ici_mem_nhds (by norm_num))
      · exact h.eventually (Ici_mem_nhds (by norm_num))
      · exact absurd h hs0
    refine Eventually.frequently ?_
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
    exact hr.trans (hmono (fun y hy ↦ lt_trans hs hy) hr0)
  -- `f⁻ > -∞`
  have hgt : -(Real.pi / 2) < apLiminf (Real.arctan ∘ f) x := by
    refine lt_of_le_of_ne b1 fun heq ↦ h3 ⟨hx, fun t ↦ ?_⟩
    obtain ⟨s, hsT, hs⟩ := hTd.exists_lt (-t)
    have hs1 : ¬ HasDensity 1 {y | s < f y} x := fun h ↦ by
      rw [← setOf_arctan_lt] at h
      have h4 : Real.arctan s ≤ apLiminf (Real.arctan ∘ f) x :=
        le_csSup (levelAlpha_bounds (x := x) hM dense_univ).2 ⟨mem_univ _, h⟩
      linarith [Real.neg_pi_div_two_lt_arctan s]
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), volRatio {y | s < f y} x r ≤ 3 / 4 := by
      rcases tri s hsT with h | h | h
      · exact (hhalf s hsT h).eventually (Iic_mem_nhds (by norm_num))
      · exact absurd h hs1
      · exact h.eventually (Iic_mem_nhds (by norm_num))
    refine Eventually.frequently ?_
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
    have hc := ratioD_compl (goodFam_closedBall x) (S := {y | s < f y})
      (measurableSet_lt measurable_const hf) hr0
    rw [volRatio_eq_closedBall, volRatio_eq_closedBall] at hc
    have hsub : {y | s < f y}ᶜ ⊆ {y | t < (-f) y} := fun y hy ↦ by
      have hy' : f y ≤ s := not_lt.1 hy
      change t < -f y
      linarith
    have := hmono hsub hr0
    linarith
  exact ⟨⟨hgt, b2.trans_lt hlt⟩, hgt.trans_le b2, hlt⟩

/-! ### Points outside of the jump set -/

/-- **`μH[n-1](S_f ∖ S*_f) = 0`.** -/
theorem MemBV.hausdorff_approxDiscSet_diff_weakDiscSet :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → x ∈ approxDiscSet f →
      x ∈ weakDiscSet f := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hΘ : ∀ j, μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (densSet Ω f j ∩ (weakDiscSet f)ᶜ) = 0 :=
    fun j ↦ hausdorff_densSet_inter_eq_zero f j (hfBV.varPush_densSet_diff hf hp j)
  filter_upwards [ae_all_iff.2 fun j ↦ measure_eq_zero_iff_ae_notMem.1 (hΘ j),
    hfBV.ae_arctan_limits_mem_Ioo hf hp] with x h1 h2 hxΩ hxS
  by_contra hxw
  exact hxS ⟨_, hasApproxLimit_of_weak hf hfBV.1 hxΩ
    (hfBV.tendsto_oscillation hxΩ fun j hj ↦ h1 j ⟨hj, hxw⟩) (h2 hxΩ).1
    (hasApproxLimit_apLiminf (Real.measurable_arctan.comp hf) (abs_arctan_le f) hxw)⟩

/-! ### Jump points -/

/-- A property that holds `|Df|`-a.e. holds `μH[n-1]`-a.e. on `S*_f`. -/
theorem MemBV.ae_weakDiscSet_of_ae_varPush {P : E → Prop} (h : ∀ᵐ x ∂(varPush Ω f), P x) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → x ∈ weakDiscSet f → P x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set C := (Ω : Set E) ∩ weakDiscSet f with hC
  have hCm : MeasurableSet C := Ω.isOpen.measurableSet.inter (measurableSet_weakDiscSet hf)
  have hdens := hfBV.varPush_restrict_weakDiscSet hf hp hCm subset_rfl
  have hc0 : ENNReal.ofReal (gaussGreenConst E) ≠ 0 :=
    (ENNReal.ofReal_pos.2 gaussGreenConst_pos).ne'
  have hm : Measurable fun x ↦ ((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0∞) :=
    ((measurable_apLimsup hf).sub (measurable_apLiminf hf)).real_toNNReal.coe_nnreal_ennreal
  have hpos : ∀ᵐ x ∂(ENNReal.ofReal (gaussGreenConst E) •
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict C),
      ((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0∞) ≠ 0 := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [hfBV.ae_weakDiscSet_limits_mem hf hp hCm subset_rfl,
      ae_restrict_mem hCm]
      with x h1 h2
    have h3 := Real.strictMonoOn_tan h1.1 h1.2 ((mem_weakDiscSet_iff hf).1 h2.2)
    rw [← apLimsup_eq_tan, ← apLiminf_eq_tan] at h3
    simpa using h3
  have hac := (Measure.absolutelyContinuous_smul hc0).trans
    (withDensity_absolutelyContinuous' hm.aemeasurable hpos)
  rw [← hdens] at hac
  have h1 := (ae_restrict_iff' hCm).1 (hac.ae_le (ae_restrict_of_ae h))
  filter_upwards [h1] with x hx hxΩ hxw using hx ⟨hxΩ, hxw⟩

/-- The polar density on `S*_f` does not depend on the domain, and it is that of `arctan ∘ f`. -/
theorem MemBV.ae_polarExt_eq_arctan (k : ℕ) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (ballInter Ω k : Set E) →
      x ∈ weakDiscSet f → polarExt Ω f x = polarExt (ballInter Ω k) (Real.arctan ∘ f) x := by
  have hb := isBounded_ballInter (Ω := Ω) k
  have hle := ballInter_le (Ω := Ω) k
  have hk := hfBV.mono hle
  have h1 := hk.ae_weakDiscSet_of_ae_varPush hf hp (hfBV.polarExt_of_le hle)
  have h2 : ∀ᵐ x ∂(varPush (ballInter Ω k) f),
      polarExt (ballInter Ω k) f x = polarExt (ballInter Ω k) (Real.arctan ∘ f) x := by
    refine measurableEmbedding_val.ae_map_iff.2 ?_
    filter_upwards [(hk.totalVariation_eq_arctan hb hf hp).2] with x hx
    rw [polarExt_coe, polarExt_coe, hx]
  filter_upwards [h1, hk.ae_weakDiscSet_of_ae_varPush hf hp h2] with x h3 h4 hx hxw
  rw [← h3 hx hxw, h4 hx hxw]

/-- The difference `f - T_k f` has approximate limit `0` at `μH[n-1]`-a.e. point of `S*_f` with
`-k < f⁻ ≤ f⁺ < k`. -/
theorem MemBV.ae_hasApproxLimit_sub_trunc (k : ℕ) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → x ∈ weakDiscSet f →
      -Real.arctan k < apLiminf (Real.arctan ∘ f) x →
      apLimsup (Real.arctan ∘ f) x < Real.arctan k →
      HasApproxLimit (f - trunc k ∘ f) x 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hM := abs_arctan_le f
  set g := f - trunc k ∘ f with hg
  have hgm : Measurable g := hf.sub ((lipschitzWith_trunc _).continuous.measurable.comp hf)
  have hgBV : MemBV Ω g := hfBV.sub
    (MemBV.comp_lipschitz (lipschitzWith_trunc _) (trunc_zero k.cast_nonneg) hf hfBV)
  have hα := measurable_apLiminf (Real.measurable_arctan.comp hf)
  have hβ := measurable_apLimsup (Real.measurable_arctan.comp hf)
  set B : Set E := (Ω : Set E) ∩ weakDiscSet f ∩
    ({x | -Real.arctan k < apLiminf (Real.arctan ∘ f) x} ∩
      {x | apLimsup (Real.arctan ∘ f) x < Real.arctan k}) with hB
  have hBm : MeasurableSet B :=
    (Ω.isOpen.measurableSet.inter (measurableSet_weakDiscSet hf)).inter
      ((measurableSet_lt measurable_const hα).inter (measurableSet_lt hβ measurable_const))
  -- the weak limit of `g` is `0`
  have hweak : ∀ x ∈ B, HasApproxLimit (Real.arctan ∘ g) x 0 := fun x hx ↦ by
    refine tendsto_setAverage_abs_of_density (goodFam_closedBall x)
      (Real.measurable_arctan.comp hgm) (abs_arctan_le g) 0 fun ε hε ↦ ?_
    obtain ⟨s, ⟨-, hs⟩, hsk⟩ :=
      exists_lt_of_csInf_lt (levelBeta_bounds (x := x) hM dense_univ).1 hx.2.2
    obtain ⟨t, ⟨-, ht⟩, htk⟩ :=
      exists_lt_of_lt_csSup (levelAlpha_bounds (x := x) hM dense_univ).1 hx.2.1
    have h1 := hasDensity_iff_ratioD.1 hs
    have h2 := tendsto_ratioD_compl (goodFam_closedBall x)
      (measurableSet_lt measurable_const (Real.measurable_arctan.comp hf))
      (hasDensity_iff_ratioD.1 ht)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun r ↦ ratioD_nonneg _ r) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine (ratioD_mono (goodFam_closedBall x) (fun y hy ↦ ?_) hr).trans
      (ratioD_union_le (goodFam_closedBall x) _ _ hr)
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hy1 : Real.arctan (f y) ≤ s := not_lt.1 hcon.1
    have hy2 : t < Real.arctan (f y) := not_not.1 hcon.2
    have hy3 : f y < k := Real.arctan_lt_arctan_iff.1 (hy1.trans_lt hsk)
    have hy4 : -(k : ℝ) < f y := by
      rw [← Real.arctan_lt_arctan_iff, Real.arctan_neg]; exact htk.trans hy2
    have hgy : g y = 0 := by
      rw [hg, Pi.sub_apply, Function.comp_apply, trunc_of_abs_le (abs_le.2 ⟨hy4.le, hy3.le⟩),
        sub_self]
    have hy' : ε < |(Real.arctan ∘ g) y - 0| := hy
    rw [Function.comp_apply, hgy, Real.arctan_zero, sub_zero, abs_zero] at hy'
    exact absurd hy' (not_lt.2 hε.le)
  -- `|Dg|` does not charge `B`
  have hBw : ∀ x ∈ B, x ∉ weakDiscSet g := fun x hx h ↦ h ⟨0, hweak x hx⟩
  have hBg : varPush Ω g B = 0 := by
    have h := hgBV.varPush_diff_weakDiscSet_eq_zero hgm hp hBm
      (hfBV.sigmaFinite_restrict_weakDiscSet hf hp hBm fun x hx ↦ hx.1)
    rwa [(sdiff_eq_left.2 (disjoint_left.2 hBw) : B \ weakDiscSet g = B)] at h
  have hΘ : ∀ j, μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (densSet Ω g j ∩ B) = 0 := fun j ↦
    hausdorff_densSet_inter_eq_zero g j (measure_mono_null inter_subset_right hBg)
  filter_upwards [ae_all_iff.2 fun j ↦ measure_eq_zero_iff_ae_notMem.1 (hΘ j)] with x h1 hxΩ hxw
    ha hb
  have hxB : x ∈ B := ⟨⟨hxΩ, hxw⟩, ha, hb⟩
  have h := hasApproxLimit_of_weak hgm hgBV.1 hxΩ
    (hgBV.tendsto_oscillation hxΩ fun j hj ↦ h1 j ⟨hj, hxB⟩) (a := 0)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (hweak x hxB)
  rwa [Real.tan_zero] at h

/-- **The Federer–Vol'pert theorem**: at `μH[n-1]`-a.e. point of `S_f`, `f` has a jump, with the
one-sided limits `f⁺`, `f⁻` and the normal `ν_f`, the polar density of `Df`. -/
theorem MemBV.ae_isApproxJump :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → x ∈ approxDiscSet f →
      IsApproxJump f x (apLimsup f x) (apLiminf f x) (polarExt Ω f x) ∧
        apLiminf f x < apLimsup f x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hgm := Real.measurable_arctan.comp hf
  have hM := abs_arctan_le f
  refine ae_of_forall_ballInter fun m ↦ ?_
  have hb := isBounded_ballInter (Ω := Ω) m
  have hle := ballInter_le (Ω := Ω) m
  have hm := hfBV.mono hle
  have hgBV := memBV_arctan_comp hb hf hm hp
  filter_upwards [hfBV.hausdorff_approxDiscSet_diff_weakDiscSet hf hp,
    hfBV.ae_arctan_limits_mem_Ioo hf hp, hfBV.ae_polarExt_eq_arctan hf hp m,
    hgBV.ae_halfLimits_of_bounded hb hgm hM hp,
    ae_all_iff.2 fun k ↦ hfBV.ae_hasApproxLimit_sub_trunc hf hp k] with x h1 h2 h3 h4 h5 hxm hxS
  have hxΩ : x ∈ (Ω : Set E) := hle hxm
  have hxw := h1 hxΩ hxS
  obtain ⟨hα, hβ⟩ := h2 hxΩ
  obtain ⟨hn, hp1, hp2⟩ := h4 hxm hxw
  rw [← h3 hxm hxw] at hn hp1 hp2
  have hlt : apLiminf f x < apLimsup f x := by
    rw [apLiminf_eq_tan, apLimsup_eq_tan]
    exact Real.strictMonoOn_tan hα hβ ((mem_weakDiscSet_iff hf).1 hxw)
  have hν := ne_zero_of_norm_eq_one hn
  -- a large truncation
  obtain ⟨k, hk⟩ := exists_nat_gt (max |apLiminf f x| |apLimsup f x|)
  have hk1 := abs_lt.1 ((le_max_left _ _).trans_lt hk)
  have hk2 := abs_lt.1 ((le_max_right _ _).trans_lt hk)
  have ha : Real.arctan (apLiminf f x) = apLiminf (Real.arctan ∘ f) x := by
    rw [apLiminf_eq_tan, Real.arctan_tan hα.1 hα.2]
  have hb' : Real.arctan (apLimsup f x) = apLimsup (Real.arctan ∘ f) x := by
    rw [apLimsup_eq_tan, Real.arctan_tan hβ.1 hβ.2]
  have hg0 := h5 k hxΩ hxw
    (by rw [← ha, ← Real.arctan_neg]; exact Real.arctan_lt_arctan_iff.2 hk1.1)
    (by rw [← hb']; exact Real.arctan_lt_arctan_iff.2 hk2.2)
  -- `f = T_k f + (f - T_k f)`
  have hTm : Measurable (trunc k ∘ f) := (lipschitzWith_trunc _).continuous.measurable.comp hf
  have hgint : IntegrableNear (Real.arctan ∘ f) x := integrableNear_of_mem hgBV.1 hxm
  have hTint : IntegrableNear (trunc k ∘ f) x := integrableNear_of_mem
    (MemBV.comp_lipschitz (lipschitzWith_trunc _) (trunc_zero k.cast_nonneg) hf hfBV).1 hxΩ
  have hfint : IntegrableNear f x := integrableNear_of_mem hfBV.1 hxΩ
  have hdint : IntegrableNear (f - trunc k ∘ f) x := by
    filter_upwards [hfint, hTint] with r h6 h7 using h6.sub h7
  obtain ⟨L, hL⟩ := exists_lipschitzWith_tanTrunc k
  have hcomp : tanTrunc k ∘ (Real.arctan ∘ f) = trunc k ∘ f := by
    funext y; exact tanTrunc_arctan k (f y)
  have hlim : ∀ {μ : E →L[ℝ] ℝ} {c : ℝ}, μ ≠ 0 → |c| < k →
      HasApproxLimitHalf (Real.arctan ∘ f) x μ (Real.arctan c) → HasApproxLimitHalfVec f x μ c := by
    intro μ c hμ hc h
    have h6 := HasApproxLimitHalfVec.comp_lipschitz hgint (hasApproxLimitHalfVec_iff.2 h) hL
    rw [hcomp, tanTrunc_arctan, trunc_of_abs_le hc.le] at h6
    have h7 : HasApproxLimitHalfVec (f - trunc k ∘ f) x μ 0 :=
      HasApproxLimitVec.half hdint hg0 hμ
    have h8 := h6.add hTint hdint h7
    rwa [add_zero, add_sub_cancel] at h8
  exact ⟨⟨hn, hlt.ne', hlim hν (abs_lt.2 hk2) (by rwa [hb']),
    hlim (neg_ne_zero.2 hν) (abs_lt.2 hk1) (by rwa [ha])⟩, hlt⟩

/-- **`μH[n-1](S_f ∖ J_f) = 0`**, for every `f ∈ BV(Ω)`. -/
theorem MemBV.hausdorff_approxDiscSet_diff_jumpSet :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (((Ω : Set E) ∩ approxDiscSet f) \ jumpSet f) = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (hfBV.ae_isApproxJump hf hp))
  exact fun h ↦ hx.2 (jumpSetVec_subset_jumpSet f ⟨_, _, _, (h hx.1.1 hx.1.2).1⟩)

/-- **`S_f` is countably `(n-1)`-rectifiable**, for every `f ∈ BV(Ω)`. -/
theorem MemBV.exists_rectifiable_approxDiscSet :
    ∃ R : Set E, IsCountablyRectifiable R ∧
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (((Ω : Set E) ∩ approxDiscSet f) \ R) = 0 := by
  have hgBV : MemBV Ω (Real.arctan ∘ f) :=
    MemBV.comp_lipschitz lipschitzWith_arctan Real.arctan_zero hf hfBV
  obtain ⟨R, hR, hR1, -⟩ := federerVolpert_bounded' (Real.measurable_arctan.comp hf)
    (abs_arctan_le f) hgBV.1 hgBV.2.ne hp
  refine ⟨R, hR, measure_mono_null (fun x hx ↦ ?_) (measure_union_null hR1
    (ae_iff.1 (hfBV.hausdorff_approxDiscSet_diff_weakDiscSet hf hp)))⟩
  by_cases hxw : x ∈ weakDiscSet f
  · exact Or.inl ⟨⟨hx.1.1, hxw⟩, hx.2⟩
  · exact Or.inr fun h ↦ hxw (h hx.1.1 hx.1.2)

/-- **The normals of two `BV` functions agree up to the sign** at `μH[n-1]`-a.e. `x ∈ S_f ∩ S_g`. -/
theorem MemBV.ae_polarExt_eq_or_eq_neg {g : E → ℝ} (hg : Measurable g) (hgBV : MemBV Ω g) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → x ∈ approxDiscSet f →
      x ∈ approxDiscSet g →
      polarExt Ω f x = polarExt Ω g x ∨ polarExt Ω f x = -polarExt Ω g x := by
  refine ae_of_forall_ballInter fun m ↦ ?_
  have hb := isBounded_ballInter (Ω := Ω) m
  have hle := ballInter_le (Ω := Ω) m
  filter_upwards [hfBV.hausdorff_approxDiscSet_diff_weakDiscSet hf hp,
    hgBV.hausdorff_approxDiscSet_diff_weakDiscSet hg hp, hfBV.ae_polarExt_eq_arctan hf hp m,
    hgBV.ae_polarExt_eq_arctan hg hp m,
    (memBV_arctan_comp hb hf (hfBV.mono hle) hp).ae_polarExt_eq_or_eq_neg_of_bounded hb
      (Real.measurable_arctan.comp hf) (abs_arctan_le f) hp (Real.measurable_arctan.comp hg)
      (abs_arctan_le g) (memBV_arctan_comp hb hg (hgBV.mono hle) hp)]
    with x h1 h2 h3 h4 h5 hx hxf hxg
  have hxf' := h1 (hle hx) hxf
  have hxg' := h2 (hle hx) hxg
  rw [h3 hx hxf', h4 hx hxg']
  exact h5 hx hxf' hxg'

/-- `μH[n-1]` is `σ`-finite on `S_f`. -/
theorem MemBV.sigmaFinite_restrict_approxDiscSet :
    SigmaFinite (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict
      ((Ω : Set E) ∩ approxDiscSet f)) := by
  have h : ((Ω : Set E) ∩ approxDiscSet f : Set E) =ᵐ[μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]]
      ((Ω : Set E) ∩ weakDiscSet f) := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_)
        (ae_iff.1 (hfBV.hausdorff_approxDiscSet_diff_weakDiscSet hf hp))
      exact fun h ↦ hx.2 ⟨hx.1.1, h hx.1.1 hx.1.2⟩
    · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
      exact hx.2 ⟨hx.1.1, weakDiscSet_subset hfBV.1 hx.1⟩
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  rw [Measure.restrict_congr_set h]
  exact hfBV.sigmaFinite_restrict_weakDiscSet hf hp
    (Ω.isOpen.measurableSet.inter (measurableSet_weakDiscSet hf)) subset_rfl

/-- `(f⁺ - f⁻) ν_f` is `μH[n-1]`-integrable on `S_f`. -/
theorem MemBV.integrableOn_jump :
    IntegrableOn (fun x ↦ (apLimsup f x - apLiminf f x) • polarExt Ω f x)
      ((Ω : Set E) ∩ approxDiscSet f) μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set C := (Ω : Set E) ∩ weakDiscSet f with hC
  have hCm : MeasurableSet C := Ω.isOpen.measurableSet.inter (measurableSet_weakDiscSet hf)
  have hSC : IntegrableOn (fun x ↦ (apLimsup f x - apLiminf f x) • polarExt Ω f x) C
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
    have hdens := hfBV.varPush_restrict_weakDiscSet hf hp hCm subset_rfl
    have hm := (measurable_apLimsup hf).sub (measurable_apLiminf hf)
    have hfin : ∫⁻ x in C, ((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0∞)
        ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] ≠ ∞ := by
      have h1 := congrArg (fun m : Measure E ↦ m univ) hdens
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_smul_measure, smul_eq_mul] at h1
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 gaussGreenConst_pos).ne'] at h1
      exact measure_ne_top _ _ h1
    refine ⟨(hm.smul hfBV.measurable_polarExt).aestronglyMeasurable, ?_⟩
    refine (lintegral_mono_ae ?_).trans_lt hfin.lt_top
    filter_upwards [ae_restrict_of_ae (hfBV.ae_isApproxJump hf hp), ae_restrict_mem hCm]
      with x h1 h2
    obtain ⟨hJ, hlt⟩ := h1 h2.1 (weakDiscSet_subset hfBV.1 h2)
    rw [← ofReal_norm, norm_smul, hJ.1, mul_one, Real.norm_of_nonneg (sub_nonneg.2 hlt.le)]
    exact le_rfl
  refine (hSC.union (t := ((Ω : Set E) ∩ approxDiscSet f) \ C) ?_).mono_set fun x hx ↦ ?_
  · have h0 : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (((Ω : Set E) ∩ approxDiscSet f) \ C) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (ae_iff.1 (hfBV.hausdorff_approxDiscSet_diff_weakDiscSet hf hp))
      exact fun h ↦ hx.2 ⟨hx.1.1, h hx.1.1 hx.1.2⟩
    rw [IntegrableOn, Measure.restrict_eq_zero.2 h0]
    exact integrable_zero_measure
  · by_cases hxC : x ∈ C
    · exact Or.inl hxC
    · exact Or.inr ⟨hx, hxC⟩

end BV
