/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.General
import BV.Chain.ApproxLimit
import BV.ForMathlib.SigmaFinite

/-!
# The discontinuity set of an unbounded `BV` function

For unbounded `f` there are two notions of approximate discontinuity: `S_f = approxDiscSet f`
(no approximate limit in the `L¹` sense) and the weak one, `S*_f = weakDiscSet f = {f⁻ < f⁺}`,
defined through densities of level sets, or equivalently as `S_{arctan ∘ f}`. In `Ω` we have
`S*_f ⊆ S_f`, and the difference is `|Df|`-null: the points with `limsup |Df|(B_r)/r^{n-1} > 0` form
a `σ`-finite set, which is `|Df|`-null off `S*_f`; at the other points with a finite weak limit the
Poincaré inequality on balls gives the limit in `L¹`.

## Main declarations

* `weakDiscSet`, `mem_weakDiscSet_iff`.
* `MemBV.ae_arctan_limits_mem'`: `f⁻` and `f⁺` are finite `|Df|`-a.e.
* `MemBV.varPush_diff_weakDiscSet_eq_zero`: `|Df|(B ∖ S*_f) = 0` if `μH[n-1] ⌞ B` is `σ`-finite.
* `MemBV.varPush_preimage_diff_weakDiscSet_eq_zero`: `|Df|(f̃⁻¹(N) ∖ S*_f) = 0` if `|N| = 0`.
* `MemBV.varPush_restrict_weakDiscSet`: `|Df| ⌞ S*_f = c (f⁺ - f⁻) μH[n-1] ⌞ S*_f`.
* `weakDiscSet_subset`, `MemBV.varPush_approxDiscSet_diff`: comparison with `S_f`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- The weak approximate discontinuity set `S*_f = {f⁻ < f⁺}` (limits in `[-∞, ∞]`). -/
def weakDiscSet (f : E → ℝ) : Set E := approxDiscSet (Real.arctan ∘ f)

/-- The interval `(-π/2, π/2)`. -/
local notation "Iπ" => Ioo (-(Real.pi / 2)) (Real.pi / 2)

theorem mem_weakDiscSet_iff [Nontrivial E] {f : E → ℝ} (hf : Measurable f) {x : E} :
    x ∈ weakDiscSet f ↔ apLiminf (Real.arctan ∘ f) x < apLimsup (Real.arctan ∘ f) x :=
  mem_approxDiscSet_iff_apLiminf_lt (Real.measurable_arctan.comp hf) (abs_arctan_le f)

theorem measurableSet_weakDiscSet [Nontrivial E] {f : E → ℝ} (hf : Measurable f) :
    MeasurableSet (weakDiscSet f) :=
  measurableSet_approxDiscSet_of_bounded (Real.measurable_arctan.comp hf) (abs_arctan_le f)

/-- Off `S*_f` the two approximate limits agree. -/
theorem apLimsup_eq_apLiminf_of_notMem [Nontrivial E] {f : E → ℝ} (hf : Measurable f) {x : E}
    (hx : x ∉ weakDiscSet f) : apLimsup f x = apLiminf f x := by
  rw [apLimsup_eq_tan, apLiminf_eq_tan, le_antisymm
    (not_lt.1 fun h ↦ hx ((mem_weakDiscSet_iff hf).2 h))
    (apLiminf_mem_Icc (abs_arctan_le f) x).2.1]

/-! ### Transfer from `arctan ∘ f` -/

section Transfer

variable (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Measurable f)
  (hfBV : MemBV Ω f) {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
include hΩ hf hfBV hp

theorem varPush_eq_withDensity_arctan :
    varPush Ω f = (varPush Ω (Real.arctan ∘ f)).withDensity
      fun x ↦ ((arctanDensity f x).toNNReal : ℝ≥0∞) := by
  have hm : Measurable fun x ↦ ((arctanDensity f x).toNNReal : ℝ≥0∞) :=
    (measurable_arctanDensity hΩ hf hfBV hp).real_toNNReal.coe_nnreal_ennreal
  refine Measure.ext fun B hB ↦ ?_
  rw [withDensity_apply _ hB, varPush, varPush, Measure.map_apply measurable_subtype_coe hB,
    (hfBV.totalVariation_eq_arctan hΩ hf hp).1, withDensity_apply _ (measurable_subtype_coe hB),
    setLIntegral_map hB hm measurable_subtype_coe]

theorem varPush_absolutelyContinuous_arctan : varPush Ω f ≪ varPush Ω (Real.arctan ∘ f) := by
  rw [varPush_eq_withDensity_arctan hΩ hf hfBV hp]
  exact withDensity_absolutelyContinuous _ _

/-- The jump formula on bounded domains, with the finiteness of the limits `μH[n-1]`-a.e. -/
theorem varPush_restrict_weakDiscSet_of_isBounded {C : Set E} (hC : MeasurableSet C)
    (hCS : C ⊆ (Ω : Set E) ∩ weakDiscSet f) :
    ((varPush Ω f).restrict C =
      (ENNReal.ofReal (gaussGreenConst E) •
        μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict C).withDensity
        fun x ↦ ((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0∞)) ∧
    ∀ᵐ x ∂(μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict C),
      apLiminf (Real.arctan ∘ f) x ∈ Iπ ∧ apLimsup (Real.arctan ∘ f) x ∈ Iπ := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hgBV := memBV_arctan_comp hΩ hf hfBV hp
  have hg := Real.measurable_arctan.comp hf
  have hα := measurable_apLiminf hg
  have hβ := measurable_apLimsup hg
  have h := varPush_restrict_jump_eq_withDensity hΩ hg (abs_arctan_le f) hgBV hp hC hCS
  set c := ENNReal.ofReal (gaussGreenConst E)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 gaussGreenConst_pos).ne'
  set ν := μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict C
  have hdm : Measurable fun x ↦ ((apLimsup (Real.arctan ∘ f) x -
      apLiminf (Real.arctan ∘ f) x).toNNReal : ℝ≥0∞) :=
    (hβ.sub hα).real_toNNReal.coe_nnreal_ennreal
  have hqm : Measurable fun x ↦ ((arctanDensity f x).toNNReal : ℝ≥0∞) :=
    (measurable_arctanDensity hΩ hf hfBV hp).real_toNNReal.coe_nnreal_ennreal
  have hae0 : ∀ᵐ x ∂(c • ν), apLiminf (Real.arctan ∘ f) x ∈ Iπ ∧
      apLimsup (Real.arctan ∘ f) x ∈ Iπ := by
    have h1 := ae_restrict_of_ae (s := C) (hfBV.ae_arctan_limits_mem hΩ hf hp)
    rw [h, ae_withDensity_iff hdm] at h1
    have h2 : ∀ᵐ x ∂(c • ν), x ∈ C :=
      (Measure.smul_absolutelyContinuous).ae_le (ae_restrict_mem hC)
    filter_upwards [h1, h2] with x hx hxC
    refine hx ?_
    have := (mem_weakDiscSet_iff hf).1 (hCS hxC).2
    simpa using this
  have hae : ∀ᵐ x ∂ν, apLiminf (Real.arctan ∘ f) x ∈ Iπ ∧
      apLimsup (Real.arctan ∘ f) x ∈ Iπ := (Measure.ae_ennreal_smul_measure_iff hc0).1 hae0
  refine ⟨?_, hae⟩
  rw [varPush_eq_withDensity_arctan hΩ hf hfBV hp, restrict_withDensity hC, h,
    ← withDensity_mul _ hdm hqm]
  refine withDensity_congr_ae ?_
  filter_upwards [hae0] with x hx
  have hle := (apLiminf_mem_Icc (abs_arctan_le f) x).2.1
  have h1 := sub_smul_dslope Real.tan (apLiminf (Real.arctan ∘ f) x)
    (apLimsup (Real.arctan ∘ f) x)
  rw [smul_eq_mul, ← apLiminf_eq_tan, ← apLimsup_eq_tan] at h1
  rw [Pi.mul_apply, ← ENNReal.coe_mul, ← Real.toNNReal_mul (sub_nonneg.2 hle), arctanDensity, h1]

end Transfer

/-! ### General domains -/

section General

variable {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
include hf hfBV hp

/-- **`f⁻` and `f⁺` are finite `|Df|`-a.e.** -/
theorem MemBV.ae_arctan_limits_mem' : ∀ᵐ x ∂(varPush Ω f),
    apLiminf (Real.arctan ∘ f) x ∈ Iπ ∧ apLimsup (Real.arctan ∘ f) x ∈ Iπ := by
  refine ae_iff.2 (hfBV.varPush_eq_zero_of_ballInter fun k ↦ ?_)
  have hk := hfBV.mono (ballInter_le (Ω := Ω) k)
  exact varPush_absolutelyContinuous_arctan (isBounded_ballInter k) hf hk hp
    (ae_iff.1 (hk.ae_arctan_limits_mem (isBounded_ballInter k) hf hp))

/-- **`|Df|` does not charge `σ`-finite sets off `S*_f`.** -/
theorem MemBV.varPush_diff_weakDiscSet_eq_zero {B : Set E} (hB : MeasurableSet B)
    (hσ : SigmaFinite (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict B)) :
    varPush Ω f (B \ weakDiscSet f) = 0 := by
  refine hfBV.varPush_eq_zero_of_ballInter fun k ↦ ?_
  have hk := hfBV.mono (ballInter_le (Ω := Ω) k)
  exact varPush_absolutelyContinuous_arctan (isBounded_ballInter k) hf hk hp
    (varPush_diff_approxDiscSet_eq_zero (isBounded_ballInter k) (Real.measurable_arctan.comp hf)
      (abs_arctan_le f) (memBV_arctan_comp (isBounded_ballInter k) hf hk hp) hp hB hσ)

/-- **`|Df|(f̃⁻¹(N) ∖ S*_f) = 0`** for every Lebesgue-null `N ⊆ ℝ`. -/
theorem MemBV.varPush_preimage_diff_weakDiscSet_eq_zero {N : Set ℝ} (hN : volume N = 0) :
    varPush Ω f (apLiminf f ⁻¹' N \ weakDiscSet f) = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  refine hfBV.varPush_eq_zero_of_ballInter fun k ↦ ?_
  have hb := isBounded_ballInter (Ω := Ω) k
  have hk := hfBV.mono (ballInter_le (Ω := Ω) k)
  refine varPush_absolutelyContinuous_arctan hb hf hk hp ?_
  have h1 := varPush_preimage_diff_approxDiscSet_eq_zero hb (Real.measurable_arctan.comp hf)
    (abs_arctan_le f) (memBV_arctan_comp hb hf hk hp) hp
    (lipschitzWith_arctan.volume_image_eq_zero hN)
  have h2 := ae_iff.1 (hk.ae_arctan_limits_mem hb hf hp)
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h1 h2)
  by_cases h : apLiminf (Real.arctan ∘ f) x ∈ Iπ ∧ apLimsup (Real.arctan ∘ f) x ∈ Iπ
  · refine Or.inl ⟨⟨apLiminf f x, hx.1, ?_⟩, hx.2⟩
    rw [apLiminf_eq_tan, Real.arctan_tan h.1.1 h.1.2]
  · exact Or.inr h

/-- **`|Df| ⌞ S*_f = c (f⁺ - f⁻) μH[n-1] ⌞ S*_f`**, on a Borel `C ⊆ Ω ∩ S*_f`. -/
theorem MemBV.varPush_restrict_weakDiscSet {C : Set E} (hC : MeasurableSet C)
    (hCS : C ⊆ (Ω : Set E) ∩ weakDiscSet f) :
    (varPush Ω f).restrict C =
      (ENNReal.ofReal (gaussGreenConst E) •
        μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict C).withDensity
        fun x ↦ ((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0∞) := by
  set ρ := (ENNReal.ofReal (gaussGreenConst E) •
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]).withDensity
      fun x ↦ ((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0∞) with hρ
  have hρC : ∀ {D : Set E}, MeasurableSet D → ρ.restrict D = (ENNReal.ofReal (gaussGreenConst E) •
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict D).withDensity
        fun x ↦ ((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0∞) := fun {D} hD ↦ by
    rw [hρ, restrict_withDensity hD, Measure.restrict_smul]
  rw [← hρC hC]
  have hCU : ⋃ k, C ∩ (ballInter Ω k : Set E) = C := by
    rw [← inter_iUnion, iUnion_ballInter]
    exact inter_eq_left.2 fun x hx ↦ (hCS hx).1
  rw [← hCU]
  refine Measure.restrict_iUnion_congr.2 fun k ↦ ?_
  have hCk : MeasurableSet (C ∩ (ballInter Ω k : Set E)) :=
    hC.inter (ballInter Ω k).isOpen.measurableSet
  have h := (varPush_restrict_weakDiscSet_of_isBounded (isBounded_ballInter k) hf
    (hfBV.mono (ballInter_le (Ω := Ω) k)) hp hCk fun x hx ↦ ⟨hx.2, (hCS hx.1).2⟩).1
  rw [hρC hCk, ← h, hfBV.varPush_of_le (ballInter_le k),
    Measure.restrict_restrict_of_subset inter_subset_right]

/-- `f⁻` and `f⁺` are finite `μH[n-1]`-a.e. on `Ω ∩ S*_f`. -/
theorem MemBV.ae_weakDiscSet_limits_mem {C : Set E} (hC : MeasurableSet C)
    (hCS : C ⊆ (Ω : Set E) ∩ weakDiscSet f) :
    ∀ᵐ x ∂(μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict C),
      apLiminf (Real.arctan ∘ f) x ∈ Iπ ∧ apLimsup (Real.arctan ∘ f) x ∈ Iπ := by
  have hCU : ⋃ k, C ∩ (ballInter Ω k : Set E) = C := by
    rw [← inter_iUnion, iUnion_ballInter]
    exact inter_eq_left.2 fun x hx ↦ (hCS hx).1
  rw [← hCU, ae_restrict_iUnion_iff]
  exact fun k ↦ (varPush_restrict_weakDiscSet_of_isBounded (isBounded_ballInter k) hf
    (hfBV.mono (ballInter_le (Ω := Ω) k)) hp (hC.inter (ballInter Ω k).isOpen.measurableSet)
    fun x hx ↦ ⟨hx.2, (hCS hx.1).2⟩).2

/-- `μH[n-1] ⌞ S*_f` is `σ`-finite in `Ω`. -/
theorem MemBV.sigmaFinite_restrict_weakDiscSet {C : Set E} (hC : MeasurableSet C)
    (hCS : C ⊆ (Ω : Set E) ∩ weakDiscSet f) :
    SigmaFinite (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict C) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hc0 : ENNReal.ofReal (gaussGreenConst E) ≠ 0 :=
    (ENNReal.ofReal_pos.2 gaussGreenConst_pos).ne'
  set ν := μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict C with hν
  have hdm : Measurable fun x ↦ ((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0∞) :=
    ((measurable_apLimsup hf).sub (measurable_apLiminf hf)).real_toNNReal.coe_nnreal_ennreal
  set h : E → ℝ≥0∞ := fun x ↦ ((apLimsup f x - apLiminf f x).toNNReal : ℝ≥0∞) with hh
  have hjump := hfBV.varPush_restrict_weakDiscSet hf hp hC hCS
  have hpos : ∀ᵐ x ∂ν, h x ≠ 0 := by
    filter_upwards [hfBV.ae_weakDiscSet_limits_mem hf hp hC hCS, ae_restrict_mem hC] with x hx hxC
    have hlt := (mem_weakDiscSet_iff hf).1 (hCS hxC).2
    have := Real.strictMonoOn_tan hx.1 hx.2 hlt
    rw [← apLiminf_eq_tan, ← apLimsup_eq_tan] at this
    simpa [hh] using this
  have hfin : ∫⁻ x, h x ∂ν ≠ ∞ := by
    have h1 : ((varPush Ω f).restrict C) univ < ∞ := measure_lt_top _ _
    rw [hjump, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_smul_measure, smul_eq_mul] at h1
    intro htop
    rw [htop, ENNReal.mul_top hc0] at h1
    exact lt_irrefl _ h1
  exact sigmaFinite_of_lintegral_ne_top hdm hfin hpos

end General

/-! ### Comparison with `S_f` -/

theorem indicator_arctan_comp (f : E → ℝ) :
    Real.arctan ∘ (Ω : Set E).indicator f = (Ω : Set E).indicator (Real.arctan ∘ f) := by
  funext x
  by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]

/-- In `Ω`, `S*_f ⊆ S_f`. -/
theorem weakDiscSet_subset {f : E → ℝ} (hfi : IntegrableOn f Ω) :
    (Ω : Set E) ∩ weakDiscSet f ⊆ approxDiscSet f := by
  rintro x ⟨hxΩ, hx⟩ ⟨z, hz⟩
  refine hx ⟨Real.arctan z, ?_⟩
  have hloc : LocallyIntegrable ((Ω : Set E).indicator f) :=
    ((integrable_indicator_iff Ω.isOpen.measurableSet).2 hfi).locallyIntegrable
  have h := ((hasApproxLimit_indicator_iff f hxΩ).2 hz).comp_lipschitz hloc lipschitzWith_arctan
  rwa [indicator_arctan_comp, hasApproxLimit_indicator_iff _ hxΩ] at h

/-- The points of positive upper `(n-1)`-density of `|Df|`, at level `1 / (j + 1)`. -/
def densSet (Ω : Opens E) (f : E → ℝ) (j : ℕ) : Set E :=
  {x | ∃ᶠ r in 𝓝[>] (0 : ℝ), ((j : ℝ≥0∞) + 1)⁻¹ * ENNReal.ofReal (2 * r) ^
    (Module.finrank ℝ E - 1) ≤ varPush Ω f (closedBall x r)}

theorem hausdorffMeasure_densSet_lt_top (f : E → ℝ) (j : ℕ) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (densSet Ω f j) < ∞ := by
  have h := HausdorffDensity.hausdorffMeasure_mul_le_vitali (varPush Ω f) (Module.finrank ℝ E - 1)
    (densSet Ω f j) ((j : ℝ≥0∞) + 1)⁻¹ fun x hx ↦ hx
  have h1 : ((j : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  rw [htop, ENNReal.mul_top h1, top_le_iff] at h
  exact (ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)).ne h

/-- Where `|Df|` has `(n-1)`-density zero, the mean oscillation on balls tends to `0`. -/
theorem MemBV.tendsto_oscillation [Nontrivial E] {f : E → ℝ} (hfBV : MemBV Ω f) {x : E}
    (hxΩ : x ∈ (Ω : Set E)) (hx : ∀ j, x ∉ densSet Ω f j) :
    Tendsto (fun r ↦ ballAvg f x (⨍ z in ball x r, f z) r) (𝓝[>] 0) (𝓝 0) := by
  set n := Module.finrank ℝ E with hn
  have hn1 : 1 ≤ n := Module.finrank_pos
  set ω := volume.real (ball (0 : E) 1) with hω
  have hω0 : 0 < ω := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun r ↦ ha.trans_le (ballAvg_nonneg _ _), fun a ha ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (4 ^ n / ω / a)
  have hj1 : 4 ^ n / ω / ((j : ℝ) + 1) < a := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ ha] at hj
    nlinarith
  filter_upwards [Ioo_mem_nhdsGT hε, not_frequently.1 (hx j)] with r hr hrd
  have hr0 : 0 < r := hr.1
  refine lt_of_le_of_lt ?_ hj1
  have hball : ball x r ⊆ (Ω : Set E) := (ball_subset_ball hr.2.le).trans hεΩ
  have hP := hfBV.integral_abs_sub_setAverage_ball_le x hr0 hball
  have hV : (totalVariation Ω f (Subtype.val ⁻¹' ball x r)).toReal ≤
      ((j : ℝ) + 1)⁻¹ * (2 * r) ^ (n - 1) := by
    have h1 : totalVariation Ω f (Subtype.val ⁻¹' ball x r) ≤
        ((j : ℝ≥0∞) + 1)⁻¹ * ENNReal.ofReal (2 * r) ^ (n - 1) := by
      rw [← Measure.map_apply measurable_subtype_coe measurableSet_ball]
      exact (measure_mono ball_subset_closedBall).trans (not_le.1 hrd).le
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simp))
      (by finiteness)) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_inv, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_natCast, ENNReal.toReal_one] at h2
  have hcb : closedBall x r =ᵐ[volume] ball x r := by
    refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]⟩
    rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume x r
  rw [ballAvg, setAverage_congr hcb, setAverage_eq, smul_eq_mul]
  have hvol : volume.real (ball x r) = r ^ n * ω := by
    rw [measureReal_def, Measure.addHaar_ball volume x hr0.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← hn, hω, measureReal_def]
  have hrn : r * r ^ (n - 1) = r ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn1]
  have h4 : (2 : ℝ) ^ (n + 1) * 2 ^ (n - 1) = 4 ^ n := by
    rw [← pow_add, show n + 1 + (n - 1) = 2 * n by omega, pow_mul]; norm_num
  rw [hvol]
  calc (r ^ n * ω)⁻¹ * ∫ y in ball x r, |f y - ⨍ z in ball x r, f z|
      ≤ (r ^ n * ω)⁻¹ * (2 ^ (n + 1) * r * (((j : ℝ) + 1)⁻¹ * (2 * r) ^ (n - 1))) := by
        refine mul_le_mul_of_nonneg_left (hP.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hV (by positivity)
    _ = (r ^ n * ω)⁻¹ * ((2 ^ (n + 1) * 2 ^ (n - 1)) * (r * r ^ (n - 1)) * ((j : ℝ) + 1)⁻¹) := by
        rw [mul_pow]; ring
    _ = 4 ^ n / ω / ((j : ℝ) + 1) := by
        rw [hrn, h4]
        have : r ^ n ≠ 0 := (pow_pos hr0 n).ne'
        field_simp

/-- If the mean oscillation tends to `0`, a finite weak limit is a limit in `L¹`. -/
theorem hasApproxLimit_of_weak {f : E → ℝ} (hf : Measurable f) (hfi : IntegrableOn f Ω) {x : E}
    (hxΩ : x ∈ (Ω : Set E))
    (hosc : Tendsto (fun r ↦ ballAvg f x (⨍ z in ball x r, f z) r) (𝓝[>] 0) (𝓝 0)) {a : ℝ}
    (ha : a ∈ Iπ) (hg : HasApproxLimit (Real.arctan ∘ f) x a) :
    HasApproxLimit f x (Real.tan a) := by
  set F := (Ω : Set E).indicator f with hF
  have hloc : LocallyIntegrable F :=
    ((integrable_indicator_iff Ω.isOpen.measurableSet).2 hfi).locallyIntegrable
  have hgloc : LocallyIntegrable (Real.arctan ∘ f) := fun x ↦
    ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
      Measure.integrableOn_of_bounded (M := Real.pi / 2) measure_closedBall_lt_top.ne
        (Real.measurable_arctan.comp hf).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by simpa using abs_arctan_le f y)⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
  have hsm : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ closedBall x r ⊆ (Ω : Set E) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    exact ⟨hr.1, (closedBall_subset_ball hr.2).trans hεΩ⟩
  set m : ℝ → ℝ := fun r ↦ ⨍ z in ball x r, f z with hm
  have h1 : Tendsto (fun r ↦ Real.arctan (m r)) (𝓝[>] 0) (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      (by simpa using hosc.add (hasApproxLimit_iff.1 hg))
    filter_upwards [hsm] with r ⟨hr, hrΩ⟩
    rw [Real.dist_eq]
    refine (abs_sub_le_ballAvg_add hgloc hr _ _).trans (add_le_add ?_ le_rfl)
    refine setAverage_mono' (integrableOn_abs_sub hgloc _ r)
      ((hfi.mono_set hrΩ).sub (integrableOn_const measure_closedBall_lt_top.ne)).abs fun y ↦ ?_
    simpa [Real.dist_eq] using lipschitzWith_arctan.dist_le_mul (f y) (m r)
  have h2 : Tendsto m (𝓝[>] 0) (𝓝 (Real.tan a)) := by
    have hc : ContinuousAt Real.tan a := Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo ha).ne'
    refine (hc.tendsto.comp h1).congr fun r ↦ ?_
    exact Real.tan_arctan _
  rw [← hasApproxLimit_indicator_iff f hxΩ, hasApproxLimit_iff]
  have h3 : Tendsto (fun r ↦ |m r - Real.tan a|) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.1 h2
  refine squeeze_zero' (Eventually.of_forall fun r ↦ ballAvg_nonneg _ _) ?_
    (by simpa using hosc.add h3)
  filter_upwards [hsm] with r ⟨hr, hrΩ⟩
  refine (ballAvg_le_add hloc hr _ (m r)).trans (add_le_add (le_of_eq ?_) le_rfl)
  exact setAverage_congr_fun measurableSet_closedBall (ae_of_all _ fun y hy ↦ by
    rw [hF, Set.indicator_of_mem (hrΩ hy)])

/-- `|Df|` does not charge the points of positive `(n-1)`-density off `S*_f`. -/
theorem MemBV.varPush_densSet_diff {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) (j : ℕ) :
    varPush Ω f (densSet Ω f j \ weakDiscSet f) = 0 := by
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hfin : IsFiniteMeasure ((μH[k] : Measure E).restrict
      (toMeasurable μH[k] (densSet Ω f j))) :=
    ⟨by rw [Measure.restrict_apply_univ, measure_toMeasurable]
        exact hausdorffMeasure_densSet_lt_top f j⟩
  exact measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable μH[k] _))
    (hfBV.varPush_diff_weakDiscSet_eq_zero hf hp (measurableSet_toMeasurable _ _) inferInstance)

/-- **`|Df|(S_f ∖ S*_f) = 0`.** -/
theorem MemBV.varPush_approxDiscSet_diff {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    varPush Ω f (approxDiscSet f \ weakDiscSet f) = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hΘ := hfBV.varPush_densSet_diff hf hp
  have hfinite := ae_iff.1 (hfBV.ae_arctan_limits_mem' hf hp)
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (measure_iUnion_null hΘ)
    (measure_union_null hfinite (varPush_compl f)))
  by_cases hxΩ : x ∈ (Ω : Set E)
  swap; · exact Or.inr (Or.inr hxΩ)
  by_cases hxf : apLiminf (Real.arctan ∘ f) x ∈ Iπ ∧ apLimsup (Real.arctan ∘ f) x ∈ Iπ
  swap; · exact Or.inr (Or.inl hxf)
  refine Or.inl (by_contra fun hΘx ↦ hx.1 ⟨_, hasApproxLimit_of_weak hf hfBV.1 hxΩ
    (hfBV.tendsto_oscillation hxΩ fun j hj ↦ hΘx (mem_iUnion.2 ⟨j, hj, hx.2⟩)) hxf.1
    (hasApproxLimit_apLiminf (Real.measurable_arctan.comp hf) (abs_arctan_le f) hx.2)⟩)

end BV
