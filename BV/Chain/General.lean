/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.ArctanLimits

/-!
# The chain rule for unbounded functions and domains

The superposition formula `D(φ ∘ f) = dslope φ f⁻ f⁺ · Df` holds for every `f ∈ BV(Ω)` and every
open `Ω`. For unbounded `f` one applies the bounded case to `g = arctan ∘ f` and the Lipschitz
functions `φ ∘ trunc k ∘ tan`. By Fatou's lemma (with `φ = id`) `|Dg|` does not charge the jumps
reaching `±π/2`, and it does not charge `{g̃ = ±π/2}` by the one-dimensional Lusin property.

## Main declarations

* `MemBV.ae_arctan_limits_mem`: `|D(arctan ∘ f)|`-a.e. the limits of `arctan ∘ f` are not `±π/2`.
* `MemBV.totalVariation_eq_arctan`: `|Df| = q |D(arctan ∘ f)|`, with the same polar density.
* `lineDerivMeasure_comp_eq_dslope`: the superposition formula in general.
* `totalVariation_comp_eq_withDensity`: `|D(φ ∘ f)| = |dslope φ f⁻ f⁺| |Df|`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem lipschitzWith_arctan : LipschitzWith 1 Real.arctan := by
  refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.deriv_arctan, NNReal.coe_one, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg x])

theorem setIntegral_varPush (f : E → ℝ) (F : E → ℝ) (B : Set E) :
    ∫ x in B, F x ∂(varPush Ω f) = ∫ z in Subtype.val ⁻¹' B, F z ∂(totalVariation Ω f) := by
  rw [varPush, measurableEmbedding_val.setIntegral_map]

section BoundedDomain

variable (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Measurable f)
  (hfBV : MemBV Ω f) {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
include hΩ hf hfBV hp

theorem memBV_arctan_comp : MemBV Ω (Real.arctan ∘ f) :=
  MemBV.comp_lipschitz lipschitzWith_arctan Real.arctan_zero hf hfBV

theorem measurable_arctan_limits : Measurable (apLiminf (Real.arctan ∘ f)) ∧
    Measurable (apLimsup (Real.arctan ∘ f)) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  exact ⟨measurable_apLiminf (Real.measurable_arctan.comp hf),
    measurable_apLimsup (Real.measurable_arctan.comp hf)⟩

/-- The superposition formula for the truncations `φ ∘ trunc k ∘ f`, with respect to
`|D(arctan ∘ f)|`. -/
theorem lineDerivMeasure_comp_trunc_eq {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (h0 : φ 0 = 0) (k : ℕ) (v : E) {A : Set Ω} (hA : MeasurableSet A) :
    lineDerivMeasure Ω ((φ ∘ trunc k) ∘ f) v A =
      ∫ z in A, dslope (φ ∘ tanTrunc k) (apLiminf (Real.arctan ∘ f) z)
        (apLimsup (Real.arctan ∘ f) z) * polarDensity Ω (Real.arctan ∘ f) z v
        ∂(totalVariation Ω (Real.arctan ∘ f)) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_tanTrunc k
  obtain ⟨B, hB, rfl⟩ := hA
  have h : (φ ∘ trunc k) ∘ f = (φ ∘ tanTrunc k) ∘ (Real.arctan ∘ f) := by
    funext x; simp only [Function.comp, tanTrunc_arctan]
  rw [h, lineDerivMeasure_comp_eq_dslope_of_bounded hΩ (Real.measurable_arctan.comp hf)
    (abs_arctan_le f) (memBV_arctan_comp hΩ hf hfBV hp) hp (hφ.comp hL)
    (by rw [Function.comp_apply, tanTrunc_zero, h0]) v hB, setIntegral_varPush]
  simp only [polarExt_coe]

/-- The difference quotients of `trunc k ∘ tan` are bounded in `L¹(|D(arctan ∘ f)|)`. -/
theorem lintegral_dslope_tanTrunc_le (k : ℕ) :
    ∫⁻ z, ‖dslope (tanTrunc k) (apLiminf (Real.arctan ∘ f) (z : E))
      (apLimsup (Real.arctan ∘ f) (z : E))‖ₑ ∂(totalVariation Ω (Real.arctan ∘ f)) ≤
      totalVariation Ω f univ := by
  have hgBV := memBV_arctan_comp hΩ hf hfBV hp
  obtain ⟨hα, hβ⟩ := measurable_arctan_limits hΩ hf hfBV hp
  obtain ⟨L, hL⟩ := exists_lipschitzWith_tanTrunc k
  set q : Ω → ℝ := fun z ↦ dslope (tanTrunc k) (apLiminf (Real.arctan ∘ f) (z : E))
    (apLimsup (Real.arctan ∘ f) (z : E)) with hq
  have hqm : Measurable q := hL.continuous.measurable.dslope_comp
    (hα.comp measurable_subtype_coe) (hβ.comp measurable_subtype_coe)
  obtain ⟨hνm, hν1, -⟩ := hgBV.polarDensity_spec
  have hηi : Integrable (fun z ↦ q z • polarDensity Ω (Real.arctan ∘ f) z)
      (totalVariation Ω (Real.arctan ∘ f)) := by
    refine Integrable.mono' (integrable_const (L : ℝ)) (hqm.smul hνm).aestronglyMeasurable ?_
    filter_upwards [hν1] with z hz
    rw [norm_smul, hz, mul_one]
    exact hL.abs_dslope_le _ _
  have h1 := totalVariation_eq_withDensity (u := (id ∘ trunc k) ∘ f) hηi fun v A hA ↦ by
    rw [lineDerivMeasure_comp_trunc_eq hΩ hf hfBV hp LipschitzWith.id rfl k v hA]
    rfl
  have h2 := totalVariation_comp_lipschitz_le (Ω := Ω) (lipschitzWith_trunc k)
    (trunc_zero k.cast_nonneg) hf hfBV
  have h3 := h2 univ
  rw [show trunc k ∘ f = (id ∘ trunc k) ∘ f from rfl, h1, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h3
  simp only [ENNReal.coe_one, one_smul] at h3
  refine le_trans (le_of_eq ?_) h3
  refine lintegral_congr_ae ?_
  filter_upwards [hν1] with z hz
  rw [← ofReal_norm, ← ofReal_norm, norm_smul, hz, mul_one]

/-- **`|D(arctan ∘ f)|`-a.e. the approximate limits of `arctan ∘ f` lie in `(-π/2, π/2)`.** -/
theorem MemBV.ae_arctan_limits_mem : ∀ᵐ x ∂(varPush Ω (Real.arctan ∘ f)),
    apLiminf (Real.arctan ∘ f) x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      apLimsup (Real.arctan ∘ f) x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hgBV := memBV_arctan_comp hΩ hf hfBV hp
  have hg := Real.measurable_arctan.comp hf
  have hM := abs_arctan_le f
  obtain ⟨hα, hβ⟩ := measurable_arctan_limits hΩ hf hfBV hp
  -- jumps
  have hJ : ∀ᵐ x ∂(varPush Ω (Real.arctan ∘ f)), ¬ (apLiminf (Real.arctan ∘ f) x <
      apLimsup (Real.arctan ∘ f) x ∧ (apLiminf (Real.arctan ∘ f) x = -(Real.pi / 2) ∨
        apLimsup (Real.arctan ∘ f) x = Real.pi / 2)) := by
    refine measurableEmbedding_val.ae_map_iff.2 ?_
    set Q : ℕ → Ω → ℝ≥0∞ := fun k z ↦ ‖dslope (tanTrunc k) (apLiminf (Real.arctan ∘ f) (z : E))
      (apLimsup (Real.arctan ∘ f) (z : E))‖ₑ with hQ
    have hQm : ∀ k, Measurable (Q k) := fun k ↦ by
      obtain ⟨L, hL⟩ := exists_lipschitzWith_tanTrunc k
      exact (hL.continuous.measurable.dslope_comp (hα.comp measurable_subtype_coe)
        (hβ.comp measurable_subtype_coe)).eNorm
    have hfat : ∫⁻ z, liminf (fun k ↦ Q k z) atTop ∂(totalVariation Ω (Real.arctan ∘ f)) ≠ ∞ := by
      refine ne_top_of_le_ne_top (measure_ne_top (totalVariation Ω f) univ)
        ((lintegral_liminf_le hQm).trans ?_)
      exact liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨k, hk⟩ := hb.exists
        exact hk.trans (lintegral_dslope_tanTrunc_le hΩ hf hfBV hp k)
    filter_upwards [ae_lt_top (Measurable.liminf hQm) hfat] with z hz hc
    obtain ⟨h1, h2, h3⟩ := apLiminf_mem_Icc hM (z : E)
    have ht := tendsto_dslope_tanTrunc_atTop hc.1 h1 h3 hc.2
    have ht' : Tendsto (fun k ↦ Q k z) atTop (𝓝 ∞) := by
      have := ENNReal.tendsto_ofReal_atTop.comp ht
      refine this.congr fun k ↦ ?_
      simp only [hQ, Function.comp_apply]
      rw [Real.eNorm_of_nonneg
        (dslope_nonneg_of_monotone (tanTrunc_mono k) _ _)]
    rw [ht'.liminf_eq] at hz
    exact lt_irrefl _ hz
  -- diffuse part
  have hN : volume ({-(Real.pi / 2), Real.pi / 2} : Set ℝ) = 0 :=
    (Set.toFinite _).measure_zero _
  have hD : ∀ᵐ x ∂(varPush Ω (Real.arctan ∘ f)), ¬ (apLiminf (Real.arctan ∘ f) x ∈
      ({-(Real.pi / 2), Real.pi / 2} : Set ℝ) ∧ x ∉ approxDiscSet (Real.arctan ∘ f)) := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_)
      (varPush_preimage_diff_approxDiscSet_eq_zero hΩ hg hM hgBV hp hN)
    exact not_not.1 hx
  filter_upwards [hJ, hD] with x hx1 hx2
  obtain ⟨h1, h2, h3⟩ := apLiminf_mem_Icc hM x
  have hmem := mem_approxDiscSet_iff_apLiminf_lt hg hM (x := x)
  rcases lt_or_eq_of_le h2 with hlt | heq
  · have ha : -(Real.pi / 2) ≠ apLiminf (Real.arctan ∘ f) x := fun h ↦ hx1 ⟨hlt, Or.inl h.symm⟩
    have hb : apLimsup (Real.arctan ∘ f) x ≠ Real.pi / 2 := fun h ↦ hx1 ⟨hlt, Or.inr h⟩
    have ha' := lt_of_le_of_ne h1 ha
    have hb' := lt_of_le_of_ne h3 hb
    exact ⟨⟨ha', hlt.trans hb'⟩, ⟨ha'.trans hlt, hb'⟩⟩
  · have hnS : x ∉ approxDiscSet (Real.arctan ∘ f) := fun h ↦ (hmem.1 h).ne heq
    have ha : -(Real.pi / 2) ≠ apLiminf (Real.arctan ∘ f) x := fun h ↦
      hx2 ⟨Or.inl h.symm, hnS⟩
    have hb : apLiminf (Real.arctan ∘ f) x ≠ Real.pi / 2 := fun h ↦ hx2 ⟨Or.inr h, hnS⟩
    have := (⟨lt_of_le_of_ne h1 ha, lt_of_le_of_ne (heq ▸ h3) hb⟩ :
      apLiminf (Real.arctan ∘ f) x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    exact ⟨this, heq ▸ this⟩

/-- The density `q = dslope tan g⁻ g⁺` of `|Df|` with respect to `|Dg|`, `g = arctan ∘ f`. -/
def arctanDensity (f : E → ℝ) (x : E) : ℝ :=
  dslope Real.tan (apLiminf (Real.arctan ∘ f) x) (apLimsup (Real.arctan ∘ f) x)

theorem measurable_arctanDensity : Measurable (arctanDensity f) := by
  obtain ⟨hα, hβ⟩ := measurable_arctan_limits hΩ hf hfBV hp
  exact measurable_tan.dslope_comp hα hβ

theorem integrable_arctanDensity :
    Integrable (fun z : Ω ↦ arctanDensity f z) (totalVariation Ω (Real.arctan ∘ f)) := by
  obtain ⟨hα, hβ⟩ := measurable_arctan_limits hΩ hf hfBV hp
  have hqm := (measurable_arctanDensity hΩ hf hfBV hp).comp
    (measurable_subtype_coe (p := fun x ↦ x ∈ (Ω : Set E)))
  refine ⟨hqm.aestronglyMeasurable, ?_⟩
  have hae := measurableEmbedding_val.ae_map_iff.1 (hfBV.ae_arctan_limits_mem hΩ hf hp)
  refine lt_of_le_of_lt ?_ (measure_lt_top (totalVariation Ω f) univ)
  have h := lintegral_liminf_le (μ := totalVariation Ω (Real.arctan ∘ f)) (u := atTop)
    (f := fun (k : ℕ) (z : Ω) ↦ ‖dslope (tanTrunc k) (apLiminf (Real.arctan ∘ f) (z : E))
      (apLimsup (Real.arctan ∘ f) (z : E))‖ₑ) fun k ↦ by
      obtain ⟨L, hL⟩ := exists_lipschitzWith_tanTrunc k
      exact (hL.continuous.measurable.dslope_comp (hα.comp measurable_subtype_coe)
        (hβ.comp measurable_subtype_coe)).eNorm
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h.trans (liminf_le_of_le
    (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨k, hk⟩ := hb.exists
      exact hk.trans (lintegral_dslope_tanTrunc_le hΩ hf hfBV hp k)))
  filter_upwards [hae] with z hz
  refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [eventually_dslope_comp_trunc id (Real.tan (apLiminf (Real.arctan ∘ f) (z : E)))
    (Real.tan (apLimsup (Real.arctan ∘ f) (z : E)))] with k hk
  have h1 := dslope_comp_tanTrunc id k hz.1 hz.2
  rw [hk, ← dslope_comp_tan id hz.1 hz.2] at h1
  simp only [Function.id_comp] at h1
  rw [h1]; rfl

/-- The superposition formula with respect to `|D(arctan ∘ f)|`. -/
theorem lineDerivMeasure_comp_eq_arctan {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (h0 : φ 0 = 0) (v : E) {A : Set Ω} (hA : MeasurableSet A) :
    lineDerivMeasure Ω (φ ∘ f) v A =
      ∫ z in A, arctanDensity f z * (dslope φ (apLiminf f z) (apLimsup f z) *
        polarDensity Ω (Real.arctan ∘ f) z v) ∂(totalVariation Ω (Real.arctan ∘ f)) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hgBV := memBV_arctan_comp hΩ hf hfBV hp
  obtain ⟨hα, hβ⟩ := measurable_arctan_limits hΩ hf hfBV hp
  obtain ⟨hνm, hν1, -⟩ := hgBV.polarDensity_spec
  have hae := measurableEmbedding_val.ae_map_iff.1 (hfBV.ae_arctan_limits_mem hΩ hf hp)
  refine tendsto_nhds_unique (tendsto_lineDerivMeasure_comp_trunc hφ h0 hf hfBV v hA) ?_
  simp_rw [fun k ↦ lineDerivMeasure_comp_trunc_eq hΩ hf hfBV hp hφ h0 k v hA]
  have hLk : ∀ k : ℕ, LipschitzWith K (φ ∘ trunc k) := fun k ↦ by
    simpa using hφ.comp (lipschitzWith_trunc k)
  have hνv : Measurable fun z : Ω ↦ polarDensity Ω (Real.arctan ∘ f) z v :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hνm
  refine tendsto_integral_of_dominated_convergence
    (fun z ↦ arctanDensity f z * (K * ‖v‖)) (fun k ↦ ?_)
    ((integrable_arctanDensity hΩ hf hfBV hp).integrableOn.mul_const _) (fun k ↦ ?_) ?_
  · obtain ⟨L, hL⟩ := exists_lipschitzWith_tanTrunc k
    exact (((hφ.comp hL).continuous.measurable.dslope_comp (hα.comp measurable_subtype_coe)
      (hβ.comp measurable_subtype_coe)).mul hνv).aestronglyMeasurable
  · filter_upwards [ae_restrict_of_ae hae, ae_restrict_of_ae hν1] with z hz hz1
    have hnn : 0 ≤ arctanDensity f (z : E) := dslope_tan_nonneg hz.1 hz.2
    rw [dslope_comp_tanTrunc φ k hz.1 hz.2, mul_comm (dslope (φ ∘ trunc k) _ _), mul_assoc,
      norm_mul, norm_mul, Real.norm_of_nonneg (dslope_tan_nonneg hz.1 hz.2)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ((hLk k).abs_dslope_le _ _) ?_ (norm_nonneg _)
      K.coe_nonneg) hnn
    simpa [hz1] using (polarDensity Ω (Real.arctan ∘ f) z).le_opNorm v
  · filter_upwards [ae_restrict_of_ae hae] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_dslope_comp_trunc φ
      (Real.tan (apLiminf (Real.arctan ∘ f) (z : E)))
      (Real.tan (apLimsup (Real.arctan ∘ f) (z : E)))] with k hk
    rw [dslope_comp_tanTrunc φ k hz.1 hz.2, hk, apLiminf_eq_tan f, apLimsup_eq_tan f, arctanDensity]
    ring

/-- **`|Df| = q |D(arctan ∘ f)|`**, and the two polar densities agree. -/
theorem MemBV.totalVariation_eq_arctan :
    totalVariation Ω f = (totalVariation Ω (Real.arctan ∘ f)).withDensity
        (fun z ↦ ((arctanDensity f (z : E)).toNNReal : ℝ≥0∞)) ∧
      polarDensity Ω f =ᵐ[totalVariation Ω f] polarDensity Ω (Real.arctan ∘ f) := by
  have hgBV := memBV_arctan_comp hΩ hf hfBV hp
  obtain ⟨hνm, hν1, -⟩ := hgBV.polarDensity_spec
  have hae := measurableEmbedding_val.ae_map_iff.1 (hfBV.ae_arctan_limits_mem hΩ hf hp)
  have hnn : ∀ᵐ z : Ω ∂(totalVariation Ω (Real.arctan ∘ f)),
      ((arctanDensity f (z : E)).toNNReal : ℝ) = arctanDensity f (z : E) := by
    filter_upwards [hae] with z hz
    exact Real.coe_toNNReal _ (dslope_tan_nonneg hz.1 hz.2)
  refine hfBV.polar_unique hνm hν1 ((measurable_arctanDensity hΩ hf hfBV hp).comp
    measurable_subtype_coe).real_toNNReal
    ((integrable_arctanDensity hΩ hf hfBV hp).congr (hnn.mono fun z hz ↦ hz.symm)) fun v A hA ↦ ?_
  have h := lineDerivMeasure_comp_eq_arctan hΩ hf hfBV hp LipschitzWith.id rfl v hA
  rw [Function.id_comp] at h
  rw [h]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hnn] with z hz
  have : dslope (id : ℝ → ℝ) (apLiminf f (z : E)) (apLimsup f (z : E)) = 1 := by
    rcases eq_or_ne (apLimsup f (z : E)) (apLiminf f (z : E)) with h | h
    · rw [h, dslope_same, deriv_id]
    · rw [dslope_of_ne _ h, slope_def_field, id, id, div_self (sub_ne_zero.2 h)]
  rw [this, one_mul]
  exact congrArg (· * _) hz.symm

/-- The superposition formula on bounded domains. -/
theorem lineDerivMeasure_comp_eq_dslope_of_isBounded {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (h0 : φ 0 = 0) (v : E) {B : Set E} (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ f) v (Subtype.val ⁻¹' B) =
      ∫ x in B, dslope φ (apLiminf f x) (apLimsup f x) * polarExt Ω f x v ∂(varPush Ω f) := by
  have hA : MeasurableSet (Subtype.val ⁻¹' B : Set Ω) := measurable_subtype_coe hB
  obtain ⟨h1, h2⟩ := hfBV.totalVariation_eq_arctan hΩ hf hp
  have hae := measurableEmbedding_val.ae_map_iff.1 (hfBV.ae_arctan_limits_mem hΩ hf hp)
  rw [lineDerivMeasure_comp_eq_arctan hΩ hf hfBV hp hφ h0 v hA, setIntegral_varPush]
  have h3 : ∫ z in Subtype.val ⁻¹' B, dslope φ (apLiminf f (z : E)) (apLimsup f (z : E)) *
      polarExt Ω f (z : E) v ∂(totalVariation Ω f) =
      ∫ z in Subtype.val ⁻¹' B, dslope φ (apLiminf f (z : E)) (apLimsup f (z : E)) *
        polarDensity Ω (Real.arctan ∘ f) z v ∂(totalVariation Ω f) := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h2] with z hz
    rw [polarExt_coe, hz]
  rw [h3, h1, setIntegral_withDensity_eq_setIntegral_smul
    (f := fun z : Ω ↦ (arctanDensity f (z : E)).toNNReal) ((measurable_arctanDensity hΩ hf hfBV hp
    ).comp measurable_subtype_coe).real_toNNReal _ hA]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hae] with z hz
  rw [NNReal.smul_def, smul_eq_mul]
  exact congrArg (· * _) (Real.coe_toNNReal _ (dslope_tan_nonneg hz.1 hz.2)).symm

end BoundedDomain

/-! ### Constants -/

/-- Constants have zero derivative. -/
theorem lineDerivMeasure_const (hΩ : volume (Ω : Set E) ≠ ∞) (c : ℝ) (v : E) :
    lineDerivMeasure Ω (fun _ ↦ c) v = 0 := by
  rw [(memBV_const_of_volume_ne_top hΩ c).lineDerivMeasure_eq_withDensityᵥ v (m := 0)
    (integrable_zero _ ℝ _) fun ψ ↦ ?_]
  · exact withDensityᵥ_zero
  · have h : ∫ y, lineDeriv ℝ ψ y v = 0 := by
      rw [← integral_lineDerivOp_testFunction ψ v]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [TestFunction.lineDerivOp_apply',
        ((ψ.contDiff.differentiable (by simp)) y).lineDeriv_eq_fderiv]
    rw [integral_const_mul, h]
    simp

/-- Adding a constant does not change the derivative, on domains of finite measure. -/
theorem MemBV.add_const {u : E → ℝ} (hu : MemBV Ω u) (hΩ : volume (Ω : Set E) ≠ ∞) (c : ℝ) :
    MemBV Ω (fun x ↦ u x + c) ∧
      ∀ v, lineDerivMeasure Ω (fun x ↦ u x + c) v = lineDerivMeasure Ω u v := by
  have hc := memBV_const_of_volume_ne_top hΩ c
  have h : MemBV Ω (fun x ↦ u x + c) := hu.add hc
  refine ⟨h, fun v ↦ ?_⟩
  have h1 := h.lineDerivMeasure_sub hc v
  rw [lineDerivMeasure_const hΩ, sub_zero] at h1
  rw [← h1]
  congr 1
  funext x; simp

/-! ### General domains -/

section General

variable {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {φ : ℝ → ℝ} {K : ℝ≥0}
  (hφ : LipschitzWith K φ)
include hf hfBV hp hφ

theorem integrable_dslope_mul_polarExt (v : E) :
    Integrable (fun x ↦ dslope φ (apLiminf f x) (apLimsup f x) * polarExt Ω f x v)
      (varPush Ω f) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  refine Integrable.mono' (integrable_const (K * ‖v‖))
    ((hφ.continuous.measurable.dslope_comp (measurable_apLiminf hf) (measurable_apLimsup hf)).mul
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp
        hfBV.measurable_polarExt)).aestronglyMeasurable ?_
  filter_upwards [hfBV.ae_norm_polarExt] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_mul (hφ.abs_dslope_le _ _) ?_ (norm_nonneg _) K.coe_nonneg
  simpa [hx] using (polarExt Ω f x).le_opNorm v

theorem lineDerivMeasure_comp_eq_dslope_of_zero (h0 : φ 0 = 0) (v : E) {B : Set E}
    (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ f) v (Subtype.val ⁻¹' B) =
      ∫ x in B, dslope φ (apLiminf f x) (apLimsup f x) * polarExt Ω f x v ∂(varPush Ω f) := by
  have hφf : MemBV Ω (φ ∘ f) := MemBV.comp_lipschitz hφ h0 hf hfBV
  set U : ℕ → Opens E := ballInter Ω with hU
  have hUΩ : ∀ k, U k ≤ Ω := ballInter_le
  have hUb : ∀ k, Bornology.IsBounded (U k : Set E) := isBounded_ballInter
  set C : ℕ → Set E := fun k ↦ B ∩ (U k : Set E) with hC
  have hCm : ∀ k, MeasurableSet (C k) := fun k ↦ hB.inter (U k).isOpen.measurableSet
  have hCmono : Monotone C := fun k l hkl ↦ inter_subset_inter_right _ (monotone_ballInter hkl)
  have hCU : ⋃ k, C k = B ∩ (Ω : Set E) := by rw [← inter_iUnion, hU, iUnion_ballInter]
  have hlim : ∀ {u : E → ℝ} {F : E → ℝ}, Integrable F (varPush Ω u) →
      Tendsto (fun k ↦ ∫ x in C k, F x ∂(varPush Ω u)) atTop (𝓝 (∫ x in B, F x ∂(varPush Ω u))) :=
    fun {u F} hF ↦ by
      have h := tendsto_setIntegral_of_monotone hCm hCmono (hF.integrableOn (s := ⋃ k, C k))
      rwa [hCU, show ∫ x in B ∩ (Ω : Set E), F x ∂(varPush Ω u) = ∫ x in B, F x ∂(varPush Ω u) from
        by rw [← Measure.restrict_restrict hB, varPush_restrict_self]] at h
  have hνi : Integrable (fun x ↦ polarExt Ω (φ ∘ f) x v) (varPush Ω (φ ∘ f)) := by
    refine Integrable.mono' (integrable_const ‖v‖)
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp
        hφf.measurable_polarExt).aestronglyMeasurable ?_
    filter_upwards [hφf.ae_norm_polarExt] with x hx
    simpa [hx] using (polarExt Ω (φ ∘ f) x).le_opNorm v
  rw [hφf.lineDerivMeasure_preimage v hB]
  refine tendsto_nhds_unique (hlim hνi) ?_
  refine (hlim (integrable_dslope_mul_polarExt hf hfBV hp hφ v)).congr fun k ↦ ?_
  rw [← hφf.lineDerivMeasure_preimage v (hCm k),
    ← hφf.lineDerivMeasure_of_le (hUΩ k) v (hCm k) inter_subset_right,
    lineDerivMeasure_comp_eq_dslope_of_isBounded (hUb k) hf (hfBV.mono (hUΩ k)) hp hφ h0 v (hCm k)]
  have h : (varPush (U k) f).restrict (C k) = (varPush Ω f).restrict (C k) := by
    rw [hfBV.varPush_of_le (hUΩ k), Measure.restrict_restrict_of_subset inter_subset_right]
  rw [← h]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hfBV.polarExt_of_le (hUΩ k)] with x hx
  rw [hx]

/-- Compositions with Lipschitz functions are in `BV(Ω)` if `φ 0 = 0` or `Ω` has finite measure. -/
theorem MemBV.comp_lipschitz' (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) : MemBV Ω (φ ∘ f) := by
  rcases h0 with h0 | h0
  · exact MemBV.comp_lipschitz hφ h0 hf hfBV
  · have h := ((MemBV.comp_lipschitz (φ := fun t ↦ φ t - φ 0) (K := K)
      (by simpa using hφ.sub (LipschitzWith.const (φ 0))) (sub_self _) hf hfBV).add_const h0
        (φ 0)).1
    simpa [Function.comp_def] using h

/-- **The chain rule as an averaged superposition**: for `f ∈ BV(Ω)` and `φ` Lipschitz,
`D_v(φ ∘ f)(B) = ∫_B dslope φ f⁻ f⁺ ν_f v d|Df|`. There is no boundedness assumption; the condition
`φ 0 = 0 ∨ |Ω| < ∞` is what is needed for `φ ∘ f ∈ L¹(Ω)`. -/
theorem lineDerivMeasure_comp_eq_dslope (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) (v : E)
    {B : Set E} (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ f) v (Subtype.val ⁻¹' B) =
      ∫ x in B, dslope φ (apLiminf f x) (apLimsup f x) * polarExt Ω f x v ∂(varPush Ω f) := by
  rcases h0 with h0 | h0
  · exact lineDerivMeasure_comp_eq_dslope_of_zero hf hfBV hp hφ h0 v hB
  · have hψ : LipschitzWith K (fun t ↦ φ t - φ 0) := by
      simpa using hφ.sub (LipschitzWith.const (φ 0))
    have h := ((MemBV.comp_lipschitz hψ (sub_self _) hf hfBV).add_const h0 (φ 0)).2 v
    have h1 : (fun x ↦ ((fun t ↦ φ t - φ 0) ∘ f) x + φ 0) = φ ∘ f := by
      funext x; simp [Function.comp]
    rw [h1] at h
    rw [h, lineDerivMeasure_comp_eq_dslope_of_zero hf hfBV hp hψ (sub_self _) v hB]
    congr 1
    funext x
    congr 1
    rcases eq_or_ne (apLimsup f x) (apLiminf f x) with h | h
    · rw [h, dslope_same, dslope_same, deriv_sub_const]
    · rw [dslope_of_ne _ h, dslope_of_ne _ h, slope_def_field, slope_def_field]
      ring

/-- **`|D(φ ∘ f)| = |dslope φ f⁻ f⁺| |Df|`.** -/
theorem totalVariation_comp_eq_withDensity (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) :
    totalVariation Ω (φ ∘ f) = (totalVariation Ω f).withDensity
      fun z ↦ ‖dslope φ (apLiminf f (z : E)) (apLimsup f (z : E))‖ₑ := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨hνm, hν1, -⟩ := hfBV.polarDensity_spec
  have hqm : Measurable fun z : Ω ↦ dslope φ (apLiminf f (z : E)) (apLimsup f (z : E)) :=
    hφ.continuous.measurable.dslope_comp ((measurable_apLiminf hf).comp measurable_subtype_coe)
      ((measurable_apLimsup hf).comp measurable_subtype_coe)
  have hηi : Integrable (fun z : Ω ↦ dslope φ (apLiminf f (z : E)) (apLimsup f (z : E)) •
      polarDensity Ω f z) (totalVariation Ω f) := by
    refine Integrable.mono' (integrable_const (K : ℝ)) (hqm.smul hνm).aestronglyMeasurable ?_
    filter_upwards [hν1] with z hz
    rw [norm_smul, hz, mul_one]
    exact hφ.abs_dslope_le _ _
  rw [totalVariation_eq_withDensity hηi fun v A hA ↦ ?_]
  · refine withDensity_congr_ae ?_
    filter_upwards [hν1] with z hz
    rw [← ofReal_norm, ← ofReal_norm, norm_smul, hz, mul_one]
  · obtain ⟨B, hB, rfl⟩ := hA
    rw [lineDerivMeasure_comp_eq_dslope hf hfBV hp hφ h0 v hB, setIntegral_varPush]
    simp only [polarExt_coe]
    rfl

theorem varPush_comp_absolutelyContinuous (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) :
    varPush Ω (φ ∘ f) ≪ varPush Ω f := by
  refine Measure.AbsolutelyContinuous.map ?_ measurable_subtype_coe
  rw [totalVariation_comp_eq_withDensity hf hfBV hp hφ h0]
  exact withDensity_absolutelyContinuous _ _

end General

end BV
