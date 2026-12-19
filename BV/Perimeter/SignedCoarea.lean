/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Perimeter.Coarea
import BV.Decomposition.PolarPairing

/-!
# The signed (vector) coarea formula

For `f ∈ BV(Ω)` measurable and every Borel `A ⊆ Ω`, `v ∈ E`:
`D_v f (A) = ∫ D_v (1_{f>t} - 1_{t<0}) (A) dt`, with `t ↦ D_v (levelFun f t)(A)` a.e. measurable.

## Main declarations

* `lineDerivMeasure_eq_integral_levelFun`: the signed coarea formula.
* `aemeasurable_lineDerivMeasure_levelFun`, `integrable_lineDerivMeasure_levelFun`: the slices are
  a.e. measurable and integrable.
* `pairS`: the pairing of a signed measure with a function.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- `|D_v g (A)| ≤ ‖v‖ |Dg|(A)`. -/
theorem abs_lineDerivMeasure_le (g : E → ℝ) (v : E) {A : Set Ω} (hA : MeasurableSet A) :
    |lineDerivMeasure Ω g v A| ≤ ‖v‖ * (totalVariation Ω g).real A := by
  rw [SignedMeasure.apply_eq_posPart_sub_negPart _ hA]
  have h := posPart_add_negPart_real_le (Ω := Ω) g v A
  have h1 : 0 ≤ (lineDerivMeasure Ω g v).toJordanDecomposition.posPart.real A := measureReal_nonneg
  have h2 : 0 ≤ (lineDerivMeasure Ω g v).toJordanDecomposition.negPart.real A := measureReal_nonneg
  rw [abs_le]; constructor <;> linarith

/-- The slice total variations are integrable. -/
theorem integrable_totalVariation_levelFun {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) {A : Set Ω} (hA : MeasurableSet A) :
    Integrable (fun t : ℝ ↦ (totalVariation Ω (levelFun f t) A).toReal) := by
  refine integrable_toReal_of_lintegral_ne_top
    (aemeasurable_totalVariation_levelFun hf hfi hV hA) ?_
  rw [← totalVariation_eq_lintegral_levelFun hf hfi hV hA]
  exact measure_ne_top _ _

/-- The slice values are integrable. -/
theorem integrable_lineDerivMeasure_levelFun_of_aemeasurable {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) (v : E) {A : Set Ω} (hA : MeasurableSet A)
    (hm : AEMeasurable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v A)) :
    Integrable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v A) := by
  refine Integrable.mono' ((integrable_totalVariation_levelFun hf hfi hV hA).const_mul ‖v‖)
    hm.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_lineDerivMeasure_le _ v hA

/-- Layer-cake identity for the pairing with a test function of zero integral. -/
theorem integral_mul_eq_integral_levelFun {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (d : 𝓓(Ω, ℝ)) :
    ∫ x, f x * d x = ∫ t : ℝ, ∫ x, levelFun f t x * d x ∧
      Integrable (fun t : ℝ ↦ ∫ x, levelFun f t x * d x) := by
  let F : E × ℝ → ℝ := fun z ↦ levelFun f z.2 z.1 * d z.1
  have hAm : MeasurableSet {z : E × ℝ | z.2 < f z.1} :=
    measurableSet_lt measurable_snd (hf.comp measurable_fst)
  have hdc : Continuous d := d.continuous
  have hdi : Integrable d := hdc.integrable_of_hasCompactSupport d.hasCompactSupport
  have hFm : Measurable F := by
    have h1 : Measurable fun z : E × ℝ ↦ superInd f z.2 z.1 := by
      have : (fun z : E × ℝ ↦ superInd f z.2 z.1) =
          fun z ↦ if z.2 < f z.1 then (1 : ℝ) else 0 := by
        funext z; exact superInd_apply f z.2 z.1
      rw [this]
      exact Measurable.ite hAm measurable_const measurable_const
    have h2 : Measurable fun z : E × ℝ ↦ if z.2 < 0 then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
        measurable_const
    exact (h1.sub h2).mul (hdc.measurable.comp measurable_fst)
  have hfd : Integrable fun x ↦ f x * d x :=
    integrable_mul_of_tsupport_subset hfi hdc d.hasCompactSupport d.tsupport_subset
  have hFint : Integrable F (volume.prod volume) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hFm.eNorm.aemeasurable]
    have hx : ∀ x, ∫⁻ t, ‖F (x, t)‖ₑ = ‖f x * d x‖ₑ := by
      intro x
      have h := lintegral_enorm_indicator_superlevel_sub f (fun _ ↦ 0) x
      simp only [F, eNorm_mul]
      rw [lintegral_mul_const' _ _ eNorm_ne_top]
      congr 1
      simpa [levelFun, superInd_apply, indicator] using h
    simp_rw [hx]
    exact hfd.2
  have h1 : ∫ x, f x * d x = ∫ x, ∫ t, F (x, t) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [F]
    rw [integral_mul_const]
    simp only [levelFun, superInd_apply]
    rw [integral_layer (f x)]
  refine ⟨?_, hFint.integral_prod_right⟩
  rw [h1]
  exact integral_integral_swap hFint

/-- Pairing of a signed measure with a function, through the Jordan decomposition. -/
def pairS (s : SignedMeasure Ω) (g : Ω → ℝ) : ℝ :=
  ∫ x, g x ∂s.toJordanDecomposition.posPart - ∫ x, g x ∂s.toJordanDecomposition.negPart

theorem integral_mul_lineDeriv_eq_pairS {g : E → ℝ} (hg : MemBV Ω g) (ψ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ x, g x * divCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) ψ) x =
      -pairS (lineDerivMeasure Ω g v) (fun x ↦ ψ x) :=
  hg.integral_mul_divCLM_smul ψ v

/-- The pairing of the slices against a test function integrates to the pairing of `D_v f`. -/
theorem pairS_lineDerivMeasure_eq_integral {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) (ψ : 𝓓(Ω, ℝ)) (v : E) :
    pairS (lineDerivMeasure Ω f v) (fun x ↦ ψ x) =
        ∫ t : ℝ, pairS (lineDerivMeasure Ω (levelFun f t) v) (fun x ↦ ψ x) ∧
      Integrable (fun t : ℝ ↦ pairS (lineDerivMeasure Ω (levelFun f t) v) (fun x ↦ ψ x)) := by
  set d : 𝓓(Ω, ℝ) := divCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) ψ) with hd
  obtain ⟨h1, h2⟩ := integral_mul_eq_integral_levelFun hf hfi d
  have hfBV : MemBV Ω f := ⟨hfi, lt_top_iff_ne_top.2 hV⟩
  have hae : ∀ᵐ t : ℝ, pairS (lineDerivMeasure Ω (levelFun f t) v) (fun x ↦ ψ x) =
      -∫ x, levelFun f t x * d x := by
    filter_upwards [ae_memBV_levelFun hf hfi hV] with t ht
    have := integral_mul_lineDeriv_eq_pairS ht ψ v
    rw [hd, this, neg_neg]
  have h3 : pairS (lineDerivMeasure Ω f v) (fun x ↦ ψ x) = -∫ x, f x * d x := by
    rw [← neg_neg (pairS _ _), ← integral_mul_lineDeriv_eq_pairS hfBV ψ v]
  refine ⟨?_, h2.neg.congr (hae.mono fun t ht ↦ ht.symm)⟩
  rw [h3, h1, ← integral_neg]
  exact integral_congr_ae (hae.mono fun t ht ↦ ht.symm)

/-- Test functions `0 ≤ ψ_m ≤ 1` supported in an open `U ⊆ Ω` with `ψ_m → 1_U` pointwise. -/
theorem exists_cutoff_seq (U : Set Ω) (hU : IsOpen U) :
    ∃ ψ : ℕ → 𝓓(Ω, ℝ), (∀ m x, 0 ≤ ψ m x ∧ ψ m x ≤ 1) ∧ (∀ m (z : Ω), z ∉ U → ψ m z = 0) ∧
      ∀ z : Ω, z ∈ U → Tendsto (fun m ↦ ψ m z) atTop (𝓝 1) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨X⟩ : Nonempty (CompactExhaustion U) := inferInstance
  set W : Set E := Subtype.val '' U with hW
  have hWo : IsOpen W := Ω.isOpen.isOpenMap_subtype_val _ hU
  have hKc (m : ℕ) : IsCompact ((fun p : U ↦ ((p : Ω) : E)) '' X m) :=
    (X.isCompact m).image (continuous_subtype_val.comp continuous_subtype_val)
  have hKW (m : ℕ) : ((fun p : U ↦ ((p : Ω) : E)) '' X m) ⊆ W := by
    rintro _ ⟨p, -, rfl⟩; exact ⟨p, p.2, rfl⟩
  choose ψ hψ01 hψ1 hψs using fun m ↦
    exists_cutoff (Ω := Ω) (hKc m) hWo (hKW m) (Subtype.coe_image_subset _ _)
  refine ⟨ψ, hψ01, fun m z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_contra h
    have : (z : E) ∈ tsupport (ψ m) := subset_tsupport _ (by simpa using h)
    obtain ⟨y, hy, hyz⟩ := hψs m this
    exact hz (by rwa [← Subtype.ext hyz])
  · obtain ⟨m, hm⟩ := mem_iUnion.1 (X.iUnion_eq ▸ mem_univ (⟨z, hz⟩ : U))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    have hmono : ∀ k, m ≤ k → (⟨z, hz⟩ : U) ∈ X k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hm
      | succ k _ ih => exact interior_subset (X.subset_interior_succ k ih)
    exact (hψ1 k _ ⟨⟨z, hz⟩, hmono k hk, rfl⟩).symm

theorem abs_pairS_le (s : SignedMeasure Ω) {g : Ω → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    |pairS s g| ≤ s.toJordanDecomposition.posPart.real univ +
      s.toJordanDecomposition.negPart.real univ := by
  have h1 : |∫ x, g x ∂s.toJordanDecomposition.posPart| ≤
      s.toJordanDecomposition.posPart.real univ := by
    have := norm_integral_le_of_norm_le_const (μ := s.toJordanDecomposition.posPart) (f := g)
      (C := 1) (Eventually.of_forall fun x ↦ by simpa using hg x)
    simpa using this
  have h2 : |∫ x, g x ∂s.toJordanDecomposition.negPart| ≤
      s.toJordanDecomposition.negPart.real univ := by
    have := norm_integral_le_of_norm_le_const (μ := s.toJordanDecomposition.negPart) (f := g)
      (C := 1) (Eventually.of_forall fun x ↦ by simpa using hg x)
    simpa using this
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem tendsto_pairS_cutoff (s : SignedMeasure Ω) {U : Set Ω} (hU : IsOpen U)
    {ψ : ℕ → Ω → ℝ} (hψm : ∀ m, Continuous (ψ m)) (hψ01 : ∀ m x, 0 ≤ ψ m x ∧ ψ m x ≤ 1)
    (hψ0 : ∀ m z, z ∉ U → ψ m z = 0) (hψ1 : ∀ z, z ∈ U → Tendsto (fun m ↦ ψ m z) atTop (𝓝 1)) :
    Tendsto (fun m ↦ pairS s (ψ m)) atTop (𝓝 (s U)) := by
  have key : ∀ μ : Measure Ω, IsFiniteMeasure μ →
      Tendsto (fun m ↦ ∫ x, ψ m x ∂μ) atTop (𝓝 (μ.real U)) := by
    intro μ hμ
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun m x ↦ ψ m x)
      (f := U.indicator fun _ ↦ (1 : ℝ)) (bound := fun _ ↦ 1)
      (fun m ↦ (hψm m).aestronglyMeasurable) (integrable_const _)
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ01 m x).1]; exact (hψ01 m x).2)
      (Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ U
        · simpa [hz] using hψ1 z hz
        · simpa [hz] using tendsto_const_nhds.congr fun m ↦ (hψ0 m z hz).symm)
    simpa [integral_indicator_const _ hU.measurableSet, Measure.real] using this
  have hp := key s.toJordanDecomposition.posPart inferInstance
  have hn := key s.toJordanDecomposition.negPart inferInstance
  rw [SignedMeasure.apply_eq_posPart_sub_negPart s hU.measurableSet]
  exact hp.sub hn

theorem vectorCoarea_open {f : E → ℝ} (hf : Measurable f) (hfi : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) (v : E) {U : Set Ω} (hU : IsOpen U) :
    AEMeasurable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v U) ∧
      lineDerivMeasure Ω f v U = ∫ t : ℝ, lineDerivMeasure Ω (levelFun f t) v U := by
  obtain ⟨ψ, hψ01, hψ0, hψ1⟩ := exists_cutoff_seq U hU
  set g : ℕ → Ω → ℝ := fun m x ↦ ψ m x with hg
  have hgc : ∀ m, Continuous (g m) := fun m ↦ (ψ m).continuous.comp continuous_subtype_val
  have hg01 : ∀ m x, 0 ≤ g m x ∧ g m x ≤ 1 := fun m x ↦ hψ01 m x
  have hlim : ∀ (s : SignedMeasure Ω), Tendsto (fun m ↦ pairS s (g m)) atTop (𝓝 (s U)) :=
    fun s ↦ tendsto_pairS_cutoff s hU hgc hg01 hψ0 hψ1
  have hint := fun m ↦ pairS_lineDerivMeasure_eq_integral hf hfi hV (ψ m) v
  have hmeas : AEMeasurable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v U) :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun m ↦ (hint m).2.aestronglyMeasurable.aemeasurable)
      (Eventually.of_forall fun t ↦ hlim _)
  refine ⟨hmeas, ?_⟩
  have hbound : Integrable (fun t : ℝ ↦ ‖v‖ * (totalVariation Ω (levelFun f t) univ).toReal) :=
    (integrable_totalVariation_levelFun hf hfi hV MeasurableSet.univ).const_mul ‖v‖
  have hdom := tendsto_integral_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (F := fun m t ↦ pairS (lineDerivMeasure Ω (levelFun f t) v) (g m))
    (f := fun t ↦ lineDerivMeasure Ω (levelFun f t) v U)
    (bound := fun t ↦ ‖v‖ * (totalVariation Ω (levelFun f t) univ).toReal)
    (fun m ↦ (hint m).2.aestronglyMeasurable) hbound
    (fun m ↦ Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_pairS_le _ fun x ↦ ?_).trans (posPart_add_negPart_real_le _ v univ)
      rw [abs_of_nonneg (hg01 m x).1]; exact (hg01 m x).2)
    (Eventually.of_forall fun t ↦ hlim _)
  have heq : ∀ m, pairS (lineDerivMeasure Ω f v) (g m) =
      ∫ t, pairS (lineDerivMeasure Ω (levelFun f t) v) (g m) := fun m ↦ (hint m).1
  have := hlim (lineDerivMeasure Ω f v)
  simp_rw [heq] at this
  exact tendsto_nhds_unique this hdom

theorem signed_compl (s : SignedMeasure Ω) {A : Set Ω} (hA : MeasurableSet A) :
    s Aᶜ = s univ - s A := by
  have := VectorMeasure.of_union (v := s) (disjoint_compl_right (a := A)) hA hA.compl
  rw [union_compl_self] at this
  linarith

/-- **Signed coarea formula.** For measurable `f ∈ BV(Ω)`, `v ∈ E` and every Borel `A ⊆ Ω`,
`t ↦ D_v(levelFun f t)(A)` is a.e. measurable and integrable with integral `D_v f (A)`. -/
theorem vectorCoarea_key {f : E → ℝ} (hf : Measurable f) (hfi : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) (v : E) {A : Set Ω} (hA : MeasurableSet A) :
    AEMeasurable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v A) ∧
      lineDerivMeasure Ω f v A = ∫ t : ℝ, lineDerivMeasure Ω (levelFun f t) v A := by
  have hbound : ∀ {B : Set Ω}, MeasurableSet B →
      AEMeasurable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v B) →
      Integrable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v B) := fun hB hm ↦
    integrable_lineDerivMeasure_levelFun_of_aemeasurable hf hfi hV v hB hm
  have huniv := vectorCoarea_open hf hfi hV v (isOpen_univ (X := Ω))
  revert A
  intro A hA
  refine MeasurableSpace.induction_on_inter (C := fun A _ ↦
    AEMeasurable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v A) ∧
      lineDerivMeasure Ω f v A = ∫ t : ℝ, lineDerivMeasure Ω (levelFun f t) v A)
    (BorelSpace.measurable_eq (α := Ω)) isPiSystem_isOpen ?_ ?_ ?_ ?_ A hA
  · simp
  · intro s hs
    exact vectorCoarea_open hf hfi hV v hs
  · intro s hsm h
    have hsc : ∀ t : ℝ, lineDerivMeasure Ω (levelFun f t) v sᶜ =
        lineDerivMeasure Ω (levelFun f t) v univ - lineDerivMeasure Ω (levelFun f t) v s :=
      fun t ↦ signed_compl _ hsm
    simp_rw [hsc]
    refine ⟨huniv.1.sub h.1, ?_⟩
    rw [signed_compl _ hsm, integral_sub (hbound MeasurableSet.univ huniv.1) (hbound hsm h.1),
      ← huniv.2, ← h.2]
  · intro g hd hgm h
    have hsum : ∀ t : ℝ, HasSum (fun i ↦ lineDerivMeasure Ω (levelFun f t) v (g i))
        (lineDerivMeasure Ω (levelFun f t) v (⋃ i, g i)) := fun t ↦
      (lineDerivMeasure Ω (levelFun f t) v).m_iUnion hgm hd
    have hmeasN : ∀ N : ℕ, AEMeasurable (fun t : ℝ ↦
        ∑ i ∈ Finset.range N, lineDerivMeasure Ω (levelFun f t) v (g i)) := fun N ↦
      by
        have := Finset.aemeasurable_sum (Finset.range N) fun i _ ↦ (h i).1
        simpa [Finset.sum_fn] using this
    have hlimN : ∀ t : ℝ, Tendsto (fun N ↦ ∑ i ∈ Finset.range N,
        lineDerivMeasure Ω (levelFun f t) v (g i)) atTop
        (𝓝 (lineDerivMeasure Ω (levelFun f t) v (⋃ i, g i))) := fun t ↦ (hsum t).tendsto_sum_nat
    have hm : AEMeasurable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v (⋃ i, g i)) :=
      aemeasurable_of_tendsto_metrizable_ae atTop hmeasN (Eventually.of_forall hlimN)
    refine ⟨hm, ?_⟩
    have hbd : Integrable (fun t : ℝ ↦ ‖v‖ * (totalVariation Ω (levelFun f t) univ).toReal) :=
      (integrable_totalVariation_levelFun hf hfi hV MeasurableSet.univ).const_mul ‖v‖
    have hdom := tendsto_integral_of_dominated_convergence
      (μ := (volume : Measure ℝ))
      (F := fun N t ↦ ∑ i ∈ Finset.range N, lineDerivMeasure Ω (levelFun f t) v (g i))
      (f := fun t ↦ lineDerivMeasure Ω (levelFun f t) v (⋃ i, g i))
      (bound := fun t ↦ ‖v‖ * (totalVariation Ω (levelFun f t) univ).toReal)
      (fun N ↦ (hmeasN N).aestronglyMeasurable) hbd
      (fun N ↦ Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        calc |∑ i ∈ Finset.range N, lineDerivMeasure Ω (levelFun f t) v (g i)|
            ≤ ∑ i ∈ Finset.range N, |lineDerivMeasure Ω (levelFun f t) v (g i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range N, ‖v‖ * (totalVariation Ω (levelFun f t)).real (g i) :=
              Finset.sum_le_sum fun i _ ↦ abs_lineDerivMeasure_le _ v (hgm i)
          _ = ‖v‖ * (totalVariation Ω (levelFun f t)).real (⋃ i ∈ Finset.range N, g i) := by
              rw [← Finset.mul_sum, measureReal_biUnion_finset
                (fun i _ j _ hij ↦ hd hij) (fun i _ ↦ hgm i)]
          _ ≤ ‖v‖ * (totalVariation Ω (levelFun f t)).real univ := by
              exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _))
                (norm_nonneg _)
          _ = _ := by rw [measureReal_def])
      (Eventually.of_forall hlimN)
    have hN : ∀ N : ℕ, ∑ i ∈ Finset.range N, lineDerivMeasure Ω f v (g i) =
        ∫ t, ∑ i ∈ Finset.range N, lineDerivMeasure Ω (levelFun f t) v (g i) := by
      intro N
      rw [integral_finsetSum _ fun i _ ↦ hbound (hgm i) (h i).1]
      exact Finset.sum_congr rfl fun i _ ↦ (h i).2
    have h1 : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, lineDerivMeasure Ω f v (g i)) atTop
        (𝓝 (lineDerivMeasure Ω f v (⋃ i, g i))) :=
      ((lineDerivMeasure Ω f v).m_iUnion hgm hd).tendsto_sum_nat
    simp_rw [hN] at h1
    exact tendsto_nhds_unique h1 hdom

/-- (i) The slices `t ↦ D_v(levelFun f t)(A)` are a.e. measurable. -/
theorem aemeasurable_lineDerivMeasure_levelFun {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) (v : E) {A : Set Ω}
    (hA : MeasurableSet A) :
    AEMeasurable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v A) :=
  (vectorCoarea_key hf hfi hV v hA).1

/-- (ii) **Signed coarea formula**: `D_v f (A) = ∫ D_v (levelFun f t)(A) dt`. -/
theorem lineDerivMeasure_eq_integral_levelFun {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) (v : E) {A : Set Ω}
    (hA : MeasurableSet A) :
    lineDerivMeasure Ω f v A = ∫ t : ℝ, lineDerivMeasure Ω (levelFun f t) v A :=
  (vectorCoarea_key hf hfi hV v hA).2

/-- The slices are integrable. -/
theorem integrable_lineDerivMeasure_levelFun {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) (v : E) {A : Set Ω}
    (hA : MeasurableSet A) :
    Integrable (fun t : ℝ ↦ lineDerivMeasure Ω (levelFun f t) v A) :=
  integrable_lineDerivMeasure_levelFun_of_aemeasurable hf hfi hV v hA
    (aemeasurable_lineDerivMeasure_levelFun hf hfi hV v hA)

end BV
