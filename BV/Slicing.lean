/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Slicing.Majorant

/-!
# Slicing of `BV` functions

Let `Φ : W × ℝ ≃L[ℝ] E` be measure preserving, `v = Φ (0, 1)`, and `f ∈ BV(Ω)`. Then for a.e. `y`
the slice `f^y (t) = f (Φ (y, t))` is in `BV(Ω^y)`, and the directional derivative disintegrates:
`D_v f (B) = ∫ Df^y (B^y) dy` and `|D_v f| (B) = ∫ |Df^y| (B^y) dy`. Here `D_v f = ν_f v |Df|` and
`|D_v f| = |ν_f v| |Df|`. For a.e. `y` the polar density of `Df^y` is the sign of `ν_f v` along the
slice. The proofs use only that the derivative in direction `v` is a measure, `D_v f = s μ`
(`HasDirDeriv`), so the statements hold in that generality.

## Main declarations

* `MemBV.ae_memBV_slice`.
* `MemBV.integral_slice_deriv`: `D_v f (B) = ∫ Df^y (B^y) dy`.
* `MemBV.ae_sliceSign_eq`: the polar density of the slices.
* `MemBV.lintegral_sliceVar`: `|D_v f| (B) = ∫ |Df^y| (B^y) dy`.
* `MemBV.lintegral_variation_slice`: `∫ V(f^y, Ω^y) dy = |D_v f| (Ω)`.
* `HasDirDeriv.ae_memBV_slice`, `HasDirDeriv.integral_slice_deriv`, `HasDirDeriv.ae_sliceSign_eq`,
  `HasDirDeriv.lintegral_sliceVar`, `HasDirDeriv.lintegral_variation_slice`: the same statements
  under the sole hypothesis `D_v f = s μ` (`HasDirDeriv`), with `D_v f = s μ` and `|D_v f| = |s| μ`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem MemBV.varPush_univ {f : E → ℝ} (hf : MemBV Ω f) : varPush Ω f univ = variation Ω f := by
  rw [varPush, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    hf.totalVariation_univ_eq_variation]

theorem setIntegral_inter_of_compl_null {X : Type*} [MeasurableSpace X] {μ : Measure X} {O : Set X}
    (hO : μ Oᶜ = 0) (A : Set X) (s : X → ℝ) : ∫ x in A ∩ O, s x ∂μ = ∫ x in A, s x ∂μ := by
  refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [sdiff_eq_empty.2 inter_subset_left]; exact measure_empty
  · exact measure_mono_null (show A \ (A ∩ O) ⊆ Oᶜ from fun x hx h ↦ hx.2 ⟨hx.1, h⟩) hO

/-- Test functions increasing to the indicator function of an open set. -/
theorem exists_testFunctions_tendsto_indicator (V : Opens E) (Ω : Opens E) :
    ∃ ψ : ℕ → 𝓓(Ω, ℝ), (∀ k x, 0 ≤ ψ k x ∧ ψ k x ≤ 1) ∧
      ∀ x, Tendsto (fun k ↦ ψ k x) atTop
        (𝓝 (((V : Set E) ∩ Ω).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  have key : ∀ k : ℕ, ∃ ψ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ exhaust (V ⊓ Ω) k, ψ x = 1) ∧
      tsupport ψ ⊆ (V ⊓ Ω : Opens E) := fun k ↦
    exists_cutoff (isCompact_exhaust k) (V ⊓ Ω).isOpen (exhaust_subset k) inf_le_right
  choose ψ h1 h2 h3 using key
  refine ⟨ψ, h1, fun x ↦ ?_⟩
  by_cases hx : x ∈ (V : Set E) ∩ Ω
  · rw [indicator_of_mem hx]
    refine tendsto_const_nhds.congr' ?_
    have h4 : x ∈ ⋃ n, exhaust (V ⊓ Ω) n := by rw [iUnion_exhaust]; exact hx
    obtain ⟨N, hN⟩ := mem_iUnion.1 h4
    filter_upwards [eventually_ge_atTop N] with k hk using (h2 k x (exhaust_mono hk hN)).symm
  · rw [indicator_of_notMem hx]
    refine tendsto_const_nhds.congr fun k ↦ ?_
    exact (image_eq_zero_of_notMem_tsupport fun h ↦ hx (h3 k h)).symm

/-- Passage to the limit for the test functions of `exists_testFunctions_tendsto_indicator`. -/
theorem tendsto_integral_mul_of_tendsto_indicator {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} (hA : MeasurableSet A) {s : X → ℝ} (hs : Integrable s μ) {ψ : ℕ → X → ℝ}
    (hψm : ∀ k, AEStronglyMeasurable (ψ k) μ) (hψ : ∀ k x, 0 ≤ ψ k x ∧ ψ k x ≤ 1)
    (hlim : ∀ x, Tendsto (fun k ↦ ψ k x) atTop (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) x))) :
    Tendsto (fun k ↦ ∫ x, ψ k x * s x ∂μ) atTop (𝓝 (∫ x in A, s x ∂μ)) := by
  rw [← integral_indicator hA]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |s x|)
    (fun k ↦ (hψm k).mul hs.aestronglyMeasurable) hs.abs (fun k ↦ ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ ?_)
  · rw [norm_mul, Real.norm_of_nonneg (hψ k x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ k x).2
  · have h := (hlim x).mul_const (s x)
    by_cases hx : x ∈ A
    · simpa [hx] using h
    · simpa [hx] using h

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [SFinite (volume : Measure W)] {Φ : (W × ℝ) ≃L[ℝ] E}
  (hΦ : MeasurePreserving Φ (volume : Measure (W × ℝ)) volume) {f : E → ℝ} {μ : Measure E}
  {s : E → ℝ}

variable (Φ Ω f) in
/-- The density of the derivative of the slice with respect to its total variation; its values are
`±1`. -/
def sliceSign (y : W) (t : ℝ) : ℝ := polarExt (sliceOpens Φ Ω y) (slice Φ f y) t 1

variable (Φ Ω f) in
/-- The total variation measure `|Df^y|` of the slice. -/
def sliceVar (y : W) : Measure ℝ := varPush (sliceOpens Φ Ω y) (slice Φ f y)

instance (y : W) : IsFiniteMeasure (sliceVar Ω Φ f y) := by unfold sliceVar; infer_instance

theorem lintegral_dirDeriv_lt_top (hfBV : MemBV Ω f) (v : E) :
    ∫⁻ z, ‖polarExt Ω f z v‖ₑ ∂(varPush Ω f) < ∞ := (hfBV.integrable_polarExt_apply v).2

include hΦ

/-- A majorant of the variation of the slices, real form. -/
theorem HasDirDeriv.exists_majorant_slice (hf : Measurable f)
    (hfBV : HasDirDeriv Ω f (sliceDir Φ) μ s) : ∃ G : W → ℝ,
    Integrable G ∧ ∫ y, G y ≤ ∫ z, |s z| ∂μ ∧
      ∀ᵐ y, MemBV (sliceOpens Φ Ω y) (slice Φ f y) ∧ (sliceVar Ω Φ f y).real univ ≤ G y := by
  obtain ⟨G, hG, hGV, hGi⟩ := hfBV.exists_majorant_variation_slice hΦ hf
  have hfin := hfBV.integrable.2
  have hGt := ae_lt_top hG (hGi.trans_lt hfin).ne
  refine ⟨fun y ↦ (G y).toReal, integrable_toReal_of_lintegral_ne_top hG.aemeasurable
    (hGi.trans_lt hfin).ne, ?_, ?_⟩
  · rw [integral_toReal hG.aemeasurable hGt]
    have h1 : ∫ z, |s z| ∂μ =
        (∫⁻ z, ‖s z‖ₑ ∂μ).toReal :=
      integral_norm_eq_lintegral_eNorm hfBV.integrable.1
    rw [h1]
    exact ENNReal.toReal_mono hfin.ne hGi
  · filter_upwards [hGV, hGt, ae_integrableOn_slice hΦ hfBV.integrableOn] with y h1 h2 h3
    have h4 : MemBV (sliceOpens Φ Ω y) (slice Φ f y) := ⟨h3, h1.trans_lt h2⟩
    refine ⟨h4, ENNReal.toReal_mono h2.ne ?_⟩
    rw [sliceVar, h4.varPush_univ]; exact h1

/-- **Almost every slice of a `BV` function is a `BV` function of one variable.** -/
theorem HasDirDeriv.ae_memBV_slice (hf : Measurable f)
    (hfBV : HasDirDeriv Ω f (sliceDir Φ) μ s) :
    ∀ᵐ y : W, MemBV (sliceOpens Φ Ω y) (slice Φ f y) := by
  obtain ⟨G, -, -, h⟩ := hfBV.exists_majorant_slice hΦ hf
  exact h.mono fun _ h ↦ h.1

/-- Fubini's theorem for `∫ f ∂_v ψ`. -/
theorem HasDirDeriv.integral_slice_testFunction (hf : Measurable f)
    (hfBV : HasDirDeriv Ω f (sliceDir Φ) μ s) (ψ : 𝓓(Ω, ℝ)) :
    Integrable (fun y : W ↦ ∫ t, ψ (Φ (y, t)) * sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y)) ∧
      ∫ y : W, ∫ t, ψ (Φ (y, t)) * sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) =
        ∫ z, ψ z * s z ∂μ := by
  set v := sliceDir Φ with hv
  set g : E → ℝ := fun x ↦ f x * lineDeriv ℝ ψ x v with hg
  have hgi : Integrable g := integrable_mul_lineDeriv hfBV.integrableOn ψ v
  have hae : (fun y : W ↦ ∫ t, ψ (Φ (y, t)) * sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y)) =ᵐ[volume]
      fun y ↦ -∫ t, g (Φ (y, t)) := by
    filter_upwards [hfBV.ae_memBV_slice hΦ hf] with y hy
    have h := hy.integral_mul_lineDeriv_eq_polarExt (ψ.slice Φ y) 1
    simp only [TestFunction.lineDeriv_slice] at h
    rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
    exact h
  refine ⟨(integrable_integral_slice hΦ hgi).neg.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_neg, integral_slice hΦ hgi, hg,
    hfBV.integral_eq ψ, neg_neg]

omit hΦ in
theorem measurableSet_slicePreimage {B : Set E} (hB : MeasurableSet B) (y : W) :
    MeasurableSet {t : ℝ | Φ (y, t) ∈ B} := (continuous_line y).measurable hB

omit hΦ in
theorem MemBV.integrable_sliceSign {y : W} (hy : MemBV (sliceOpens Φ Ω y) (slice Φ f y)) :
    Integrable (sliceSign Ω Φ f y) (sliceVar Ω Φ f y) := hy.integrable_polarExt_apply 1

omit hΦ in
theorem MemBV.ae_abs_sliceSign {y : W} (hy : MemBV (sliceOpens Φ Ω y) (slice Φ f y)) :
    ∀ᵐ t ∂(sliceVar Ω Φ f y), |sliceSign Ω Φ f y t| = 1 := by
  filter_upwards [hy.ae_norm_polarExt] with t ht
  rw [← ht, norm_eq_abs_apply_one, sliceSign]

omit hΦ in
theorem MemBV.abs_setIntegral_sliceSign_le {y : W}
    (hy : MemBV (sliceOpens Φ Ω y) (slice Φ f y)) (S : Set ℝ) :
    |∫ t in S, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y)| ≤ (sliceVar Ω Φ f y).real univ := by
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const_ae' (C := 1) (measure_lt_top _ _) ?_).trans ?_
  · filter_upwards [hy.ae_abs_sliceSign] with t ht _ using ht.le
  · rw [one_mul]; exact measureReal_mono (subset_univ _)

/-- **Disintegration of `D_v f`**: `D_v f (B) = ∫ Df^y (B^y) dy` for Borel sets `B`. -/
theorem HasDirDeriv.integral_slice_deriv (hf : Measurable f)
    (hfBV : HasDirDeriv Ω f (sliceDir Φ) μ s) {B : Set E}
    (hB : MeasurableSet B) :
    Integrable (fun y : W ↦ ∫ t in {t | Φ (y, t) ∈ B}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y)) ∧
      ∫ y : W, ∫ t in {t | Φ (y, t) ∈ B}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) =
        ∫ z in B, s z ∂μ := by
  set v := sliceDir Φ with hv
  obtain ⟨G, hGi, -, hGae⟩ := hfBV.exists_majorant_slice hΦ hf
  set I : Set E → W → ℝ := fun B y ↦
    ∫ t in {t | Φ (y, t) ∈ B}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) with hI
  have hpi := hfBV.integrable
  have hIG : ∀ᵐ y, ∀ B, ‖I B y‖ ≤ G y := by
    filter_upwards [hGae] with y hy B using (hy.1.abs_setIntegral_sliceSign_le _).trans hy.2
  -- open sets
  have hopen : ∀ V : Opens E, AEStronglyMeasurable (I V) volume ∧
      ∫ y, I V y = ∫ z in (V : Set E), s z ∂μ := by
    intro V
    obtain ⟨ψ, hψ1, hψlim⟩ := exists_testFunctions_tendsto_indicator V Ω
    have h1 := fun k ↦ hfBV.integral_slice_testFunction hΦ hf (ψ k)
    have hcon : ∀ᵐ y : W, Tendsto (fun k ↦
        ∫ t, ψ k (Φ (y, t)) * sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y)) atTop (𝓝 (I V y)) := by
      filter_upwards [hGae] with y hy
      have h2 := tendsto_integral_mul_of_tendsto_indicator
        (measurableSet_slicePreimage (Φ := Φ) (V.isOpen.measurableSet.inter
          Ω.isOpen.measurableSet) y)
        hy.1.integrable_sliceSign (ψ := fun k t ↦ ψ k (Φ (y, t)))
        (fun k ↦ ((ψ k).continuous.comp (continuous_line y)).aestronglyMeasurable)
        (fun k t ↦ hψ1 k _) (fun t ↦ hψlim _)
      convert h2 using 2
      exact (setIntegral_inter_of_compl_null
        (varPush_compl (Ω := sliceOpens Φ Ω y) (slice Φ f y)) {t | Φ (y, t) ∈ (V : Set E)} _).symm
    have hbd : ∀ k, ∀ᵐ y : W,
        ‖∫ t, ψ k (Φ (y, t)) * sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y)‖ ≤ G y := fun k ↦ by
      filter_upwards [hGae] with y hy
      refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans
        (by rw [one_mul]; exact hy.2)
      filter_upwards [hy.1.ae_abs_sliceSign] with t ht
      rw [norm_mul, Real.norm_eq_abs (sliceSign _ _ _ _ _), ht, mul_one,
        Real.norm_of_nonneg (hψ1 k _).1]
      exact (hψ1 k _).2
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (h1 k).1.1) hcon, ?_⟩
    have h3 := tendsto_integral_of_dominated_convergence G (fun k ↦ (h1 k).1.1) hGi hbd hcon
    have h4 := tendsto_integral_mul_of_tendsto_indicator
      (V.isOpen.measurableSet.inter Ω.isOpen.measurableSet) hpi (ψ := fun k x ↦ ψ k x)
      (fun k ↦ (ψ k).continuous.aestronglyMeasurable) hψ1 hψlim
    rw [setIntegral_inter_of_compl_null hfBV.compl_null] at h4
    refine tendsto_nhds_unique (h3.congr fun k ↦ (h1 k).2) h4
  -- Dynkin's lemma
  have key : AEStronglyMeasurable (I B) volume ∧
      ∫ y, I B y = ∫ z in B, s z ∂μ := by
    induction B, hB using MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq (α := E)) isPiSystem_isOpen with
    | empty => simp [hI, aestronglyMeasurable_const]
    | basic V hV => exact hopen ⟨V, hV⟩
    | compl B hB ih =>
      have huniv := hopen ⊤
      have e : I Bᶜ =ᵐ[volume] I univ - I B := by
        filter_upwards [hGae] with y hy
        have := integral_add_compl (measurableSet_slicePreimage (Φ := Φ) hB y)
          hy.1.integrable_sliceSign
        simp only [hI, Pi.sub_apply, mem_univ, ofPred_true, Measure.restrict_univ]
        rw [← this, add_sub_cancel_left]
        rfl
      have hi1 : Integrable (I univ) := hGi.mono' huniv.1 (hIG.mono fun y h ↦ h _)
      have hi2 : Integrable (I B) := hGi.mono' ih.1 (hIG.mono fun y h ↦ h _)
      refine ⟨(huniv.1.sub ih.1).congr e.symm, ?_⟩
      have h6 := integral_add_compl hB hpi
      have h7 := huniv.2
      simp only [Opens.coe_top, Measure.restrict_univ] at h7
      rw [integral_congr_ae e]
      simp only [Pi.sub_apply]
      rw [integral_sub hi1 hi2, ih.2, h7, ← h6, add_sub_cancel_left]
    | iUnion B hd hB ih =>
      have hlim : ∀ᵐ y, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, I (B i) y) atTop
          (𝓝 (I (⋃ i, B i) y)) := by
        filter_upwards [hGae] with y hy
        have h8 := hasSum_integral_iUnion (f := sliceSign Ω Φ f y) (μ := sliceVar Ω Φ f y)
          (s := fun i ↦ {t | Φ (y, t) ∈ B i})
          (fun i ↦ measurableSet_slicePreimage (hB i) y)
          (fun i j hij ↦ (hd hij).preimage fun t : ℝ ↦ Φ (y, t))
          hy.1.integrable_sliceSign.integrableOn
        have h9 : (⋃ i, {t | Φ (y, t) ∈ B i}) = {t | Φ (y, t) ∈ ⋃ i, B i} := by
          ext t; simp
        rw [h9] at h8
        exact h8.tendsto_sum_nat
      have hsum : ∀ n y, ∀ (hy : MemBV (sliceOpens Φ Ω y) (slice Φ f y)),
          ∑ i ∈ Finset.range n, I (B i) y = I (⋃ i ∈ Finset.range n, B i) y := fun n y hy ↦ by
        have h9 : {t | Φ (y, t) ∈ ⋃ i ∈ Finset.range n, B i} =
            ⋃ i ∈ Finset.range n, {t | Φ (y, t) ∈ B i} := by ext t; simp
        simp only [hI]
        rw [h9, integral_biUnion_finset _ (fun i _ ↦ measurableSet_slicePreimage (hB i) y)
          (fun i _ j _ hij ↦ (hd hij).preimage fun t : ℝ ↦ Φ (y, t))
          fun i _ ↦ hy.integrable_sliceSign.integrableOn]
      have hm : ∀ n, AEStronglyMeasurable (fun y ↦ ∑ i ∈ Finset.range n, I (B i) y) volume :=
        fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (ih i).1
      refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hm hlim, ?_⟩
      have h3 := tendsto_integral_of_dominated_convergence G hm hGi (fun n ↦ by
        filter_upwards [hGae, hIG] with y hy h using by rw [hsum n y hy.1]; exact h _) hlim
      have h4 := (hasSum_integral_iUnion (f := fun z ↦ s z) (μ := μ) hB hd
        hpi.integrableOn).tendsto_sum_nat
      refine tendsto_nhds_unique (h3.congr fun n ↦ ?_) h4
      rw [integral_finsetSum _ fun i _ ↦ hGi.mono' (ih i).1 (hIG.mono fun y h ↦ h _)]
      exact Finset.sum_congr rfl fun i _ ↦ (ih i).2
  exact ⟨hGi.mono' key.1 (hIG.mono fun y h ↦ h _), key.2⟩

/-- **The sign of the derivative of the slices**: for a.e. `y`, `Df^y = sign(ν_f v) |Df^y|`, with
the convention `sign 0 = 1`. -/
theorem HasDirDeriv.ae_sliceSign_eq (hf : Measurable f)
    (hfBV : HasDirDeriv Ω f (sliceDir Φ) μ s) :
    ∀ᵐ y : W, ∀ᵐ t ∂(sliceVar Ω Φ f y), sliceSign Ω Φ f y t =
      if 0 ≤ s (Φ (y, t)) then 1 else -1 := by
  set v := sliceDir Φ with hv
  obtain ⟨G, hGi, hGle, hGae⟩ := hfBV.exists_majorant_slice hΦ hf
  have hpm : Measurable fun z ↦ s z :=
    hfBV.measurable
  have hpi := hfBV.integrable
  set P : Set E := {z | 0 ≤ s z} with hP
  have hPm : MeasurableSet P := measurableSet_le measurable_const hpm
  obtain ⟨i1, e1⟩ := hfBV.integral_slice_deriv hΦ hf hPm
  obtain ⟨i2, e2⟩ := hfBV.integral_slice_deriv hΦ hf hPm.compl
  set I₁ : W → ℝ := fun y ↦
    ∫ t in {t | Φ (y, t) ∈ P}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) with hI₁
  set I₂ : W → ℝ := fun y ↦
    ∫ t in {t | Φ (y, t) ∈ Pᶜ}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) with hI₂
  set sg : E → ℝ := fun z ↦ if 0 ≤ s z then 1 else -1 with hsg
  have hsm : Measurable sg := Measurable.ite hPm measurable_const measurable_const
  have hs1 : ∀ z, |sg z| = 1 := fun z ↦ by simp only [hsg]; split_ifs <;> simp
  -- the integral with the sign
  have hsplit : ∀ᵐ y : W, Integrable (fun t ↦ sg (Φ (y, t)) * sliceSign Ω Φ f y t)
      (sliceVar Ω Φ f y) ∧
      ∫ t, sg (Φ (y, t)) * sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) = I₁ y - I₂ y := by
    filter_upwards [hGae] with y hy
    have hSm := measurableSet_slicePreimage (Φ := Φ) hPm y
    have hint : Integrable (fun t ↦ sg (Φ (y, t)) * sliceSign Ω Φ f y t) (sliceVar Ω Φ f y) :=
      hy.1.integrable_sliceSign.bdd_mul (c := 1)
        (hsm.comp (continuous_line y).measurable).aestronglyMeasurable
        (ae_of_all _ fun t ↦ (hs1 _).le)
    refine ⟨hint, ?_⟩
    rw [← integral_add_compl hSm hint, sub_eq_add_neg]
    congr 1
    · refine setIntegral_congr_fun hSm fun t ht ↦ ?_
      have : sg (Φ (y, t)) = 1 := ite_eq_left_iff.2 fun h ↦ absurd ht h
      simp [this]
    · rw [hI₂]
      beta_reduce
      rw [← integral_neg]
      refine setIntegral_congr_fun hSm.compl fun t ht ↦ ?_
      have : sg (Φ (y, t)) = -1 := ite_eq_right_iff.2 fun h ↦ absurd h ht
      simp [this]
  have habs : ∫ z, |s z| ∂μ = ∫ y, (I₁ y - I₂ y) := by
    rw [integral_sub i1 i2, e1, e2, ← integral_add_compl hPm hpi.abs, sub_eq_add_neg,
      ← integral_neg]
    congr 1
    · exact setIntegral_congr_fun hPm fun z hz ↦ abs_of_nonneg hz
    · exact setIntegral_congr_fun hPm.compl fun z hz ↦ abs_of_neg (not_le.1 hz)
  have hle1 : ∀ᵐ y : W, I₁ y - I₂ y ≤ (sliceVar Ω Φ f y).real univ := by
    filter_upwards [hGae, hsplit] with y hy h
    rw [← h.2]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by rw [one_mul])
    filter_upwards [hy.1.ae_abs_sliceSign] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hs1, ht, one_mul]
  have i12 : Integrable fun y ↦ I₁ y - I₂ y := i1.sub i2
  have heq : ∀ᵐ y : W, G y - (I₁ y - I₂ y) = 0 := by
    have h1 : 0 ≤ᵐ[volume] fun y ↦ G y - (I₁ y - I₂ y) := by
      filter_upwards [hGae, hle1] with y hy h using sub_nonneg.2 (h.trans hy.2)
    refine (integral_eq_zero_iff_of_nonneg_ae h1 (hGi.sub i12)).1 (le_antisymm ?_
      (integral_nonneg_of_ae h1))
    rw [integral_sub hGi i12, ← habs]
    linarith
  filter_upwards [hGae, hsplit, hle1, heq] with y hy h1 h2 h3
  have h4 : ∫ t, sg (Φ (y, t)) * sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) =
      (sliceVar Ω Φ f y).real univ := by
    rw [h1.2]; exact le_antisymm h2 (by linarith [hy.2])
  have h5 : 0 ≤ᵐ[sliceVar Ω Φ f y] fun t ↦ 1 - sg (Φ (y, t)) * sliceSign Ω Φ f y t := by
    filter_upwards [hy.1.ae_abs_sliceSign] with t ht
    refine sub_nonneg.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, hs1, ht, one_mul]
  have h6 := (integral_eq_zero_iff_of_nonneg_ae h5 ((integrable_const 1).sub h1.1)).1 (by
    rw [integral_sub (integrable_const 1) h1.1, h4]; simp)
  filter_upwards [h6, hy.1.ae_abs_sliceSign] with t ht ht'
  have h7 : sg (Φ (y, t)) * sliceSign Ω Φ f y t = 1 := by
    have : 1 - sg (Φ (y, t)) * sliceSign Ω Φ f y t = 0 := ht
    linarith
  have h8 : sg (Φ (y, t)) * sg (Φ (y, t)) = 1 := by rw [← abs_mul_abs_self, hs1, one_mul]
  change _ = sg (Φ (y, t))
  calc sliceSign Ω Φ f y t = (sg (Φ (y, t)) * sg (Φ (y, t))) * sliceSign Ω Φ f y t := by
        rw [h8, one_mul]
    _ = sg (Φ (y, t)) * (sg (Φ (y, t)) * sliceSign Ω Φ f y t) := mul_assoc _ _ _
    _ = _ := by rw [h7, mul_one]

/-- **Disintegration of `|D_v f|`**: `|D_v f| (B) = ∫ |Df^y| (B^y) dy` for Borel sets `B`, where
`|D_v f| = |ν_f v| |Df|`. -/
theorem HasDirDeriv.lintegral_sliceVar (hf : Measurable f)
    (hfBV : HasDirDeriv Ω f (sliceDir Φ) μ s) {B : Set E}
    (hB : MeasurableSet B) :
    AEMeasurable (fun y : W ↦ sliceVar Ω Φ f y {t | Φ (y, t) ∈ B}) ∧
      ∫⁻ y : W, sliceVar Ω Φ f y {t | Φ (y, t) ∈ B} =
        ∫⁻ z in B, ‖s z‖ₑ ∂μ := by
  set v := sliceDir Φ with hv
  have hpm : Measurable fun z ↦ s z :=
    hfBV.measurable
  have hpi := hfBV.integrable
  set P : Set E := {z | 0 ≤ s z} with hP
  have hPm : MeasurableSet P := measurableSet_le measurable_const hpm
  obtain ⟨i1, e1⟩ := hfBV.integral_slice_deriv hΦ hf (hB.inter hPm)
  obtain ⟨i2, e2⟩ := hfBV.integral_slice_deriv hΦ hf (hB.diff hPm)
  set I₁ : W → ℝ := fun y ↦
    ∫ t in {t | Φ (y, t) ∈ B ∩ P}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) with hI₁
  set I₂ : W → ℝ := fun y ↦
    ∫ t in {t | Φ (y, t) ∈ B \ P}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) with hI₂
  have i12 : Integrable fun y ↦ I₁ y - I₂ y := i1.sub i2
  have key : ∀ᵐ y : W, (sliceVar Ω Φ f y).real {t | Φ (y, t) ∈ B} = I₁ y - I₂ y := by
    filter_upwards [hfBV.ae_sliceSign_eq hΦ hf, hfBV.ae_memBV_slice hΦ hf] with y hy hy'
    have m1 := measurableSet_slicePreimage (Φ := Φ) (hB.inter hPm) y
    have m2 := measurableSet_slicePreimage (Φ := Φ) (hB.diff hPm) y
    have h1 : I₁ y = (sliceVar Ω Φ f y).real {t | Φ (y, t) ∈ B ∩ P} := by
      rw [hI₁]
      beta_reduce
      rw [setIntegral_congr_ae (g := fun _ ↦ (1 : ℝ)) m1 (by
        filter_upwards [hy] with t ht htP
        rw [ht]; exact ite_eq_left htP.2)]
      simp
    have h2 : I₂ y = -(sliceVar Ω Φ f y).real {t | Φ (y, t) ∈ B \ P} := by
      rw [hI₂]
      beta_reduce
      rw [setIntegral_congr_ae (g := fun _ ↦ (-1 : ℝ)) m2 (by
        filter_upwards [hy] with t ht htP
        rw [ht]; exact ite_eq_right htP.2)]
      simp
    rw [h1, h2, sub_neg_eq_add]
    have h3 := measureReal_inter_add_sdiff (μ := sliceVar Ω Φ f y) (s := {t | Φ (y, t) ∈ B})
      (measurableSet_slicePreimage (Φ := Φ) hPm y)
    exact h3.symm
  have key' : (fun y : W ↦ sliceVar Ω Φ f y {t | Φ (y, t) ∈ B}) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (I₁ y - I₂ y) := by
    filter_upwards [key] with y hy
    rw [← hy, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ⟨i12.1.aemeasurable.ennreal_ofReal.congr key'.symm, ?_⟩
  rw [lintegral_congr_ae key', ← ofReal_integral_eq_lintegral_ofReal i12 (by
    filter_upwards [key] with y hy
    rw [Pi.zero_apply, ← hy]; exact measureReal_nonneg)]
  have h1 : ∫⁻ z in B, ‖s z‖ₑ ∂μ =
      ENNReal.ofReal (∫ z in B, |s z| ∂μ) :=
    (ofReal_integral_norm_eq_lintegral_eNorm hpi.integrableOn).symm
  rw [h1]
  congr 1
  rw [integral_sub i1 i2, e1, e2, ← integral_inter_add_sdiff hPm hpi.abs.integrableOn,
    sub_eq_add_neg, ← integral_neg]
  congr 1
  · exact setIntegral_congr_fun (hB.inter hPm) fun z hz ↦ (abs_of_nonneg hz.2).symm
  · exact setIntegral_congr_fun (hB.diff hPm) fun z hz ↦ (abs_of_neg (not_le.1 hz.2)).symm

/-- `∫ V(f^y, Ω^y) dy = |D_v f| (Ω)`. -/
theorem HasDirDeriv.lintegral_variation_slice (hf : Measurable f)
    (hfBV : HasDirDeriv Ω f (sliceDir Φ) μ s) :
    ∫⁻ y : W, variation (sliceOpens Φ Ω y) (slice Φ f y) =
      ∫⁻ z, ‖s z‖ₑ ∂μ := by
  have h := (hfBV.lintegral_sliceVar hΦ hf MeasurableSet.univ).2
  rw [Measure.restrict_univ] at h
  rw [← h]
  refine lintegral_congr_ae ?_
  filter_upwards [hfBV.ae_memBV_slice hΦ hf] with y hy
  simp [sliceVar, hy.varPush_univ]

/-! ### Functions of bounded variation -/

/-- A majorant of the variation of the slices, real form. -/
theorem MemBV.exists_majorant_slice (hf : Measurable f) (hfBV : MemBV Ω f) : ∃ G : W → ℝ,
    Integrable G ∧ ∫ y, G y ≤ ∫ z, |polarExt Ω f z (sliceDir Φ)| ∂(varPush Ω f) ∧
      ∀ᵐ y, MemBV (sliceOpens Φ Ω y) (slice Φ f y) ∧ (sliceVar Ω Φ f y).real univ ≤ G y :=
  (hfBV.hasDirDeriv _).exists_majorant_slice hΦ hf

/-- **Almost every slice of a `BV` function is a `BV` function of one variable.** -/
theorem MemBV.ae_memBV_slice (hf : Measurable f) (hfBV : MemBV Ω f) :
    ∀ᵐ y : W, MemBV (sliceOpens Φ Ω y) (slice Φ f y) :=
  (hfBV.hasDirDeriv _).ae_memBV_slice hΦ hf

/-- Fubini's theorem for `∫ f ∂_v ψ`. -/
theorem MemBV.integral_slice_testFunction (hf : Measurable f) (hfBV : MemBV Ω f) (ψ : 𝓓(Ω, ℝ)) :
    Integrable (fun y : W ↦ ∫ t, ψ (Φ (y, t)) * sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y)) ∧
      ∫ y : W, ∫ t, ψ (Φ (y, t)) * sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) =
        ∫ z, ψ z * polarExt Ω f z (sliceDir Φ) ∂(varPush Ω f) :=
  (hfBV.hasDirDeriv _).integral_slice_testFunction hΦ hf ψ

/-- **Disintegration of `D_v f`**: `D_v f (B) = ∫ Df^y (B^y) dy` for Borel sets `B`. -/
theorem MemBV.integral_slice_deriv (hf : Measurable f) (hfBV : MemBV Ω f) {B : Set E}
    (hB : MeasurableSet B) :
    Integrable (fun y : W ↦ ∫ t in {t | Φ (y, t) ∈ B}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y)) ∧
      ∫ y : W, ∫ t in {t | Φ (y, t) ∈ B}, sliceSign Ω Φ f y t ∂(sliceVar Ω Φ f y) =
        ∫ z in B, polarExt Ω f z (sliceDir Φ) ∂(varPush Ω f) :=
  (hfBV.hasDirDeriv _).integral_slice_deriv hΦ hf hB

/-- **The sign of the derivative of the slices**: for a.e. `y`, `Df^y = sign(ν_f v) |Df^y|`, with
the convention `sign 0 = 1`. -/
theorem MemBV.ae_sliceSign_eq (hf : Measurable f) (hfBV : MemBV Ω f) :
    ∀ᵐ y : W, ∀ᵐ t ∂(sliceVar Ω Φ f y), sliceSign Ω Φ f y t =
      if 0 ≤ polarExt Ω f (Φ (y, t)) (sliceDir Φ) then 1 else -1 :=
  (hfBV.hasDirDeriv _).ae_sliceSign_eq hΦ hf

/-- **Disintegration of `|D_v f|`**: `|D_v f| (B) = ∫ |Df^y| (B^y) dy` for Borel sets `B`, where
`|D_v f| = |ν_f v| |Df|`. -/
theorem MemBV.lintegral_sliceVar (hf : Measurable f) (hfBV : MemBV Ω f) {B : Set E}
    (hB : MeasurableSet B) :
    AEMeasurable (fun y : W ↦ sliceVar Ω Φ f y {t | Φ (y, t) ∈ B}) ∧
      ∫⁻ y : W, sliceVar Ω Φ f y {t | Φ (y, t) ∈ B} =
        ∫⁻ z in B, ‖polarExt Ω f z (sliceDir Φ)‖ₑ ∂(varPush Ω f) :=
  (hfBV.hasDirDeriv _).lintegral_sliceVar hΦ hf hB

/-- `∫ V(f^y, Ω^y) dy = |D_v f| (Ω)`. -/
theorem MemBV.lintegral_variation_slice (hf : Measurable f) (hfBV : MemBV Ω f) :
    ∫⁻ y : W, variation (sliceOpens Φ Ω y) (slice Φ f y) =
      ∫⁻ z, ‖polarExt Ω f z (sliceDir Φ)‖ₑ ∂(varPush Ω f) :=
  (hfBV.hasDirDeriv _).lintegral_variation_slice hΦ hf

end BV
