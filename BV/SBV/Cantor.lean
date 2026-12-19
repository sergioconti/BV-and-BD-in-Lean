/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.SBV.Estimate

/-!
# The limit has no Cantor part

Under the hypotheses of Ambrosio's theorem (`f k ∈ SBV(Ω)`, `|f k| ≤ M`, `∫_Ω |∇f k|^q ≤ C` with
`q > 1`, `ℋ^{n-1}(S_{f k}) ≤ C`, `f k → g` in `L¹_loc(Ω)`, `|Ω| < ∞`), `g ∈ SBV(Ω)`.

## Proof

`g ∈ BV` by the basic estimate with `φ` the truncation at `±M`. For `ε > 0` let
`φ₁ = ε sin(·/ε)`, `φ₂ = ε cos(·/ε) - ε`: `|φ₁'| + |φ₂'| ≥ 1` and the oscillations are `≤ 2ε`.
`|D^c g|` is carried by the Lebesgue-null set `N = singSet Ω g`; for every open `U ⊆ Ω` with
`N ⊆ U`, `|D^c g|(Ω) = |D^c g|(U) ≤ |D^c(φ₁ ∘ g)|(U) + |D^c(φ₂ ∘ g)|(U) ≤
|D(φ₁ ∘ g)|(U) + |D(φ₂ ∘ g)|(U)`, and the basic estimate with `|U| → 0` gives
`|D^c g|(Ω) ≤ 4κεC`. Let `ε → 0`.

## Main declarations

* `ae_abs_le_of_tendsto`, `memBV_of_tendsto`, `isSBV_of_tendsto`.
* Auxiliary: `rescale_props` (the functions `ε ψ(·/ε) - ε ψ(0)`),
  `one_le_enorm_cos_add_enorm_sin`.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-! ### Auxiliary functions -/

/-- The rescaled function `ε ψ(·/ε) - ε ψ(0)` (used for `ψ = sin, cos`) is `1`-Lipschitz,
vanishes at `0`, has oscillation at most `2ε`, and derivative `ψ'(·/ε)`. -/
theorem rescale_props {ψ ψ' : ℝ → ℝ} (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hb : ∀ t, |ψ t| ≤ 1)
    (hb' : ∀ t, |ψ' t| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 1 (fun t ↦ ε * ψ (t / ε) - ε * ψ 0) ∧
      (fun t ↦ ε * ψ (t / ε) - ε * ψ 0) 0 = 0 ∧
      (∀ s t, |(fun t ↦ ε * ψ (t / ε) - ε * ψ 0) s - (fun t ↦ ε * ψ (t / ε) - ε * ψ 0) t| ≤
        2 * ε) ∧
      ∀ t, deriv (fun t ↦ ε * ψ (t / ε) - ε * ψ 0) t = ψ' (t / ε) := by
  have hd : ∀ t, HasDerivAt (fun t ↦ ε * ψ (t / ε) - ε * ψ 0) (ψ' (t / ε)) t := fun t ↦ by
    have := (((hψ (t / ε)).comp t ((hasDerivAt_id t).div_const ε)).const_mul ε).sub_const
      (ε * ψ 0)
    convert this using 1
    · rfl
    · field_simp
  refine ⟨lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hd t).differentiableAt) fun t ↦ ?_,
    by simp, fun s t ↦ ?_, fun t ↦ (hd t).deriv⟩
  · rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact hb' _
  · simp only [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hε]
    have := (abs_sub (ψ (s / ε)) (ψ (t / ε))).trans (add_le_add (hb _) (hb _))
    nlinarith

/-- `|cos t| + |sin t| ≥ 1`. -/
theorem one_le_enorm_cos_add_enorm_sin (t : ℝ) : 1 ≤ ‖Real.cos t‖ₑ + ‖-Real.sin t‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _)
    (abs_nonneg _), ← ENNReal.ofReal_one, abs_neg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.abs_cos_le_one t
  have h2 := Real.abs_sin_le_one t
  have h3 := Real.sin_sq_add_cos_sq t
  have h4 : Real.cos t ^ 2 = |Real.cos t| ^ 2 := (sq_abs _).symm
  have h5 : Real.sin t ^ 2 = |Real.sin t| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]

variable {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
  (hΩ : volume (Ω : Set E) ≠ ∞) {q : ℝ} (hq : 1 < q) {M : ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
  {f : ℕ → E → ℝ} {g : E → ℝ} (hfm : ∀ k, Measurable (f k)) (hgm : Measurable g)
  (hS : ∀ k, IsSBV Ω (f k)) (hM : ∀ k x, |f k x| ≤ M)
  (hgrad : ∀ k, ∫⁻ x in (Ω : Set E), ‖derivDensityExt Ω (f k) x‖ₑ ^ q ≤ C)
  (hjump : ∀ k, μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' approxDiscSetIn Ω (f k)) ≤ C)
  (hlim : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun k ↦ ∫⁻ x in K, ‖f k x - g x‖ₑ) atTop (𝓝 0))

section Limit

include hp hΩ hq hC hfm hgm hS hM hgrad hjump hlim

omit hp hΩ hq hC hfm hS hgrad hjump in
/-- The limit is bounded by `M` almost everywhere in `Ω`. -/
theorem ae_abs_le_of_tendsto : ∀ᵐ x ∂(volume.restrict (Ω : Set E)), |g x| ≤ M := by
  rw [← iUnion_exhaust (Ω := Ω), ae_restrict_iUnion_iff]
  intro n
  have hK := isCompact_exhaust (Ω := Ω) n
  have hle : ∫⁻ x in exhaust Ω n, ENNReal.ofReal (|g x| - M) ≤ 0 :=
    ge_of_tendsto' (hlim _ hK (exhaust_subset n)) fun k ↦ lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have := abs_sub_abs_le_abs_sub (g x) (f k x)
      rw [abs_sub_comm] at this
      linarith [hM k x]
  have h0 := (lintegral_eq_zero_iff (hgm.abs.sub_const M).ennreal_ofReal).1 (le_zero_iff.1 hle)
  filter_upwards [h0] with x hx
  simpa [sub_nonpos] using hx

/-- The limit is in `BV(Ω)`. -/
theorem memBV_of_tendsto : MemBV Ω g := by
  have hgM := ae_abs_le_of_tendsto hgm hM hlim
  refine ⟨Measure.integrableOn_of_bounded hΩ hgm.aestronglyMeasurable hgM, ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  set φ : ℝ → ℝ := fun t ↦ max (-M) (min M t) with hφdef
  have hφ : LipschitzWith 1 φ := (LipschitzWith.id.const_min M).const_max (-M)
  have hφb : ∀ t, |φ t| ≤ M := fun t ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hc : ∀ s t, |φ s - φ t| ≤ 2 * M := fun s t ↦ by
    have := (abs_sub (φ s) (φ t)).trans (add_le_add (hφb s) (hφb t))
    linarith
  have hφg : φ ∘ g =ᵐ[volume.restrict Ω] g := hgM.mono fun x hx ↦ by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    simp [hφdef, min_eq_right h2, max_eq_right h1]
  rw [← variation_congr_ae hφg]
  refine (variation_comp_le hp hfm hgm hS hlim hφ (Or.inr hΩ) hc hq hgrad le_rfl).trans_lt ?_
  have hq0 : 0 < q := by linarith
  have h1 : C ^ (1 / q) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hC
  have h2 : volume (Ω : Set E) ^ (1 - 1 / q) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 ((div_le_one hq0).2 hq.le)) hΩ
  have h3 : liminf (fun k ↦ μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
      (Subtype.val '' approxDiscSetIn Ω (f k) ∩ Ω)) atTop < ∞ :=
    (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦
      (measure_mono inter_subset_left).trans (hjump k))).trans_lt hC.lt_top
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) h1) h2,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3⟩

/-- **The limit is in `SBV`.** -/
theorem isSBV_of_tendsto : IsSBV Ω g := by
  have hg := memBV_of_tendsto hp hΩ hq hC hfm hgm hS hM hgrad hjump hlim
  refine ⟨hg, ?_⟩
  rw [← VectorMeasure.variation_eq_zero (V := E →L[ℝ] ℝ), ← Measure.measure_univ_eq_zero]
  set μc := (derivCantor Ω g).variation (V := E →L[ℝ] ℝ) with hμc
  have hSm := measurableSet_singSet (Ω := Ω) g
  -- `|D^c g|` is carried by the Lebesgue-null set `singSet Ω g`
  have hSc : μc (singSet Ω g)ᶜ = 0 := by
    rw [hμc, derivCantor, VectorMeasure.variation_restrict hg.measurableSet_approxDiscSetIn.compl,
      Measure.restrict_apply hSm.compl]
    exact measure_mono_null inter_subset_left (variation_derivSing_singSet_compl g)
  have hSnull : volume (Subtype.val '' singSet Ω g : Set E) = 0 := by
    exact ((MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).comap_apply volume _).symm.trans
      (leb_singSet g)
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hq0 : 0 < q := by linarith
  have hr : 0 < 1 - 1 / q := sub_pos.2 ((div_lt_one hq0).2 hq)
  have h1 : C ^ (1 / q) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC).ne
  -- the basic estimate for the Cantor part of `φ ∘ g` on an open `U ⊆ Ω`
  have hbound : ∀ {φ : ℝ → ℝ} {ε : ℝ}, LipschitzWith 1 φ → φ 0 = 0 →
      (∀ s t, |φ s - φ t| ≤ 2 * ε) → ∀ {U : Opens E}, U ≤ Ω →
      (derivCantor Ω (φ ∘ g)).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' (U : Set E)) ≤
        C ^ (1 / q) * volume (U : Set E) ^ (1 - 1 / q) +
          ENNReal.ofReal (gaussGreenConst E * (2 * ε)) * C := by
    intro φ ε hφ h0 hc U hU
    refine (variation_derivCantor_le_totalVariation _ _).trans ?_
    rw [(hg.comp_lipschitz hφ h0 hgm).totalVariation_eq_variation_of_le hU]
    refine (variation_comp_le hp hfm hgm hS hlim hφ (Or.inl h0) hc hq hgrad hU).trans ?_
    simp only [ENNReal.coe_one, one_mul]
    gcongr
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦
      (measure_mono inter_subset_left).trans (hjump k))
  have key : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → μc univ ≤
      2 * (C ^ (1 / q) * δ ^ (1 - 1 / q)) +
        2 * (ENNReal.ofReal (gaussGreenConst E * (2 * ε)) * C) := by
    intro ε hε δ hδ
    obtain ⟨U, hSU, hUo, hUδ⟩ := Set.exists_isOpen_lt_of_lt _ δ (hSnull ▸ hδ)
    let U' : Opens E := ⟨U ∩ Ω, hUo.inter Ω.isOpen⟩
    have hU' : U' ≤ Ω := inter_subset_right
    have hA : MeasurableSet (Subtype.val ⁻¹' (U' : Set E) : Set Ω) :=
      (U'.isOpen.preimage continuous_subtype_val).measurableSet
    have hSA : singSet Ω g ⊆ Subtype.val ⁻¹' (U' : Set E) := fun x hx ↦ ⟨hSU ⟨x, hx, rfl⟩, x.2⟩
    have hvol : volume (U' : Set E) ^ (1 - 1 / q) ≤ δ ^ (1 - 1 / q) :=
      ENNReal.rpow_le_rpow ((measure_mono inter_subset_left).trans hUδ.le) hr.le
    obtain ⟨hL₁, h0₁, hc₁, hd₁⟩ :=
      rescale_props Real.hasDerivAt_sin Real.abs_sin_le_one Real.abs_cos_le_one hε
    obtain ⟨hL₂, h0₂, hc₂, hd₂⟩ := rescale_props Real.hasDerivAt_cos Real.abs_cos_le_one
      (fun t ↦ (abs_neg _).trans_le (Real.abs_sin_le_one t)) hε
    set φ₁ := fun t ↦ ε * Real.sin (t / ε) - ε * Real.sin 0 with hφ₁
    set φ₂ := fun t ↦ ε * Real.cos (t / ε) - ε * Real.cos 0 with hφ₂
    have hm : Measurable fun x : Ω ↦ ‖deriv φ₁ (apLiminf g x)‖ₑ := by
      simp only [hd₁]
      exact ((Real.continuous_cos.comp (continuous_id.div_const ε)).measurable.comp
        ((measurable_apLiminf hgm).comp measurable_subtype_coe)).eNorm
    calc μc univ ≤ μc (singSet Ω g) + μc (singSet Ω g)ᶜ := by
          rw [← union_compl_self (singSet Ω g)]
          exact measure_union_le _ _
      _ = μc (singSet Ω g) := by rw [hSc, add_zero]
      _ ≤ μc (Subtype.val ⁻¹' (U' : Set E)) := measure_mono hSA
      _ = ∫⁻ _ in Subtype.val ⁻¹' (U' : Set E), 1 ∂μc := (setLIntegral_one _).symm
      _ ≤ ∫⁻ x in Subtype.val ⁻¹' (U' : Set E),
          (‖deriv φ₁ (apLiminf g x)‖ₑ + ‖deriv φ₂ (apLiminf g x)‖ₑ) ∂μc :=
          lintegral_mono fun x ↦ by
            simp only [hd₁, hd₂]
            exact one_le_enorm_cos_add_enorm_sin _
      _ = (derivCantor Ω (φ₁ ∘ g)).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' (U' : Set E)) +
          (derivCantor Ω (φ₂ ∘ g)).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' (U' : Set E)) := by
        rw [lintegral_add_left hm, variation_derivCantor_comp hgm hg hp hL₁ (Or.inl h0₁) hA,
          variation_derivCantor_comp hgm hg hp hL₂ (Or.inl h0₂) hA]
      _ ≤ _ := add_le_add (hbound hL₁ h0₁ hc₁ hU') (hbound hL₂ h0₂ hc₂ hU')
      _ ≤ _ := by
        rw [show ∀ a b : ℝ≥0∞, 2 * a + 2 * b = (a + b) + (a + b) from fun a b ↦ by ring]
        gcongr
  -- let `ε = δ = 1 / (m + 1) → 0`
  set u : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1) with hu
  have hu0 : ∀ m, 0 < u m := fun m ↦ by positivity
  have hut : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ : Tendsto (fun m ↦ ENNReal.ofReal (u m)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hut
  have T1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
    ((ENNReal.continuous_rpow_const (y := 1 - 1 / q)).tendsto 0 |>.comp hδ) (Or.inr h1))
    (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  have T2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
    ((tendsto_const_nhds (x := gaussGreenConst E)).mul (tendsto_const_nhds (x := (2 : ℝ)).mul hut)))
    (Or.inr hC)) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
  have hT := T1.add T2
  rw [ENNReal.zero_rpow_of_pos hr] at hT
  simp only [mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero] at hT
  exact le_zero_iff.1 (ge_of_tendsto' hT fun m ↦
    key _ (hu0 m) _ (ENNReal.ofReal_pos.2 (hu0 m)))

end Limit

end BV
