/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Fine.JumpModulus
import BV.Perimeter.SignedCoarea

/-!
# Fine properties of bounded `BV` functions: the jump part of `Df`

This is the main file of the directory `Fine/`, which contains the fine properties of bounded scalar
`BV` functions: the Federer–Vol'pert theorem (`Fine/FedererVolpert`), the levels `α ≤ β` and the
modulus of the jump part (`Fine/JumpModulus`), `S_f = {α < β}` (`Fine/Identification`). This file
identifies the direction of the jump part (`jumpDirection`, `lineDerivMeasure_jump`).

## Main declarations

* `lineDerivMeasure_jump`: on `Σ = {α < β}`,
  `D_v f ⌞ Σ (B) = c ∫_{B ∩ Σ} (β - α) ν_f v dμH[n-1]`.
* `jumpDirection`: on `{α < τ < β}` the polar density of `Df` is that of `1_{f > τ}`.
* `varPush_eq_smul_restrict_half`: `|D1_A| = c μH[n-1] ⌞ {density 1/2}`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem signedMeasure_eq_of_pairS_eq (s s' : SignedMeasure Ω)
    (h : ∀ ψ : 𝓓(Ω, ℝ), pairS s (fun x ↦ ψ x) = pairS s' (fun x ↦ ψ x)) : s = s' := by
  have h1 := Measure.toSignedMeasure_sub_eq_of_integral_testFunction_eq
    (μ := s.toJordanDecomposition.posPart) (ν := s.toJordanDecomposition.negPart)
    (μ' := s'.toJordanDecomposition.posPart) (ν' := s'.toJordanDecomposition.negPart) h
  have e1 : s.toJordanDecomposition.posPart.toSignedMeasure -
      s.toJordanDecomposition.negPart.toSignedMeasure = s :=
    s.toSignedMeasure_toJordanDecomposition
  have e2 : s'.toJordanDecomposition.posPart.toSignedMeasure -
      s'.toJordanDecomposition.negPart.toSignedMeasure = s' :=
    s'.toSignedMeasure_toJordanDecomposition
  rwa [e1, e2] at h1

theorem lineDerivMeasure_levelFun_eq_ind {f : E → ℝ} (hf : Measurable f) {t : ℝ}
    (hl : MemBV Ω (levelFun f t))
    (hi : MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) (v : E) :
    lineDerivMeasure Ω (levelFun f t) v =
      lineDerivMeasure Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) v := by
  refine signedMeasure_eq_of_pairS_eq _ _ fun ψ ↦ ?_
  have h1 := integral_mul_lineDeriv_eq_pairS hl ψ v
  have h2 := integral_mul_lineDeriv_eq_pairS hi ψ v
  set d : 𝓓(Ω, ℝ) := divCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) ψ) with hd
  have hdi : Integrable (fun x ↦ d x) :=
    d.continuous.integrable_of_hasCompactSupport d.hasCompactSupport
  have hindi : Integrable (fun x ↦ ({y | t < f y}.indicator (fun _ ↦ (1 : ℝ))) x * d x) := by
    refine hdi.bdd_mul (c := 1) ?_ ?_
    · exact (measurable_const.indicator (measurableSet_lt measurable_const hf)).aestronglyMeasurable
    · exact ae_of_all _ fun x ↦ by
        by_cases hx : t < f x <;> simp [Set.indicator, hx]
  have hz : ∫ x, d x = 0 := integral_divCLM_eq_zero _
  have : ∫ x, levelFun f t x * d x =
      ∫ x, ({y | t < f y}.indicator (fun _ ↦ (1 : ℝ))) x * d x := by
    have e : ∀ x, levelFun f t x * d x = ({y | t < f y}.indicator (fun _ ↦ (1 : ℝ))) x * d x -
        (if t < 0 then 1 else 0) * d x := by
      intro x
      by_cases h1 : t < f x <;> by_cases h2 : t < 0 <;>
        simp [levelFun, Set.indicator, h1, h2]
    simp_rw [e]
    rw [integral_sub hindi (hdi.const_mul _), integral_const_mul, hz, mul_zero, sub_zero]
  linarith

/-- The set of points of `Ω` where `A` has density `1/2`. -/
def halfSet (Ω : Opens E) (A : Set E) : Set E := {x | x ∈ (Ω : Set E) ∧ HasDensity (1 / 2) A x}

theorem measurableSet_halfSet {A : Set E} (hA : MeasurableSet A) [Nontrivial E] :
    MeasurableSet (halfSet Ω A) :=
  Ω.isOpen.measurableSet.inter (measurableSet_hasDensity hA _)

/-- `|D1_A| = c · μH[n-1] ⌞ {density 1/2}`. -/
theorem varPush_eq_smul_restrict_half {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) =
      ENNReal.ofReal (gaussGreenConst E) • (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]).restrict
        (halfSet Ω A) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  rw [varPush_eq_smul_restrict hA hf hp]
  congr 1
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  have hfed := (federer hA hf hp).2
  have hsub : reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) ⊆ halfSet Ω A :=
    (federer hA hf hp).1
  refine le_antisymm (measure_mono (inter_subset_inter_right _ hsub)) ?_
  calc μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (B ∩ halfSet Ω A)
      ≤ μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
          ((B ∩ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) ∪
            (halfSet Ω A \ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))) := by
        refine measure_mono ?_
        intro x ⟨hxB, hxM⟩
        by_cases hxR : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))
        · exact Or.inl ⟨hxB, hxR⟩
        · exact Or.inr ⟨hxM, hxR⟩
    _ ≤ _ := (measure_union_le _ _).trans (by
        have : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (halfSet Ω A \
          reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) = 0 := hfed
        rw [this, add_zero])

/-- `|D1_A|`-a.e. point lies in the reduced boundary and the normal is the polar density. -/
theorem ae_restrict_halfSet {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∀ᵐ x ∂(μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict (halfSet Ω A)),
      x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) ∧
        reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x =
          polarExt Ω (A.indicator fun _ ↦ (1 : ℝ)) x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have h := hf.ae_mem_reducedBoundary_varPush
  rw [varPush_eq_smul_restrict_half hA hf hp] at h
  have hc : ENNReal.ofReal (gaussGreenConst E) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact gaussGreenConst_pos
  exact (Measure.absolutelyContinuous_smul hc).ae_le h

/-- Gauss–Green for a set of finite perimeter, on a measurable set `S`:
`D_v 1_A (S) = c ∫_{S ∩ A^{1/2}} (polar density) v dμH[n-1]`. -/
theorem lineDerivMeasure_ind_eq {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) (v : E) {S : Set E}
    (hS : MeasurableSet S) :
    lineDerivMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) v (Subtype.val ⁻¹' S) =
      gaussGreenConst E * ∫ x in S ∩ halfSet Ω A, polarExt Ω (A.indicator fun _ ↦ (1 : ℝ)) x v
        ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have h1 := (hf.polarDensity_spec).2.2 v (measurable_subtype_coe hS)
  rw [h1]
  have h2 : ∫ z in Subtype.val ⁻¹' S, polarDensity Ω (A.indicator fun _ ↦ (1 : ℝ)) z v
        ∂(totalVariation Ω (A.indicator fun _ ↦ (1 : ℝ))) =
      ∫ x in S, polarExt Ω (A.indicator fun _ ↦ (1 : ℝ)) x v
        ∂(varPush Ω (A.indicator fun _ ↦ (1 : ℝ))) := by
    unfold varPush
    rw [measurableEmbedding_val.setIntegral_map
      (fun x ↦ polarExt Ω (A.indicator fun _ ↦ (1 : ℝ)) x v) S]
    refine setIntegral_congr_fun (measurable_subtype_coe hS) fun z _ ↦ ?_
    simp only [polarExt_coe]
  rw [h2, varPush_eq_smul_restrict_half hA hf hp, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal gaussGreenConst_pos.le, smul_eq_mul, Measure.restrict_restrict hS]

/-- The slice formula: for a good level `t` (non-exceptional), `D_v(levelFun f t)` on a measurable
`S ⊆ {α < τ < β}` is `c` times the integral of the polar density of `E_τ` over `S ∩ {α < t < β}`. -/
theorem levelFun_slice_eq (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {T : Set ℝ}
    (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) {τ : ℝ} (hτT : τ ∈ T)
    (v : E) {S : Set E} (hS : MeasurableSet S)
    (hSP : S ⊆ {x | x ∈ (Ω : Set E) ∧ levelAlpha T f x < τ ∧ τ < levelBeta T f x})
    {t : ℝ} (hl : MemBV Ω (levelFun f t))
    (hα0 : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (S ∩ {x | levelAlpha T f x = t}) = 0)
    (hβ0 : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (S ∩ {x | levelBeta T f x = t}) = 0) :
    lineDerivMeasure Ω (levelFun f t) v (Subtype.val ⁻¹' S) =
      gaussGreenConst E * ∫ x in {x | levelAlpha T f x < t ∧ t < levelBeta T f x} ∩ S,
        polarExt Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x v
        ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hk
  set α := levelAlpha T f with hα
  set β := levelBeta T f with hβ
  have hmeasE : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  have hindt := memBV_indicator_superlevel_of_levelFun hΩ hl
  have hN : μH[k] (levelNull Ω f T) = 0 := hausdorff_levelNull hf hTc hTBV hp
  rw [lineDerivMeasure_levelFun_eq_ind hf hl hindt,
    lineDerivMeasure_ind_eq (hmeasE t) hindt hp v hS]
  congr 1
  have hMt : MeasurableSet (halfSet Ω {y : E | t < f y}) := measurableSet_halfSet (hmeasE t)
  have hMτ : MeasurableSet (halfSet Ω {y : E | τ < f y}) := measurableSet_halfSet (hmeasE τ)
  have hSΩ : S ⊆ (Ω : Set E) := fun x hx ↦ (hSP hx).1
  -- `S ∩ halfSet =ᵐ S ∩ ∂* =ᵐ Q ∩ S`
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
  -- pointwise identification of the polar densities
  have ht1 := ae_restrict_halfSet (hmeasE t) hindt hp
  have hτ1 := ae_restrict_halfSet (hmeasE τ) (hTBV τ hτT) hp
  rw [ae_restrict_iff' hMt] at ht1
  rw [ae_restrict_iff' hMτ] at hτ1
  have hNae : ∀ᵐ x ∂μH[k], x ∉ levelNull Ω f T := by
    rw [ae_iff]; simpa using hN
  filter_upwards [ht1, hτ1, hNae] with x hxt hxτ hxN hxSM
  obtain ⟨hxS, hxM⟩ := hxSM
  obtain ⟨hxRt, hnt'⟩ := hxt hxM
  obtain ⟨hxΩ, hxα, hxβ⟩ := hSP hxS
  have tri := tri_of_not_mem_levelNull hxΩ hxN
  have hxRτ : x ∈ reducedBoundary Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) :=
    mem_RB_of_levels (RB := fun s ↦ reducedBoundary Ω ({y | s < f y}.indicator fun _ ↦ (1 : ℝ)))
      hM hTd (fun s hs ↦ tri s hs) hτT hxα hxβ
  have hxMτ : x ∈ halfSet Ω {y : E | τ < f y} :=
    ⟨hxΩ, hasDensity_half_of_mem_reducedBoundary (hmeasE τ) (hTBV τ hτT) hxRτ hp⟩
  obtain ⟨-, hnτ⟩ := hxτ hxMτ
  have hrn : reducedNormal Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) x =
      reducedNormal Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x := by
    rcases le_total t τ with h | h
    · exact (reducedNormal_eq_of_subset (hmeasE τ) (hmeasE t) (hTBV τ hτT) hindt
        (fun y hy ↦ lt_of_le_of_lt h hy) hxRτ hxRt hp).symm
    · exact reducedNormal_eq_of_subset (hmeasE t) (hmeasE τ) hindt (hTBV τ hτT)
        (fun y hy ↦ lt_of_le_of_lt h hy) hxRt hxRτ hp
  rw [← hnt', hrn, hnτ]

/-- The jump direction: on `{α < τ < β}`, the polar density of `Df` is that of `1_{f > τ}`. -/
theorem jumpDirection (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {T : Set ℝ}
    (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) {τ : ℝ} (hτT : τ ∈ T)
    (v : E) :
    ∀ᵐ x ∂(μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict
        {x | x ∈ (Ω : Set E) ∧ levelAlpha T f x < τ ∧ τ < levelBeta T f x}),
      polarExt Ω f x v = polarExt Ω ({y | τ < f y}.indicator fun _ ↦ (1 : ℝ)) x v := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hk
  set α := levelAlpha T f with hα
  set β := levelBeta T f with hβ
  have hαm : Measurable α := measurable_levelAlpha hTd hM hTc hf
  have hβm : Measurable β := measurable_levelBeta hTd hM hTc hf
  have hSig : MeasurableSet {x | α x < β x} := measurableSet_lt_levelAlpha_levelBeta hTd hM hTc hf
  have hQ : MeasurableSet {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1} :=
    measurableSet_levelAlpha_lt_lt_levelBeta hTd hM hTc hf
  have hmeasE : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  set ind : ℝ → E → ℝ := fun t ↦ {y : E | t < f y}.indicator fun _ ↦ (1 : ℝ) with hind
  have hfBV : MemBV Ω f := ⟨hfi, lt_top_iff_ne_top.2 hV⟩
  set P : Set E := {x | x ∈ (Ω : Set E) ∧ α x < τ ∧ τ < β x} with hPdef
  have hP : MeasurableSet P :=
    Ω.isOpen.measurableSet.inter ((measurableSet_lt hαm measurable_const).inter
      (measurableSet_lt measurable_const hβm))
  have hPS : P ⊆ (Ω : Set E) ∩ {x | α x < β x} := fun x hx ↦
    ⟨hx.1, (hx.2.1.trans hx.2.2)⟩
  set ρ := varPush Ω f with hρdef
  set c : ℝ := gaussGreenConst E with hc
  have hc0 : 0 < c := gaussGreenConst_pos
  -- (M2) density of `ρ` on `P`
  have hρ : ρ.restrict P = (μH[k].restrict P).withDensity
      (fun x ↦ ENNReal.ofReal c * ENNReal.ofReal (β x - α x)) := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.restrict_apply hB, withDensity_apply _ hB, Measure.restrict_restrict hB]
    have h := jumpModulus hΩ hf hM hfi hV hp hTc hTd hTBV (B := B ∩ P) (hB.inter hP)
    rw [inter_eq_left.2 (inter_subset_right.trans hPS)] at h
    rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hgm : Measurable (fun x ↦ ENNReal.ofReal c * ENNReal.ofReal (β x - α x)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (hβm.sub hαm))
  have hρfin : ∀ S : Set E, MeasurableSet S → S ⊆ P →
      ENNReal.ofReal c * ∫⁻ x in S, ENNReal.ofReal (β x - α x) ∂μH[k] < ∞ := by
    intro S hS hSP
    have h := jumpModulus hΩ hf hM hfi hV hp hTc hTd hTBV (B := S) hS
    rw [inter_eq_left.2 (hSP.trans hPS)] at h
    rw [← h]; exact measure_lt_top _ _
  -- the polar density of the level set `E_τ`, truncated
  set G : E → ℝ := fun x ↦ polarExt Ω (ind τ) x v with hG
  have hGm : Measurable G :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp
      (hTBV τ hτT).measurable_polarExt
  set Gc : E → ℝ := fun x ↦ max (-‖v‖) (min ‖v‖ (G x)) with hGc
  have hGcm : Measurable Gc := measurable_const.max (measurable_const.min hGm)
  have hGcb : ∀ x, |Gc x| ≤ ‖v‖ := by
    intro x
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith [norm_nonneg v]) (min_le_left _ _)
  have hN : μH[k] (levelNull Ω f T) = 0 := hausdorff_levelNull hf hTc hTBV hp
  have hMτ : MeasurableSet (halfSet Ω {y : E | τ < f y}) := measurableSet_halfSet (hmeasE τ)
  have hGcG : ∀ᵐ x ∂μH[k], x ∈ P → Gc x = G x := by
    have hτ1 := ae_restrict_halfSet (hmeasE τ) (hTBV τ hτT) hp
    rw [ae_restrict_iff' hMτ] at hτ1
    have hNae : ∀ᵐ x ∂μH[k], x ∉ levelNull Ω f T := by
      rw [ae_iff]; simpa using hN
    filter_upwards [hτ1, hNae] with x hx hxN hxP
    obtain ⟨hxΩ, hxα, hxβ⟩ := hxP
    have tri := tri_of_not_mem_levelNull hxΩ hxN
    have hxR : x ∈ reducedBoundary Ω (ind τ) :=
      mem_RB_of_levels (RB := fun s ↦ reducedBoundary Ω ({y | s < f y}.indicator fun _ ↦ (1 : ℝ)))
        hM hTd (fun s hs ↦ tri s hs) hτT hxα hxβ
    have hxM : x ∈ halfSet Ω {y : E | τ < f y} :=
      ⟨hxΩ, hasDensity_half_of_mem_reducedBoundary (hmeasE τ) (hTBV τ hτT) hxR hp⟩
    obtain ⟨-, hrn⟩ := hx hxM
    have hn1 := norm_reducedNormal hxR
    have hb : |G x| ≤ ‖v‖ := by
      rw [hG]; simp only
      rw [← hrn, ← Real.norm_eq_abs]
      calc ‖reducedNormal Ω (ind τ) x v‖ ≤ ‖reducedNormal Ω (ind τ) x‖ * ‖v‖ :=
            (reducedNormal Ω (ind τ) x).le_opNorm v
        _ = ‖v‖ := by rw [hn1, one_mul]
    rw [hGc]; simp only
    rw [min_eq_right (le_trans (le_abs_self _) hb), max_eq_right (by linarith [neg_abs_le (G x)])]
  have hB : ∀ S : Set E, MeasurableSet S → S ⊆ P →
      lineDerivMeasure Ω f v (Subtype.val ⁻¹' S) = ∫ x in S, Gc x ∂ρ := by
    intro S hS hSP
    have hsf := sigmaFinite_restrict_jump hΩ hf hM hp hTc hTd hTBV hS (hSP.trans hPS)
    set μS := μH[k].restrict S with hμS
    have : SFinite μS := inferInstance
    have hCα : {t : ℝ | 0 < μS {x | α x = t}}.Countable :=
      Measure.countable_meas_level_set_pos hαm
    have hCβ : {t : ℝ | 0 < μS {x | β x = t}}.Countable :=
      Measure.countable_meas_level_set_pos hβm
    set Φ : E → ℝ → ℝ := fun x t ↦ ({x | α x < t ∧ t < β x}).indicator Gc x with hΦ
    have hΦq : ∀ x t, Φ x t = {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1}.indicator
        (fun q ↦ Gc q.1) (x, t) := by
      intro x t; simp [hΦ, Set.indicator]
    have hΦm : Measurable (Function.uncurry Φ) := by
      have : Function.uncurry Φ = {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1}.indicator
          (fun q ↦ Gc q.1) := funext fun q ↦ hΦq q.1 q.2
      rw [this]; exact (hGcm.comp measurable_fst).indicator hQ
    have hQfin : (μS.prod (volume : Measure ℝ)) {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1} < ∞ := by
      rw [Measure.prod_apply hQ]
      have : ∀ x : E, (volume : Measure ℝ) (Prod.mk x ⁻¹' {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1}) =
          ENNReal.ofReal (β x - α x) := fun x ↦ by
        have : Prod.mk x ⁻¹' {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1} = Ioo (α x) (β x) := by
          ext t; simp
        rw [this, Real.volume_Ioo]
      simp_rw [this]
      have h := hρfin S hS hSP
      have hcE : ENNReal.ofReal c ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hc0
      by_contra hcon
      rw [not_lt, top_le_iff] at hcon
      rw [hμS] at hcon
      rw [show (∫⁻ x in S, ENNReal.ofReal (β x - α x) ∂μH[k]) = ⊤ from hcon,
        ENNReal.mul_top hcE] at h
      exact lt_irrefl _ h
    have hΦint : Integrable (Function.uncurry Φ) (μS.prod (volume : Measure ℝ)) := by
      refine Integrable.mono' (g := fun q ↦ ‖v‖ *
        {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1}.indicator (fun _ ↦ (1 : ℝ)) q) ?_
        hΦm.aestronglyMeasurable ?_
      · exact ((integrable_indicator_iff hQ).2
          (integrableOn_const hQfin.ne)).const_mul ‖v‖
      · refine ae_of_all _ fun q ↦ ?_
        obtain ⟨x, t⟩ := q
        simp only [Function.uncurry_apply_pair, hΦq]
        by_cases hq : (x, t) ∈ {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1}
        · simp only [Set.indicator_of_mem hq, mul_one, Real.norm_eq_abs]
          exact hGcb x
        · simp [Set.indicator_of_notMem hq]
    have hswap := integral_integral_swap hΦint
    have hinner : ∫ x, ∫ t, Φ x t ∂(volume : Measure ℝ) ∂μS =
        ∫ x in S, (β x - α x) * Gc x ∂μH[k] := by
      refine setIntegral_congr_fun hS fun x hx ↦ ?_
      obtain ⟨-, hxα, hxβ⟩ := hSP hx
      have : ∀ t, Φ x t = (Ioo (α x) (β x)).indicator (fun _ ↦ Gc x) t := fun t ↦ by
        by_cases ht : α x < t ∧ t < β x <;> simp [hΦ, Set.indicator, ht]
      simp_rw [this]
      rw [integral_indicator_const _ measurableSet_Ioo, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]
      simp [smul_eq_mul]
    have hA : MeasurableSet (Subtype.val ⁻¹' S : Set Ω) := measurable_subtype_coe hS
    rw [lineDerivMeasure_eq_integral_levelFun hf hfi hV v hA]
    have hae : ∀ᵐ t : ℝ, lineDerivMeasure Ω (levelFun f t) v (Subtype.val ⁻¹' S) =
        c * ∫ x, Φ x t ∂μS := by
      filter_upwards [ae_memBV_levelFun hf hfi hV, hCα.ae_notMem (volume : Measure ℝ),
        hCβ.ae_notMem (volume : Measure ℝ)] with t hl h1 h2
      have hα0 : μH[k] (S ∩ {x | α x = t}) = 0 := by
        have : μS {x | α x = t} = 0 := by
          by_contra h; exact h1 (pos_iff_ne_zero.2 h)
        have hm : MeasurableSet {x | α x = t} := hαm (measurableSet_singleton t)
        rwa [hμS, Measure.restrict_apply hm, inter_comm] at this
      have hβ0 : μH[k] (S ∩ {x | β x = t}) = 0 := by
        have : μS {x | β x = t} = 0 := by
          by_contra h; exact h2 (pos_iff_ne_zero.2 h)
        have hm : MeasurableSet {x | β x = t} := hβm (measurableSet_singleton t)
        rwa [hμS, Measure.restrict_apply hm, inter_comm] at this
      rw [levelFun_slice_eq hΩ hf hM hp hTc hTd hTBV hτT v hS hSP hl hα0 hβ0]
      congr 1
      have hQt : MeasurableSet {x | α x < t ∧ t < β x} :=
        (measurableSet_lt hαm measurable_const).inter (measurableSet_lt measurable_const hβm)
      have hΦt : ∫ x, Φ x t ∂μS = ∫ x in {x | α x < t ∧ t < β x} ∩ S, Gc x ∂μH[k] := by
        have : ∀ x, Φ x t = ({x | α x < t ∧ t < β x}).indicator Gc x := fun x ↦ rfl
        simp_rw [this]
        rw [hμS, setIntegral_indicator hQt, inter_comm]
      rw [hΦt]
      refine setIntegral_congr_ae (hQt.inter hS) ?_
      filter_upwards [hGcG] with x hx hxQS
      exact (hx (hSP hxQS.2)).symm
    rw [integral_congr_ae hae, integral_const_mul, ← hswap, hinner]
    -- the right-hand side
    have hρS : ρ.restrict S = (μH[k].restrict S).withDensity
        (fun x ↦ ENNReal.ofReal c * ENNReal.ofReal (β x - α x)) := by
      rw [← Measure.restrict_restrict_of_subset hSP, hρ, restrict_withDensity hS,
        Measure.restrict_restrict_of_subset hSP]
    have hlt : ∀ᵐ x ∂(μH[k].restrict S),
        ENNReal.ofReal c * ENNReal.ofReal (β x - α x) < ∞ :=
      ae_of_all _ fun x ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    change c * ∫ x in S, (β x - α x) * Gc x ∂μH[k] = ∫ x, Gc x ∂(ρ.restrict S)
    rw [hρS, integral_withDensity_eq_integral_toReal_smul hgm hlt, ← integral_const_mul]
    refine setIntegral_congr_ae hS ?_
    refine Eventually.of_forall fun x hxS ↦ ?_
    obtain ⟨-, hxα, hxβ⟩ := hSP hxS
    have hab : 0 ≤ β x - α x := by linarith
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le, ENNReal.toReal_ofReal hab, smul_eq_mul]
    ring
  -- conclusion
  have hpolm : Measurable (fun x ↦ polarExt Ω f x v) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hfBV.measurable_polarExt
  have hnorm := hfBV.ae_norm_polarExt
  have hhint : Integrable (fun x ↦ polarExt Ω f x v - Gc x) (ρ.restrict P) := by
    have : IsFiniteMeasure (ρ.restrict P) := inferInstance
    refine Integrable.mono' (integrable_const (‖v‖ + ‖v‖)) (hpolm.sub hGcm).aestronglyMeasurable ?_
    have hnorm' : ∀ᵐ x ∂(ρ.restrict P), ‖polarExt Ω f x‖ = 1 := ae_restrict_of_ae hnorm
    filter_upwards [hnorm'] with x hx
    rw [Real.norm_eq_abs]
    have h1 : |polarExt Ω f x v| ≤ ‖v‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖polarExt Ω f x v‖ ≤ ‖polarExt Ω f x‖ * ‖v‖ := (polarExt Ω f x).le_opNorm v
        _ = ‖v‖ := by rw [hx, one_mul]
    calc |polarExt Ω f x v - Gc x| ≤ |polarExt Ω f x v| + |Gc x| := abs_sub _ _
      _ ≤ ‖v‖ + ‖v‖ := add_le_add h1 (hGcb x)
  have hzero : (fun x ↦ polarExt Ω f x v - Gc x) =ᵐ[ρ.restrict P] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ ↦ hhint.integrableOn)
      fun s hs _ ↦ ?_
    rw [Measure.restrict_restrict hs]
    have hSs : MeasurableSet (s ∩ P) := hs.inter hP
    have hA1 := hfBV.lineDerivMeasure_preimage v hSs
    have hA2 := hB (s ∩ P) hSs inter_subset_right
    have hi1 : IntegrableOn (fun x ↦ polarExt Ω f x v) (s ∩ P) ρ := by
      refine Integrable.mono' (integrable_const ‖v‖) hpolm.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_of_ae hnorm] with x hx
      rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
      calc ‖polarExt Ω f x v‖ ≤ ‖polarExt Ω f x‖ * ‖v‖ := (polarExt Ω f x).le_opNorm v
        _ = ‖v‖ := by rw [hx, one_mul]
    have hi2 : IntegrableOn Gc (s ∩ P) ρ :=
      Integrable.mono' (integrable_const ‖v‖) hGcm.aestronglyMeasurable.restrict
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hGcb x)
    rw [integral_sub hi1 hi2, ← hA1, ← hA2, sub_self]
  -- back to `μH`
  have hac : (μH[k].restrict P) ≪ ρ.restrict P := by
    rw [hρ]
    refine withDensity_absolutelyContinuous' (hgm.aemeasurable) ?_
    refine (ae_restrict_iff' hP).2 (ae_of_all _ fun x hx ↦ ?_)
    obtain ⟨-, hxα, hxβ⟩ := hx
    have : 0 < β x - α x := by linarith
    exact mul_ne_zero (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hc0)
      (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact this)
  have h1 : ∀ᵐ x ∂(μH[k].restrict P), polarExt Ω f x v - Gc x = 0 := hac.ae_le hzero
  rw [ae_restrict_iff' hP] at h1 ⊢
  filter_upwards [h1, hGcG] with x hx hx2 hxP
  have := sub_eq_zero.1 (hx hxP)
  rw [this, hx2 hxP]

/-- **The jump part of `Df`** (bounded scalar case): for a Borel `B`,
`D_v f ⌞ Σ (B) = c ∫_{B ∩ Σ} (β - α) (polar density of `Df`) v dμH[n-1]`, where `Σ = {α < β}`. -/
theorem lineDerivMeasure_jump (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfi : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    {T : Set ℝ} (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) (v : E) {B : Set E}
    (hB : MeasurableSet B) :
    lineDerivMeasure Ω f v
        (Subtype.val ⁻¹' (B ∩ ((Ω : Set E) ∩ {x | levelAlpha T f x < levelBeta T f x}))) =
      gaussGreenConst E * ∫ x in B ∩ ((Ω : Set E) ∩ {x | levelAlpha T f x < levelBeta T f x}),
        (levelBeta T f x - levelAlpha T f x) * polarExt Ω f x v
        ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hk
  set α := levelAlpha T f with hα
  set β := levelBeta T f with hβ
  have hαm : Measurable α := measurable_levelAlpha hTd hM hTc hf
  have hβm : Measurable β := measurable_levelBeta hTd hM hTc hf
  have hSig : MeasurableSet {x | α x < β x} := measurableSet_lt_levelAlpha_levelBeta hTd hM hTc hf
  have hfBV : MemBV Ω f := ⟨hfi, lt_top_iff_ne_top.2 hV⟩
  set S := B ∩ ((Ω : Set E) ∩ {x | α x < β x}) with hSdef
  have hS : MeasurableSet S := hB.inter (Ω.isOpen.measurableSet.inter hSig)
  have hc0 : 0 < gaussGreenConst E := gaussGreenConst_pos
  have hgm : Measurable (fun x ↦ ENNReal.ofReal (gaussGreenConst E) * ENNReal.ofReal (β x - α x)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (hβm.sub hαm))
  rw [hfBV.lineDerivMeasure_preimage v hS]
  have hρS : (varPush Ω f).restrict S = (μH[k].restrict S).withDensity
      (fun x ↦ ENNReal.ofReal (gaussGreenConst E) * ENNReal.ofReal (β x - α x)) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
    have h := jumpModulus hΩ hf hM hfi hV hp hTc hTd hTBV (B := A ∩ S) (hA.inter hS)
    have e : (A ∩ S) ∩ ((Ω : Set E) ∩ {x | α x < β x}) = A ∩ S := by
      ext x; simp only [hSdef, mem_inter_iff]; tauto
    rw [e] at h
    rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, inter_comm A S]
  have hlt : ∀ᵐ x ∂(μH[k].restrict S),
      ENNReal.ofReal (gaussGreenConst E) * ENNReal.ofReal (β x - α x) < ∞ :=
    ae_of_all _ fun x ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  change ∫ x, polarExt Ω f x v ∂((varPush Ω f).restrict S) = _
  rw [hρS, integral_withDensity_eq_integral_toReal_smul hgm hlt, ← integral_const_mul]
  refine setIntegral_congr_fun hS fun x hx ↦ ?_
  have hab : 0 ≤ β x - α x := by have := hx.2.2; simp only [mem_ofPred_eq] at this; linarith
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le, ENNReal.toReal_ofReal hab, smul_eq_mul]
  ring

end BV
