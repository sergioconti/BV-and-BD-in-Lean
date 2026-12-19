/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.Compose
import BV.Chain.Diffuse
import BV.Chain.Jump
import BV.Fine.Identification

/-!
# Vol'pert's chain rule

For a bounded `f ∈ BV(Ω)` on a bounded open `Ω` and a Lipschitz `φ : ℝ → ℝ` with `φ 0 = 0`,
`D(φ ∘ f) = φ'(f̃) Df ⌞ (Ω ∖ S_f) + c (φ(f⁺) - φ(f⁻)) ν_f μH[n-1] ⌞ S_f`,
where `f̃ = f⁻ = f⁺` is the approximate limit off `S_f`, `f⁻ ≤ f⁺` are the approximate lower and
upper limits, `ν_f` is the polar density of `Df` and `c = gaussGreenConst E`.
On `ℝⁿ`, `c μH[n-1] = 𝓗^{n-1}`. Here `φ' = deriv φ`, which is a derivative only almost
everywhere (Rademacher). The formula holds with this fixed Borel representative.

The approximate lower and upper limits are
`apLiminf f x = sup {t | {f > t} has density 1 at x}` and
`apLimsup f x = inf {t | {f > t} has density 0 at x}`.

## Main declarations

* `apLiminf`, `apLimsup`, `hasApproxLimit_apLiminf`.
* `lineDerivMeasure_comp_eq_levels`: the chain rule in terms of `levelAlpha T f`, `levelBeta T f`.
* `lineDerivMeasure_comp_eq_of_bounded`: **Vol'pert's chain rule**.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-! ### Approximate lower and upper limits -/

/-- The approximate lower limit `f⁻(x) = sup {t | {f > t} has density 1 at x}`. -/
def apLiminf (f : E → ℝ) (x : E) : ℝ := levelAlpha univ f x

/-- The approximate upper limit `f⁺(x) = inf {t | {f > t} has density 0 at x}`. -/
def apLimsup (f : E → ℝ) (x : E) : ℝ := levelBeta univ f x

section Limits

variable [Nontrivial E] {f : E → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) {T : Set ℝ} (hT : Dense T)
  (x : E)
include hM hT

/-- For bounded `f` and dense `T`, `levelAlpha T f = f⁻`. -/
theorem levelAlpha_eq_apLiminf : levelAlpha T f x = apLiminf f x := by
  obtain ⟨hne, hbdd⟩ := levelAlpha_bounds (x := x) hM hT
  obtain ⟨hneU, hbddU⟩ := levelAlpha_bounds (x := x) hM (T := univ) dense_univ
  refine le_antisymm (csSup_le_csSup hbddU hne fun t ht ↦ ⟨mem_univ t, ht.2⟩) ?_
  refine csSup_le hneU fun s hs ↦ ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨t, htT, ht⟩ := hT.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hlt)
  have hd : HasDensity 1 {y : E | t < f y} x := by
    have h := hs.2
    rw [hasDensity_iff_ratioD] at h ⊢
    exact tendsto_ratioD_mono_one (goodFam_closedBall x) (fun y hy ↦ lt_trans ht.2 hy) h
  exact absurd (le_csSup hbdd ⟨htT, hd⟩) (not_le.2 ht.1)

/-- For bounded `f` and dense `T`, `levelBeta T f = f⁺`. -/
theorem levelBeta_eq_apLimsup : levelBeta T f x = apLimsup f x := by
  obtain ⟨hne, hbdd⟩ := levelBeta_bounds (x := x) hM hT
  obtain ⟨hneU, hbddU⟩ := levelBeta_bounds (x := x) hM (T := univ) dense_univ
  refine le_antisymm ?_ (csInf_le_csInf hbddU hne fun t ht ↦ ⟨mem_univ t, ht.2⟩)
  refine le_csInf hneU fun s hs ↦ ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨t, htT, ht⟩ := hT.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hlt)
  have hd : HasDensity 0 {y : E | t < f y} x := by
    have h := hs.2
    rw [hasDensity_iff_ratioD] at h ⊢
    exact tendsto_ratioD_mono_zero (goodFam_closedBall x) (fun y hy ↦ lt_trans ht.1 hy) h
  exact absurd (csInf_le hbdd ⟨htT, hd⟩) (not_le.2 ht.2)

end Limits

/-- For bounded measurable `f`, `S_f = {f⁻ < f⁺}`. -/
theorem mem_approxDiscSet_iff_apLiminf_lt [Nontrivial E] {f : E → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {x : E} : x ∈ approxDiscSet f ↔ apLiminf f x < apLimsup f x :=
  mem_approxDiscSet_iff (T := univ) hM dense_univ hf

/-- Off `S_f`, the approximate lower limit is the approximate limit. -/
theorem hasApproxLimit_apLiminf [Nontrivial E] {f : E → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {x : E} (hx : x ∉ approxDiscSet f) :
    HasApproxLimit f x (apLiminf f x) := by
  have hle : apLiminf f x ≤ apLimsup f x := levelAlpha_le_levelBeta (x := x) hM dense_univ
  have heq : apLiminf f x = apLimsup f x :=
    le_antisymm hle (not_lt.1 fun h ↦ hx ((mem_approxDiscSet_iff_apLiminf_lt hf hM).2 h))
  obtain ⟨hne1, -⟩ := levelAlpha_bounds (x := x) hM (T := univ) dense_univ
  obtain ⟨hne0, -⟩ := levelBeta_bounds (x := x) hM (T := univ) dense_univ
  refine hasApproxLimit_of_levelDensity hf hM dense_univ x _ ?_ ?_
  · intro t _ ht
    obtain ⟨s, ⟨-, hs⟩, hts⟩ := exists_lt_of_lt_csSup hne1 ht
    rw [hasDensity_iff_ratioD] at hs
    exact tendsto_ratioD_mono_one (goodFam_closedBall x) (fun y hy ↦ lt_trans hts hy) hs
  · intro t _ ht
    rw [heq] at ht
    obtain ⟨s, ⟨-, hs⟩, hst⟩ := exists_lt_of_csInf_lt hne0 ht
    rw [hasDensity_iff_ratioD] at hs
    exact tendsto_ratioD_mono_zero (goodFam_closedBall x) (fun y hy ↦ lt_trans hst hy) hs

/-! ### The chain rule -/

/-- `∫_{(a, b)} φ' = φ b - φ a` for Lipschitz `φ` and `a ≤ b`. -/
theorem setIntegral_Ioo_deriv_eq_sub {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in Ioo a b, deriv φ t = φ b - φ a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact (hφ.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval.integral_deriv_eq_sub

/-- **Chain rule**, in terms of the level functions `α = levelAlpha T f`, `β = levelBeta T f`:
`D_v (φ ∘ f)(B) = ∫_{B ∩ Ω ∖ Σ} φ'(α) ν_f v d|Df| + c ∫_{B ∩ Σ} (φ β - φ α) ν_f v dμH[n-1]`,
`Σ = Ω ∩ {α < β}`. -/
theorem lineDerivMeasure_comp_eq_levels (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfi : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    {T : Set ℝ} (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)))
    {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (h0 : φ 0 = 0) (v : E) {B : Set E}
    (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ f) v (Subtype.val ⁻¹' B) =
      ∫ x in B ∩ ((Ω : Set E) \ {x | levelAlpha T f x < levelBeta T f x}),
          deriv φ (levelAlpha T f x) * polarExt Ω f x v ∂(varPush Ω f) +
        gaussGreenConst E * ∫ x in B ∩ ((Ω : Set E) ∩ {x | levelAlpha T f x < levelBeta T f x}),
          (φ (levelBeta T f x) - φ (levelAlpha T f x)) * polarExt Ω f x v
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hfBV : MemBV Ω f := ⟨hfi, lt_top_iff_ne_top.2 hV⟩
  have hSig : MeasurableSet {x | levelAlpha T f x < levelBeta T f x} :=
    measurableSet_lt_levelAlpha_levelBeta hTd hM hTc hf
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  set S₁ := B ∩ ((Ω : Set E) \ {x | levelAlpha T f x < levelBeta T f x}) with hS₁
  set S₂ := B ∩ ((Ω : Set E) ∩ {x | levelAlpha T f x < levelBeta T f x}) with hS₂
  have hm₁ : MeasurableSet S₁ := hB.inter (hΩm.diff hSig)
  have hm₂ : MeasurableSet S₂ := hB.inter (hΩm.inter hSig)
  have hunion : (Subtype.val ⁻¹' B : Set Ω) = Subtype.val ⁻¹' S₁ ∪ Subtype.val ⁻¹' S₂ := by
    ext ⟨x, hx⟩
    simp only [hS₁, hS₂, mem_preimage, mem_union, mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    tauto
  have hdisj : Disjoint (Subtype.val ⁻¹' S₁ : Set Ω) (Subtype.val ⁻¹' S₂) := by
    refine Disjoint.preimage _ (disjoint_left.2 fun x hx₁ hx₂ ↦ hx₁.2.2 hx₂.2.2)
  have hb : ∀ t, |deriv φ t| ≤ K := fun t ↦ norm_deriv_le_of_lipschitz hφ
  rw [hunion,
    VectorMeasure.of_union hdisj (measurable_subtype_coe hm₁) (measurable_subtype_coe hm₂),
    lineDerivMeasure_comp_eq_integral hφ h0 hf hfBV v (measurable_subtype_coe hm₁),
    lineDerivMeasure_comp_eq_integral hφ h0 hf hfBV v (measurable_subtype_coe hm₂),
    integral_mul_lineDerivMeasure_levelFun_diffuse hΩ hf hM hp hTc hTd hfi hV (measurable_deriv φ)
      hb v hm₁ inter_subset_right,
    integral_mul_lineDerivMeasure_levelFun_jump hΩ hf hM hfi hV hp hTc hTd hTBV (measurable_deriv φ)
      hb v hm₂ inter_subset_right]
  congr 2
  refine setIntegral_congr_fun hm₂ fun x hx ↦ ?_
  rw [setIntegral_Ioo_deriv_eq_sub hφ hx.2.2.out.le]

/-- **Vol'pert's chain rule.** For a bounded `f ∈ BV(Ω)` on a bounded open `Ω`, a Lipschitz
`φ : ℝ → ℝ` with `φ 0 = 0` and a Borel set `B`,
`D_v (φ ∘ f)(B) = ∫_{B ∩ Ω ∖ S_f} φ'(f̃) ν_f v d|Df|
  + c ∫_{B ∩ Ω ∩ S_f} (φ(f⁺) - φ(f⁻)) ν_f v dμH[n-1]`,
with `f̃ = f⁻ = apLiminf f` the approximate limit off `S_f` (`hasApproxLimit_apLiminf`),
`f⁺ = apLimsup f`, `ν_f = polarExt Ω f` and `c = gaussGreenConst E`. -/
theorem lineDerivMeasure_comp_eq_of_bounded (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfBV : MemBV Ω f) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (h0 : φ 0 = 0) (v : E) {B : Set E} (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ f) v (Subtype.val ⁻¹' B) =
      ∫ x in B ∩ ((Ω : Set E) \ approxDiscSet f),
          deriv φ (apLiminf f x) * polarExt Ω f x v ∂(varPush Ω f) +
        gaussGreenConst E * ∫ x in B ∩ ((Ω : Set E) ∩ approxDiscSet f),
          (φ (apLimsup f x) - φ (apLiminf f x)) * polarExt Ω f x v
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨T, hTc, hTd, hTBV⟩ := exists_countable_dense_good_levels hΩ hf hfBV.1 hfBV.2.ne
  have hset : {x | levelAlpha T f x < levelBeta T f x} = approxDiscSet f := by
    ext x; exact (mem_approxDiscSet_iff hM hTd hf).symm
  have hα : levelAlpha T f = apLiminf f := funext (levelAlpha_eq_apLiminf hM hTd)
  have hβ : levelBeta T f = apLimsup f := funext (levelBeta_eq_apLimsup hM hTd)
  have h := lineDerivMeasure_comp_eq_levels hΩ hf hM hfBV.1 hfBV.2.ne hp hTc hTd hTBV hφ h0 v hB
  rwa [hset, hα, hβ] at h

end BV
