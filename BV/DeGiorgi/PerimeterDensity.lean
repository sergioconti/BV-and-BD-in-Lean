/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.BlowUp

/-!
# Blow-up pairings: full-family limit, monotonicity, scaling

`halfSpacePairing ν e ψ = -∫ 1_{ν>0} ∂_eψ`. For `x ∈ ∂*1_A`,
`blowupPairing ψ r → halfSpacePairing ν_x e ψ` as `r → 0⁺` (`ν_x e = 1`), by the pairing identity
and the blow-up theorem.

## Main declarations

* `halfSpacePairing`, `halfSpaceDensity`: the pairing `Λ` and the density `Θ(ν)` of the
  half-space `{ν > 0}`.
* `blowupPairing_tendsto_halfSpace`: the limit above.
* `blowupPairing_mono`, `blowupPairing_scale`: monotonicity in `ψ` and scaling.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- `Λ(ψ) = -∫ 1_{ν>0} ∂_eψ`. -/
def halfSpacePairing (ν : E →L[ℝ] ℝ) (e : E) (ψ : E → ℝ) : ℝ :=
  -∫ y, ({y | 0 < ν y} : Set E).indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y e

/-- Smooth compactly supported cutoffs `≥ 1_{B_1}`. -/
def IsCutoff (ψ : E → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ y, 0 ≤ ψ y) ∧
    ∀ y ∈ ball (0 : E) 1, 1 ≤ ψ y

/-- The density of the half-space `{ν > 0}` (infimum of `Λ` over cutoffs). -/
def halfSpaceDensity (ν : E →L[ℝ] ℝ) (e : E) : ℝ :=
  ⨅ ψ : {ψ : E → ℝ // IsCutoff ψ}, halfSpacePairing ν e ψ.1

theorem integrable_dilate_totalVariation (f : E → ℝ) (x : E) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (r : ℝ) :
    Integrable (fun z : Ω ↦ ψ (r⁻¹ • ((z : E) - x))) (totalVariation Ω f) := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψc
  refine Integrable.of_bound ?_ M (Eventually.of_forall fun z ↦ hM _)
  exact (hψ.comp (continuous_const.smul
    (continuous_subtype_val.sub continuous_const))).aestronglyMeasurable

theorem lineDeriv_continuous_of_contDiff {ψ : E → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (v : E) :
    Continuous (fun y ↦ lineDeriv ℝ ψ y v) ∧ HasCompactSupport (fun y ↦ lineDeriv ℝ ψ y v) := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hfun : (fun y ↦ lineDeriv ℝ ψ y v) = fun y ↦ fderiv ℝ ψ y v := by
    funext y; exact (hd y).lineDeriv_eq_fderiv
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (hψ.continuous_fderiv (by simp))
  · exact (hψc.fderiv (𝕜 := ℝ)).comp_left (g := fun T : E →L[ℝ] ℝ ↦ T v) (by simp)

/-- Filter version of `tendsto_integral_indicator_mul` along `r → 0⁺` for blow-ups. -/
theorem tendsto_integral_blowupSet_mul {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) (g : E → ℝ)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    Tendsto (fun r : ℝ ↦ ∫ y, (blowupSet A x r).indicator (fun _ ↦ (1 : ℝ)) y * g y) (𝓝[>] 0)
      (𝓝 (∫ y, ({y | 0 < reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x y} : Set E).indicator
        (fun _ ↦ (1 : ℝ)) y * g y)) := by
  refine Filter.tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hH : MeasurableSet ({y | 0 < reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x y} : Set E) :=
    (isOpen_lt continuous_const (reducedNormal Ω _ x).continuous).measurableSet
  refine tendsto_integral_indicator_mul (S := fun k ↦ blowupSet A x (u k))
    (fun k ↦ measurableSet_blowupSet hA _ _) hH g hg hgs fun R ↦ ?_
  have h := (blowup_tendsto_halfSpace hA hf hx hp R).comp hu
  refine h.congr fun k ↦ ?_
  exact (lintegral_enorm_indicator_sub (measurableSet_blowupSet hA _ _) hH R).symm

theorem blowupPairing_tendsto_halfSpace {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {e : E}
    (he : reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x e = 1) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun r ↦ blowupPairing Ω (A.indicator fun _ ↦ (1 : ℝ)) x ψ r) (𝓝[>] 0)
      (𝓝 (halfSpacePairing (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) e ψ)) := by
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨R, hR⟩ : ∃ R, tsupport ψ ⊆ ball 0 R := hψc.isCompact.isBounded.subset_ball 0
  have h1 := blowup_pairing_tendsto hA hf hx ψ hψ hR e
  obtain ⟨hg, hgs⟩ := lineDeriv_continuous_of_contDiff hψ hψc e
  have h2 := tendsto_integral_blowupSet_mul hA hf hx hp _ hg hgs
  have h3 := h1.sub h2
  rw [zero_sub] at h3
  unfold halfSpacePairing
  refine h3.congr fun r ↦ ?_
  rw [he]; ring

theorem blowupPairing_mono {f : E → ℝ} (_hf : MemBV Ω f) (x : E) {ψ ψ' : E → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ' : Continuous ψ')
    (hψc' : HasCompactSupport ψ') (h : ∀ y, ψ y ≤ ψ' y) {r : ℝ} (hr : 0 < r) :
    blowupPairing Ω f x ψ r ≤ blowupPairing Ω f x ψ' r := by
  unfold blowupPairing
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_dilate_totalVariation f x hψ hψc r)
    (integrable_dilate_totalVariation f x hψ' hψc' r) fun z ↦ h _) ?_
  positivity

theorem blowupPairing_scale (f : E → ℝ) (x : E) (ψ : E → ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    blowupPairing Ω f x (fun y ↦ ψ (s⁻¹ • y)) r =
      s ^ (Module.finrank ℝ E - 1) * blowupPairing Ω f x ψ (r * s) := by
  unfold blowupPairing
  have : ∀ z : E, s⁻¹ • (r⁻¹ • (z - x)) = (r * s)⁻¹ • (z - x) := fun z ↦ by
    rw [smul_smul, mul_inv_rev, mul_comm]
  simp only [this]
  rw [mul_pow]
  field_simp

theorem measurableSet_preimage_ball (x : E) (r : ℝ) :
    MeasurableSet (Subtype.val ⁻¹' ball x r : Set Ω) :=
  (isOpen_ball.preimage continuous_subtype_val).measurableSet

theorem mem_ball_iff_dilate {x z : E} {r : ℝ} (hr : 0 < r) :
    z ∈ ball x r ↔ r⁻¹ • (z - x) ∈ ball (0 : E) 1 := by
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr,
    mul_one, mem_ball_iff_norm]

/-- \`r^{1-n}|Df|(B_r(x)) ≤\` pairing with any cutoff \`≥ 1_{B_1}\`. -/
theorem varMeasure_div_le_blowupPairing {f : E → ℝ} (_hf : MemBV Ω f) (x : E) {ψ : E → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ y, 0 ≤ ψ y)
    (hψ1 : ∀ y ∈ ball (0 : E) 1, 1 ≤ ψ y) {r : ℝ} (hr : 0 < r) :
    (r ^ (Module.finrank ℝ E - 1))⁻¹ * (varMeasure Ω f (ball x r)).toReal ≤
      blowupPairing Ω f x ψ r := by
  unfold blowupPairing
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set S : Set Ω := Subtype.val ⁻¹' ball x r with hS
  have hSm : MeasurableSet S := measurableSet_preimage_ball x r
  have e1 : (varMeasure Ω f (ball x r)).toReal =
      ∫ z : Ω, S.indicator (fun _ ↦ (1 : ℝ)) z ∂(totalVariation Ω f) := by
    rw [integral_indicator_const _ hSm]; simp [varMeasure, Measure.real, hS]
  rw [e1]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hSm)
    (integrable_dilate_totalVariation f x hψ hψc r) fun z ↦ ?_
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    exact hψ1 _ ((mem_ball_iff_dilate hr).1 hz)
  · rw [Set.indicator_of_notMem hz]; exact hψ0 _

/-- Pairing with a continuous \`ψ ≤ 1_{B_1}\`, \`ψ ≥ 0\`, is \`≤ r^{1-n}|Df|(B_r(x))\`. -/
theorem blowupPairing_le_varMeasure_div {f : E → ℝ} (_hf : MemBV Ω f) (x : E) {ψ : E → ℝ}
    (hψ : Continuous ψ) (_hψ0 : ∀ y, 0 ≤ ψ y) (hψ1 : ∀ y, ψ y ≤ 1)
    (hψs : ∀ y, y ∉ ball (0 : E) 1 → ψ y = 0) {r : ℝ} (hr : 0 < r) :
    blowupPairing Ω f x ψ r ≤
      (r ^ (Module.finrank ℝ E - 1))⁻¹ * (varMeasure Ω f (ball x r)).toReal := by
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) ?_
    intro y hy
    by_contra h
    exact hy (hψs y fun h' ↦ h (ball_subset_closedBall h'))
  unfold blowupPairing
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set S : Set Ω := Subtype.val ⁻¹' ball x r with hS
  have hSm : MeasurableSet S := measurableSet_preimage_ball x r
  have e1 : (varMeasure Ω f (ball x r)).toReal =
      ∫ z : Ω, S.indicator (fun _ ↦ (1 : ℝ)) z ∂(totalVariation Ω f) := by
    rw [integral_indicator_const _ hSm]; simp [varMeasure, Measure.real, hS]
  rw [e1]
  refine integral_mono (integrable_dilate_totalVariation f x hψ hψc r)
    ((integrable_const (1 : ℝ)).indicator hSm) fun z ↦ ?_
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]; exact hψ1 _
  · rw [Set.indicator_of_notMem hz]
    exact (hψs _ fun h ↦ hz ((mem_ball_iff_dilate hr).2 h)).le

end BV
