/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.SBV.Parts
import BV.Decomposition.DerivDifferentiation

/-!
# The basic estimate for limits of `SBV` functions

Let `f k ∈ SBV(Ω)` converge to `g` in `L¹_loc(Ω)`, and let `φ` be `L`-Lipschitz with oscillation
at most `c`. By lower semicontinuity of the total variation, on every open `U ⊆ Ω`
`|D(φ ∘ g)|(U) ≤ liminf (L ∫_U |∇f k| + κ c ℋ^{n-1}(S_{f k} ∩ U))`, and with `∫_Ω |∇f k|^q ≤ C`
(`q > 1`) and Hölder's inequality
`|D(φ ∘ g)|(U) ≤ L C^{1/q} |U|^{1-1/q} + κ c liminf ℋ^{n-1}(S_{f k} ∩ U)`.
The first term is small on sets of small Lebesgue measure; this is the only place where `q > 1` is
used.

## Main declarations

* `variation_comp_le_liminf`, `variation_comp_le`.
* `tendsto_integral_comp_mul_testFunction`: `∫ (φ ∘ f k) ψ → ∫ (φ ∘ g) ψ`.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter Topology Metric
open scoped ENNReal NNReal Distributions

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

omit [FiniteDimensional ℝ E] in
/-- If `f k → g` in `L¹_loc(Ω)` and `φ` is Lipschitz with bounded oscillation, then
`∫ (φ ∘ f k) ψ → ∫ (φ ∘ g) ψ` for every test function `ψ` on an open `U ⊆ Ω`. -/
theorem tendsto_integral_comp_mul_testFunction {f : ℕ → E → ℝ} {g : E → ℝ}
    (hfm : ∀ k, Measurable (f k)) (hgm : Measurable g)
    (hlim : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun k ↦ ∫⁻ x in K, ‖f k x - g x‖ₑ) atTop (𝓝 0))
    {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) {c : ℝ} (hc : ∀ s t, |φ s - φ t| ≤ c)
    {U : Opens E} (hU : U ≤ Ω) (ψ : 𝓓(U, ℝ)) :
    Tendsto (fun k ↦ ∫ x, (φ ∘ f k) x * ψ x) atTop (𝓝 (∫ x, (φ ∘ g) x * ψ x)) := by
  obtain ⟨M, hM⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  have hψi : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hbdd : ∀ h : E → ℝ, Measurable h → Integrable (fun x ↦ (φ ∘ h) x * ψ x) := fun h hh ↦
    hψi.bdd_mul (c := |φ 0| + c) (hφ.continuous.measurable.comp hh).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        have := hc (h x) 0
        simp only [Function.comp_apply, Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (φ (h x)) (φ 0)])
  refine tendsto_integral_of_L1 _ (hbdd g hgm).aestronglyMeasurable
    (Eventually.of_forall fun k ↦ hbdd _ (hfm k)) ?_
  have h := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞) * ‖M‖ₑ)
    (hlim _ ψ.hasCompactSupport (ψ.tsupport_subset.trans hU)) (Or.inr (by finiteness))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun k ↦ ?_
  rw [← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_indicator (isClosed_tsupport _).measurableSet]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ tsupport (ψ : E → ℝ)
  · rw [indicator_of_mem hx, ← sub_mul, eNorm_mul]
    calc ‖(φ ∘ f k) x - (φ ∘ g) x‖ₑ * ‖ψ x‖ₑ ≤ (L * ‖f k x - g x‖ₑ) * ‖M‖ₑ := by
          gcongr
          · simpa [eDist_eq_eNorm_sub] using hφ.edist_le_mul (f k x) (g x)
          · exact eNorm_le_iff_norm_le.2 ((hM x).trans (le_abs_self M))
      _ = _ := by ring
  · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]


variable {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
  {f : ℕ → E → ℝ} {g : E → ℝ} (hfm : ∀ k, Measurable (f k)) (hgm : Measurable g)
  (hS : ∀ k, IsSBV Ω (f k))
  (hlim : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun k ↦ ∫⁻ x in K, ‖f k x - g x‖ₑ) atTop (𝓝 0))
  {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞)
  {c : ℝ} (hc : ∀ s t, |φ s - φ t| ≤ c)
include hp hfm hgm hS hlim hφ h0 hc

/-- **Lower semicontinuity estimate** on an open `U ⊆ Ω`:
`|D(φ ∘ g)|(U) ≤ liminf (L ∫_U |∇f k| + κ c ℋ^{n-1}(S_{f k} ∩ U))`. -/
theorem variation_comp_le_liminf {U : Opens E} (hU : U ≤ Ω) :
    variation U (φ ∘ g) ≤ liminf (fun k ↦
      L * (∫⁻ x in (U : Set E), ‖derivDensityExt Ω (f k) x‖ₑ) +
      ENNReal.ofReal (gaussGreenConst E * c) * μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
        (Subtype.val '' approxDiscSetIn Ω (f k) ∩ U)) atTop := by
  refine (variation_le_liminf
    (tendsto_integral_comp_mul_testFunction hfm hgm hlim hφ hc hU)).trans
    (liminf_le_liminf (Eventually.of_forall fun k ↦ ?_))
  rw [← (MemBV.comp_lipschitz' (hfm k) (hS k).memBV hp hφ h0).totalVariation_eq_variation_of_le hU]
  refine ((hS k).totalVariation_comp_le (hfm k) (hS k).memBV hp hφ h0 hc
    (measurable_subtype_coe U.isOpen.measurableSet)).trans_eq ?_
  have h := lintegral_subtype_derivDensity (Ω := Ω) (f k) 0 U.isOpen.measurableSet
  simp only [sub_zero] at h
  rw [h, inter_eq_left.2 hU, inter_comm, image_inter_preimage]

/-- **The basic estimate**, with `∫_Ω |∇f k|^q ≤ C`. -/
theorem variation_comp_le {q : ℝ} (hq : 1 < q) {C : ℝ≥0∞}
    (hgrad : ∀ k, ∫⁻ x in (Ω : Set E), ‖derivDensityExt Ω (f k) x‖ₑ ^ q ≤ C)
    {U : Opens E} (hU : U ≤ Ω) :
    variation U (φ ∘ g) ≤ L * C ^ (1 / q) * volume (U : Set E) ^ (1 - 1 / q) +
      ENNReal.ofReal (gaussGreenConst E * c) * liminf (fun k ↦
        μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' approxDiscSetIn Ω (f k) ∩ U))
        atTop := by
  refine (variation_comp_le_liminf hp hfm hgm hS hlim hφ h0 hc hU).trans ?_
  have hq0 : (0 : ℝ) < q := one_pos.trans hq
  have hA : ∀ k, (L : ℝ≥0∞) * ∫⁻ x in (U : Set E), ‖derivDensityExt Ω (f k) x‖ₑ ≤
      L * C ^ (1 / q) * volume (U : Set E) ^ (1 - 1 / q) := fun k ↦ by
    rw [mul_assoc]
    gcongr
    have hm := (integrable_derivDensityExt (Ω := Ω) (f k)).aestronglyMeasurable.restrict
      (s := (U : Set E))
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal q)
      (by simpa using hq.le) hm
    rw [eLpNorm_one_eq_lintegral_eNorm hm, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by simpa using hq0) ENNReal.ofReal_ne_top hm] at h
    simp only [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_one, Measure.restrict_apply_univ,
      div_one] at h
    refine h.trans ?_
    gcongr
    exact (lintegral_mono_set hU).trans (hgrad k)
  refine (liminf_le_liminf (Eventually.of_forall fun k ↦ add_le_add (hA k) le_rfl)).trans_eq ?_
  rw [liminf_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault),
    ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]

end BV
