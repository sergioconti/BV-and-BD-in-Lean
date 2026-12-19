/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.ReducedBoundary
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Reduced boundary points are Lebesgue points of the normal

In a Hilbert space (here the dual `E*`, identified with `E` by Riesz), unit vectors `ν(y)` whose
averages over `B_ρ(x)` tend to a unit vector `ν_x` satisfy
`avg ‖ν - ν_x‖ → 0`: indeed `avg ‖ν - a‖² = 1 - ‖a‖²` for `a = avg ν`.

## Main declarations

* `MemBV.tendsto_average_norm_polarDensity_sub`: at `x ∈ ∂*f`,
  `|Df|(B_ρ(x))⁻¹ ∫_{B_ρ(x)} ‖ν_f - ν_x‖ d|Df| → 0` as `ρ ↓ 0`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem MemBV.tendsto_average_norm_polarDensity_sub {f : E → ℝ} (hf : MemBV Ω f) {x : E}
    (hx : x ∈ reducedBoundary Ω f) :
    Tendsto (fun ρ : ℝ ↦ (varMeasure Ω f (ball x ρ)).toReal⁻¹ *
      ∫ z in Subtype.val ⁻¹' ball x ρ, ‖polarDensity Ω f z - reducedNormal Ω f x‖
        ∂(totalVariation Ω f)) (𝓝[>] 0) (𝓝 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hmeas, hunit, hrep⟩ := hf.polarDensity_spec
  set ν := polarDensity Ω f with hν
  set νx := reducedNormal Ω f x with hνx
  set lam := totalVariation Ω f with hlam
  have hn1 : ‖νx‖ = 1 := norm_reducedNormal hx
  set u0 : E := (InnerProductSpace.toDual ℝ E).symm νx with hu0
  have hu0n : ‖u0‖ = 1 := by rw [hu0, LinearIsometryEquiv.norm_map, hn1]
  have hu0apply : νx u0 = 1 := by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := u0) (y := νx)
    rw [← this, real_inner_self_eq_norm_sq, hu0n]; norm_num
  -- pointwise identity
  have hpt : ∀ z, ‖ν z‖ = 1 → ‖ν z - νx‖ ^ 2 = 2 - 2 * ν z u0 := by
    intro z hz
    have h1 : ‖ν z - νx‖ = ‖(InnerProductSpace.toDual ℝ E).symm (ν z) - u0‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have h2 : ‖(InnerProductSpace.toDual ℝ E).symm (ν z)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, hz]
    have h3 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := u0) (y := ν z)
    rw [h1, norm_sub_sq_real, h2, h3, hu0n]; ring
  have hSm : ∀ ρ : ℝ, MeasurableSet (Subtype.val ⁻¹' ball x ρ : Set Ω) := fun ρ ↦
    (isOpen_ball.preimage continuous_subtype_val).measurableSet
  have hgm : Measurable fun z ↦ ‖ν z - νx‖ := (hmeas.sub_const _).norm
  have hgb : ∀ᵐ z ∂lam, ‖ν z - νx‖ ≤ 2 := by
    filter_upwards [hunit] with z hz
    calc ‖ν z - νx‖ ≤ ‖ν z‖ + ‖νx‖ := norm_sub_le _ _
      _ = 2 := by rw [hz, hn1]; norm_num
  have hgi : Integrable (fun z ↦ ‖ν z - νx‖) lam :=
    Integrable.mono' (integrable_const (2 : ℝ)) hgm.aestronglyMeasurable
      (hgb.mono fun z hz ↦ by simpa using hz)
  have hg2i : Integrable (fun z ↦ ‖ν z - νx‖ ^ 2) lam := by
    refine Integrable.mono' (integrable_const (4 : ℝ)) (hgm.pow_const 2).aestronglyMeasurable
      (hgb.mono fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (ν z - νx)]
  have hνu : Integrable (fun z ↦ ν z u0) lam := by
    have hm : Measurable fun z ↦ ν z u0 :=
      (ContinuousLinearMap.apply ℝ ℝ u0).continuous.measurable.comp hmeas
    refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable ?_
    filter_upwards [hunit] with z hz
    calc ‖ν z u0‖ ≤ ‖ν z‖ * ‖u0‖ := (ν z).le_opNorm u0
      _ = 1 := by rw [hz, hu0n]; norm_num
  -- derivOn as integral
  have hder : ∀ (ρ : ℝ) (w : E), derivOn Ω f (ball x ρ) w =
      ∫ z in Subtype.val ⁻¹' ball x ρ, ν z w ∂lam := fun ρ w ↦ by
    rw [derivOn, derivMeasure_apply_apply]; exact hrep w (hSm ρ)
  have hmeasS : ∀ ρ : ℝ, (varMeasure Ω f (ball x ρ)).toReal = lam.real (Subtype.val ⁻¹' ball x ρ) :=
    fun ρ ↦ rfl
  have hkey : ∀ ρ : ℝ, ∫ z in Subtype.val ⁻¹' ball x ρ, ‖ν z - νx‖ ^ 2 ∂lam =
      2 * (varMeasure Ω f (ball x ρ)).toReal - 2 * derivOn Ω f (ball x ρ) u0 := by
    intro ρ
    have hae : ∀ᵐ z ∂lam, z ∈ (Subtype.val ⁻¹' ball x ρ : Set Ω) →
        ‖ν z - νx‖ ^ 2 = 2 - 2 * ν z u0 := hunit.mono fun z hz _ ↦ hpt z hz
    rw [setIntegral_congr_ae (hSm ρ) hae, hder ρ u0,
      integral_sub (integrable_const _) (hνu.integrableOn.const_mul 2), integral_const,
      integral_const_mul, hmeasS]
    simp [Measure.real]
    ring
  -- convergence of the averages of ν u0
  have hconv : Tendsto (fun ρ : ℝ ↦ (varMeasure Ω f (ball x ρ)).toReal⁻¹ *
      derivOn Ω f (ball x ρ) u0) (𝓝[>] 0) (𝓝 1) := by
    have := ((ContinuousLinearMap.apply ℝ ℝ u0).continuous.tendsto νx).comp
      (tendsto_reducedNormal hx)
    rw [show (1 : ℝ) = νx u0 from hu0apply.symm]
    refine this.congr fun ρ ↦ ?_
    simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 2 := by positivity
  have hev := (hconv.eventually (Ioi_mem_nhds (show (1 : ℝ) - (ε / 2) ^ 2 / 2 < 1 by
    have : 0 < (ε / 2) ^ 2 / 2 := by positivity
    linarith)))
  filter_upwards [hev, self_mem_nhdsWithin] with ρ hρ hρpos
  have hρpos : 0 < ρ := hρpos
  have hmpos : 0 < (varMeasure Ω f (ball x ρ)).toReal :=
    ENNReal.toReal_pos (hx.2.1 ρ hρpos).ne' (measure_ne_top _ _)
  set m := (varMeasure Ω f (ball x ρ)).toReal with hm
  set δ := ε / 2 with hδdef
  have hI : ∫ z in Subtype.val ⁻¹' ball x ρ, ‖ν z - νx‖ ∂lam ≤
      (δ * m + (2 * m - 2 * derivOn Ω f (ball x ρ) u0) / δ) / 2 := by
    have hle : ∫ z in Subtype.val ⁻¹' ball x ρ, ‖ν z - νx‖ ∂lam ≤
        ∫ z in Subtype.val ⁻¹' ball x ρ, (δ + ‖ν z - νx‖ ^ 2 / δ) / 2 ∂lam := by
      refine integral_mono hgi.integrableOn
        (((integrable_const δ).add (hg2i.div_const δ)).div_const 2).integrableOn fun z ↦ ?_
      simp only
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← sub_nonneg]
      have : δ + ‖ν z - νx‖ ^ 2 / δ - ‖ν z - νx‖ * 2 = (‖ν z - νx‖ - δ) ^ 2 / δ := by
        field_simp; ring
      rw [this]; positivity
    refine hle.trans (le_of_eq ?_)
    rw [integral_div, integral_add (integrable_const _) (hg2i.div_const δ).integrableOn,
      integral_const, integral_div, hkey ρ]
    simp [Measure.real, hmeasS, hm]
    ring
  have hc : 1 - (δ) ^ 2 / 2 < m⁻¹ * derivOn Ω f (ball x ρ) u0 := hρ
  have hDu : derivOn Ω f (ball x ρ) u0 > m * (1 - δ ^ 2 / 2) := by
    have := mul_lt_mul_of_pos_left hc hmpos
    rw [← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul] at this
    linarith
  have hnn : 0 ≤ m⁻¹ * ∫ z in Subtype.val ⁻¹' ball x ρ, ‖ν z - νx‖ ∂lam :=
    mul_nonneg (inv_nonneg.2 hmpos.le) (integral_nonneg fun z ↦ norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  calc m⁻¹ * ∫ z in Subtype.val ⁻¹' ball x ρ, ‖ν z - νx‖ ∂lam
      ≤ m⁻¹ * ((δ * m + (2 * m - 2 * derivOn Ω f (ball x ρ) u0) / δ) / 2) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hmpos.le)
    _ ≤ m⁻¹ * ((δ * m + (δ ^ 2 * m) / δ) / 2) := by
        gcongr
        have : 2 * m - 2 * derivOn Ω f (ball x ρ) u0 ≤ δ ^ 2 * m := by nlinarith
        exact this
    _ = δ := by field_simp; ring
    _ < ε := by rw [hδdef]; linarith

end BV
