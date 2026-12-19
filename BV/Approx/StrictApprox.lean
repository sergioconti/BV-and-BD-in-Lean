/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Approx.Mollification
import BV.Basic.PartitionOfUnity

/-!
# Strict approximation of `BV` functions by smooth functions

Anzellotti–Giaquinta: for `f ∈ BV(Ω)` there are `g_k ∈ C^∞(Ω)` with `g_k → f` in `L¹(Ω)` and
`V(g_k, Ω) → V(f, Ω)`.

## Main declarations

* `MemBV.exists_smooth_approx`: smooth approximation, quantitative form.
* `MemBV.exists_strict_approx_seq`: strict approximation by `g_k ∈ C^∞(Ω) ∩ BV(Ω)`.
* `IsLocFinPoU`, `glue`: locally finite partitions of unity and functions glued from local pieces.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Function Filter Topology LineDeriv
open scoped Distributions ENNReal Convolution Pointwise ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] {Ω : Opens E}

open TestFunction

namespace BV

omit [MeasureSpace E] [BorelSpace E] in
/-- Product rule for the divergence: `div (g Φ) = g div Φ + Dg · Φ`. -/
theorem divCLM_smulSmooth (g : E → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (Φ : 𝓓(Ω, E)) (x : E) :
    divCLM (smulSmooth g hg Φ) x = g x * divCLM Φ x + fderiv ℝ g x (Φ x) := by
  have hgd : DifferentiableAt ℝ g x := (hg.differentiable (by simp)) x
  have hΦd : DifferentiableAt ℝ Φ x := (Φ.contDiff.differentiable (by simp)) x
  rw [divCLM_apply, divCLM_apply]
  have : ⇑(smulSmooth g hg Φ) = g • ⇑Φ := rfl
  rw [this, fderiv_smul hgd hΦd]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul,
    smul_eq_mul]
  congr 1
  exact LinearMap.trace_smulRight _ _

omit [MeasureSpace E] [BorelSpace E] in
theorem divCLM_eq_zero_of_notMem_tsupport (Φ : 𝓓(Ω, E)) {x : E} (hx : x ∉ tsupport Φ) :
    divCLM Φ x = 0 := by
  rw [divCLM_apply]
  have : fderiv ℝ Φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fderiv ℝ Φ) fun h ↦ hx (tsupport_fderiv_subset ℝ h)
  rw [this]
  simp

section Bumps

variable [(volume : Measure E).IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- There are bumps of arbitrarily small radius. -/
theorem exists_bump_rOut_lt {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : ContDiffBump (0 : E), ρ.rOut < δ :=
  ⟨⟨δ / 4, δ / 2, by positivity, by linarith⟩, by change δ / 2 < δ; linarith⟩

/-- Uniform estimate for mollification of a continuous compactly supported function. -/
theorem exists_dist_mollifyFun_le {h : E → ℝ} (hc : Continuous h) (hs : HasCompactSupport h)
    {r : ℝ} (hr : 0 < r) : ∃ θ > 0, ∀ ρ : ContDiffBump (0 : E), ρ.rOut < θ →
      ∀ x, |mollifyFun ρ volume h x - h x| ≤ r := by
  obtain ⟨θ, hθ, hθh⟩ := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hc) r hr
  refine ⟨θ, hθ, fun ρ hρ x ↦ ?_⟩
  rw [← Real.dist_eq]
  exact ρ.dist_normed_convolution_le (μ := volume) hc.aestronglyMeasurable
    fun y hy ↦ (hθh (lt_trans (mem_ball.1 hy) hρ)).le

/-- A bump adapted to a test function and to an integrable function. -/
theorem exists_bump_data {f₁ : E → ℝ} (hf₁ : Integrable f₁) (ζ : 𝓓(Ω, ℝ)) {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) :
    ∃ ρ : ContDiffBump (0 : E), (∀ x ∈ tsupport ζ, closedBall x ρ.rOut ⊆ Ω) ∧
      (∫ x, ‖mollifyFun ρ volume f₁ x - f₁ x‖ ≤ δ) ∧
      ∀ x, |mollifyFun ρ volume ζ x - ζ x| ≤ r := by
  obtain ⟨d, hd, hdΩ⟩ := ζ.hasCompactSupport.isCompact.exists_cthickening_subset_open Ω.isOpen
    ζ.tsupport_subset
  obtain ⟨η, hη, hηf⟩ := exists_integral_norm_mollifyFun_sub_le volume hf₁ hδ
  obtain ⟨θ, hθ, hθζ⟩ := exists_dist_mollifyFun_le ζ.continuous ζ.hasCompactSupport hr
  obtain ⟨ρ, hρ⟩ := exists_bump_rOut_lt (E := E) (lt_min (lt_min hd hη) hθ)
  refine ⟨ρ, fun x hx ↦ ?_, hηf ρ (lt_of_lt_of_le hρ ((min_le_left _ _).trans (min_le_right _ _))),
    hθζ ρ (lt_of_lt_of_le hρ (min_le_right _ _))⟩
  refine (closedBall_subset_cthickening hx ρ.rOut).trans ((cthickening_mono ?_ _).trans hdΩ)
  exact (lt_of_lt_of_le hρ ((min_le_left _ _).trans (min_le_left _ _))).le

end Bumps

section Estimates

variable [(volume : Measure E).IsAddHaarMeasure]

/-- **The key local estimate.** For a test function `ζ ≥ 0`, a test field `Φ` with `‖Φ‖ ≤ 1` and a
mollifier `ρ` with `|ρ ⋆ ζ - ζ| ≤ r`,
`∫ (f ⋆ ρ) div (ζ Φ) ≤ ∫ ζ d|Df| + r |Df|(Ω)`. -/
theorem MemBV.integral_mollifyFun_mul_div_le {f : E → ℝ} (hf : MemBV Ω f)
    (ρ : ContDiffBump (0 : E)) (ζ : 𝓓(Ω, ℝ)) (hζ0 : ∀ x, 0 ≤ ζ x) (Φ : 𝓓(Ω, E))
    (hΦ : ∀ x, ‖Φ x‖ ≤ 1) {r : ℝ}
    (hρ : ∀ x ∈ tsupport ζ, closedBall x ρ.rOut ⊆ Ω)
    (hr : ∀ x, |mollifyFun ρ volume ζ x - ζ x| ≤ r) :
    ∫ x, mollifyFun ρ volume ((Ω : Set E).indicator f) x *
        divCLM (smulSmooth ζ ζ.contDiff Φ) x ≤
      ∫ x : Ω, ζ x ∂(totalVariation Ω f) + r * (totalVariation Ω f).real univ := by
  have hf1 : Integrable ((Ω : Set E).indicator f) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1
  set Ψ : 𝓓(Ω, E) := smulSmooth ζ ζ.contDiff Φ with hΨ
  have hΨt : tsupport Ψ ⊆ tsupport ζ :=
    closure_mono (support_smul_subset_left ζ (⇑Φ))
  set Ψ' : 𝓓(Ω, E) := mollify volume ρ Ψ (fun x hx ↦ hρ x (hΨt hx)) with hΨ'
  have hΨnorm (y : E) : ‖Ψ y‖ ≤ ζ y := by
    rw [hΨ, smulSmooth_apply, norm_smul, Real.norm_of_nonneg (hζ0 y)]
    exact mul_le_of_le_one_right (hζ0 y) (hΦ y)
  -- pointwise bound for the mollified field
  have hΨ'norm (x : E) : ‖Ψ' x‖ ≤ ζ x + r := by
    have h1 := norm_mollifyFun_le_mollifyFun_norm (μ := volume) ρ (g := ⇑Ψ) x
    have h2 : mollifyFun ρ volume (fun y ↦ ‖Ψ y‖) x ≤ mollifyFun ρ volume ζ x :=
      mollifyFun_mono volume ρ
        (Continuous.integrable_of_hasCompactSupport
          (continuous_norm.comp Ψ.continuous) Ψ.hasCompactSupport.norm)
        (ζ.continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport) hΨnorm x
    have h3 := (abs_le.1 (hr x)).2
    change ‖mollifyFun ρ volume Ψ x‖ ≤ _
    linarith
  calc ∫ x, mollifyFun ρ volume ((Ω : Set E).indicator f) x * divCLM Ψ x
      = ∫ y, (Ω : Set E).indicator f y * mollifyFun ρ volume (divCLM Ψ) y :=
        integral_mollifyFun_mul volume ρ hf1 (divCLM Ψ).continuous (divCLM Ψ).hasCompactSupport
    _ = ∫ y, f y * divCLM Ψ' y := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        have hz : divCLM Ψ' y = mollifyFun ρ volume (divCLM Ψ) y :=
          divCLM_mollify volume ρ Ψ _ y
        rw [← hz]
        by_cases hy : y ∈ (Ω : Set E)
        · simp [indicator_of_mem hy]
        · simp [indicator_of_notMem hy, (divCLM Ψ').zero_on_compl hy]
    _ ≤ ∫ x : Ω, ‖Ψ' x‖ ∂(totalVariation Ω f) := hf.integral_mul_divCLM_le_integral_norm Ψ'
    _ ≤ ∫ x : Ω, (ζ x + r) ∂(totalVariation Ω f) :=
        integral_mono (integrable_norm_testFunction _ Ψ') ((ζ.integrable_of_isFiniteMeasure _).add
          (integrable_const r)) fun x ↦ hΨ'norm x
    _ = ∫ x : Ω, ζ x ∂(totalVariation Ω f) + r * (totalVariation Ω f).real univ := by
        rw [integral_add (ζ.integrable_of_isFiniteMeasure _) (integrable_const r),
          integral_const, smul_eq_mul, mul_comm]

end Estimates

section Glue

/-- A smooth, locally finite partition of unity of `Ω` indexed by `ℕ`. -/
def IsLocFinPoU (ζ : ℕ → 𝓓(Ω, ℝ)) : Prop :=
  (∀ n x, 0 ≤ ζ n x) ∧ (∀ N x, ∑ n ∈ Finset.range N, ζ n x ≤ 1) ∧
    ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ (U : Set E) (N : ℕ), IsOpen U ∧ K ⊆ U ∧
      (∀ n, N ≤ n → ∀ x ∈ U, ζ n x = 0) ∧ ∀ x ∈ U, ∑ n ∈ Finset.range N, ζ n x = 1

omit [MeasureSpace E] [BorelSpace E] in
theorem exists_isLocFinPoU (Ω : Opens E) : ∃ ζ : ℕ → 𝓓(Ω, ℝ), IsLocFinPoU ζ :=
  exists_partitionOfUnity_nat Ω

variable {ζ : ℕ → 𝓓(Ω, ℝ)} (hζ : IsLocFinPoU ζ) (G : ℕ → E → ℝ)

/-- The function glued from local pieces `G n` along the partition of unity `ζ`. -/
def glue (ζ : ℕ → 𝓓(Ω, ℝ)) (G : ℕ → E → ℝ) : E → ℝ := fun x ↦ ∑' n, ζ n x * G n x

omit [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
include hζ in
theorem glue_local (x : E) (hx : x ∈ Ω) :
    ∃ (U : Set E) (N : ℕ), IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, glue ζ G y = ∑ n ∈ Finset.range N, ζ n y * G n y) ∧
      ∀ y ∈ U, ∑ n ∈ Finset.range N, ζ n y = 1 := by
  obtain ⟨U, N, hU, hxU, h0, h1⟩ := hζ.2.2 {x} isCompact_singleton (by simpa using hx)
  refine ⟨U, N, hU, hxU rfl, fun y hy ↦ ?_, h1⟩
  exact tsum_eq_sum fun n hn ↦ by
    rw [h0 n (by simpa using hn) y hy, zero_mul]

omit [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem glue_eq_zero {x : E} (hx : x ∉ Ω) : glue ζ G x = 0 := by
  have h : ∀ n, ζ n x * G n x = 0 := fun n ↦ by
    rw [show ζ n x = 0 from (ζ n).zero_on_compl hx, zero_mul]
  simp [glue, h]
omit [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
include hζ in
theorem glue_contDiffOn (hG : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G n)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (glue ζ G) Ω := by
  intro x hx
  obtain ⟨U, N, hU, hxU, heq, -⟩ := glue_local hζ G x hx
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y ↦ ∑ n ∈ Finset.range N, ζ n y * G n y :=
    ContDiff.sum fun n _ ↦ (ζ n).contDiff.mul (hG n)
  exact (hsm.contDiffAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) heq)).contDiffWithinAt

omit [FiniteDimensional ℝ E] in
include hζ in
/-- `L¹` estimate for the glued function. -/
theorem lintegral_glue_sub_le {f₁ : E → ℝ} (hf₁ : ∀ x, x ∉ Ω → f₁ x = 0) {δ : ℕ → ℝ}
    (hGi : ∀ n, Integrable (fun x ↦ G n x - f₁ x)) (hG : ∀ n, ∫ x, ‖G n x - f₁ x‖ ≤ δ n) :
    ∫⁻ x, ‖glue ζ G x - f₁ x‖ₑ ≤ ∑' n, ENNReal.ofReal (δ n) := by
  have hζle (n : ℕ) (x : E) : ζ n x ≤ 1 := by
    refine le_trans ?_ (hζ.2.1 (n + 1) x)
    exact Finset.single_le_sum (f := fun k ↦ ζ k x) (fun k _ ↦ hζ.1 k x)
      (Finset.mem_range.2 (Nat.lt_succ_self n))
  have hpt (x : E) : ‖glue ζ G x - f₁ x‖ₑ ≤
      ∑' n, ENNReal.ofReal (ζ n x * ‖G n x - f₁ x‖) := by
    by_cases hx : x ∈ (Ω : Set E)
    · obtain ⟨U, N, hU, hxU, heq, h1⟩ := glue_local hζ G x hx
      have e1 : glue ζ G x - f₁ x = ∑ n ∈ Finset.range N, ζ n x * (G n x - f₁ x) := by
        rw [heq x hxU]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1 x hxU, one_mul]
      rw [e1]
      refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans
        (sum_le_tsum (Finset.range N)))
      rw [eNorm_mul, Real.eNorm_of_nonneg (hζ.1 n x), ← ofReal_norm (G n x - f₁ x),
        ← ENNReal.ofReal_mul (hζ.1 n x)]
    · rw [glue_eq_zero G hx, hf₁ x hx]
      simp
  calc ∫⁻ x, ‖glue ζ G x - f₁ x‖ₑ ≤ ∫⁻ x, ∑' n, ENNReal.ofReal (ζ n x * ‖G n x - f₁ x‖) :=
        lintegral_mono hpt
    _ = ∑' n, ∫⁻ x, ENNReal.ofReal (ζ n x * ‖G n x - f₁ x‖) := by
        refine lintegral_tsum fun n ↦ ?_
        exact ENNReal.measurable_ofReal.comp_aemeasurable
          ((ζ n).continuous.aemeasurable.mul (hGi n).aestronglyMeasurable.norm.aemeasurable)
    _ ≤ ∑' n, ENNReal.ofReal (δ n) := by
        refine tsum_le_tsum fun n ↦ ?_
        calc ∫⁻ x, ENNReal.ofReal (ζ n x * ‖G n x - f₁ x‖)
            ≤ ∫⁻ x, ENNReal.ofReal ‖G n x - f₁ x‖ :=
              lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
                (mul_le_of_le_one_left (norm_nonneg _) (hζle n x))
          _ = ENNReal.ofReal (∫ x, ‖G n x - f₁ x‖) :=
              (ofReal_integral_eq_lintegral_ofReal (hGi n).norm
                (Eventually.of_forall fun x ↦ norm_nonneg _)).symm
          _ ≤ ENNReal.ofReal (δ n) := ENNReal.ofReal_le_ofReal (hG n)

omit [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem sum_fderiv_apply_eq_zero (ζ : ℕ → 𝓓(Ω, ℝ)) {U : Set E} (hU : IsOpen U) {N : ℕ}
    (h1 : ∀ x ∈ U, ∑ n ∈ Finset.range N, ζ n x = 1) (Φ : 𝓓(Ω, E)) (hΦU : tsupport Φ ⊆ U)
    (x : E) : ∑ n ∈ Finset.range N, fderiv ℝ (ζ n) x (Φ x) = 0 := by
  by_cases hx : x ∈ U
  · have hd (n) (_ : n ∈ Finset.range N) : DifferentiableAt ℝ (ζ n) x :=
      ((ζ n).contDiff.differentiable (by simp)) x
    have h2 : fderiv ℝ (fun y ↦ ∑ n ∈ Finset.range N, ζ n y) x = 0 := by
      have := (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h1).fderiv_eq (𝕜 := ℝ)
      rw [this]
      exact fderiv_const_apply _
    rw [fderiv_fun_sum hd] at h2
    rw [← sum_apply, h2]
    rfl
  · have : Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦU h)
    simp [this]

end Glue

theorem sum_div_two_pow_le {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) :
    ∑ n ∈ Finset.range N, ε / 2 ^ (n + 1) ≤ ε := by
  have h : ∑ n ∈ Finset.range N, ε / 2 ^ (n + 1) = ε - ε / 2 ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp
      ring
  rw [h]
  have : 0 ≤ ε / 2 ^ N := by positivity
  linarith

section VariationGlue

variable [(volume : Measure E).IsAddHaarMeasure]

/-- **The variation estimate for the glued mollifications.** -/
theorem MemBV.integral_glue_mul_div_le {f : E → ℝ} (hf : MemBV Ω f) {ζ : ℕ → 𝓓(Ω, ℝ)}
    (hζ : IsLocFinPoU ζ) (ρ : ℕ → ContDiffBump (0 : E)) {r L δ : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hρ : ∀ n, ∀ x ∈ tsupport (ζ n), closedBall x (ρ n).rOut ⊆ Ω)
    (hr : ∀ n x, |mollifyFun (ρ n) volume (ζ n) x - ζ n x| ≤ r n)
    (hL : ∀ n x, ‖fderiv ℝ (ζ n) x‖ ≤ L n)
    (hδ : ∀ n, ∫ x, ‖mollifyFun (ρ n) volume ((Ω : Set E).indicator f) x -
      (Ω : Set E).indicator f x‖ ≤ δ n)
    (hsmall : ∀ n, r n * (totalVariation Ω f).real univ + L n * δ n ≤ ε / 2 ^ (n + 1))
    (Φ : 𝓓(Ω, E)) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) :
    ∫ x, glue ζ (fun n ↦ mollifyFun (ρ n) volume ((Ω : Set E).indicator f)) x * divCLM Φ x ≤
      (totalVariation Ω f).real univ + ε := by
  set f₁ : E → ℝ := (Ω : Set E).indicator f with hf₁
  set G : ℕ → E → ℝ := fun n ↦ mollifyFun (ρ n) volume f₁ with hG
  set μ := totalVariation Ω f with hμ
  have hf1 : Integrable f₁ := (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1
  have hGsm (n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hf1.locallyIntegrable
  have hGc (n) : Continuous (G n) := (hGsm n).continuous
  have hGi (n) : Integrable (G n) := integrable_mollifyFun volume (ρ n) hf1
  have hLnn (n) : 0 ≤ L n := (norm_nonneg _).trans (hL n 0)
  have hδnn (n) : 0 ≤ δ n := (integral_nonneg fun x ↦ norm_nonneg _).trans (hδ n)
  -- integrability against `div Φ`
  have hint (c : E → ℝ) (hc : Continuous c) : Integrable (fun x ↦ c x * divCLM Φ x) := by
    simpa only [smul_eq_mul, mul_comm] using
      (divCLM Φ).integrable_smul (hc.locallyIntegrable.locallyIntegrableOn _)
  -- the field `x ↦ Dζ_n(x) Φ(x)`
  set w : ℕ → E → ℝ := fun n x ↦ fderiv ℝ (ζ n) x (Φ x) with hw
  have hwc (n) : Continuous (w n) :=
    ((ζ n).contDiff.continuous_fderiv (by simp)).clm_apply Φ.continuous
  have hwb (n) (x) : ‖w n x‖ ≤ L n := by
    calc ‖w n x‖ ≤ ‖fderiv ℝ (ζ n) x‖ * ‖Φ x‖ := (fderiv ℝ (ζ n) x).le_opNorm _
      _ ≤ L n * 1 := mul_le_mul (hL n x) (hΦ x) (norm_nonneg _) (hLnn n)
      _ = L n := mul_one _
  have hwcs (n) : HasCompactSupport (w n) :=
    Φ.hasCompactSupport.mono' fun x hx ↦ subset_closure fun h0 ↦ hx (by simp [hw, h0])
  have hwint (c : E → ℝ) (hc : Continuous c) (n) : Integrable (fun x ↦ c x * w n x) :=
    (hc.mul (hwc n)).integrable_of_hasCompactSupport (by
      refine (hwcs n).mono' fun x hx ↦ subset_closure fun h0 ↦ hx ?_
      simp [h0])
  obtain ⟨U, N, hU, hKU, h0, h1⟩ := hζ.2.2 (tsupport Φ) Φ.hasCompactSupport Φ.tsupport_subset
  -- step A: localize to finitely many pieces
  have hA : ∫ x, glue ζ G x * divCLM Φ x =
      ∑ n ∈ Finset.range N, ∫ x, ζ n x * G n x * divCLM Φ x := by
    have hfin := integral_finsetSum (Finset.range N)
      (f := fun n x ↦ ζ n x * G n x * divCLM Φ x)
      fun n _ ↦ hint (fun x ↦ ζ n x * G n x) ((ζ n).continuous.mul (hGc n))
    rw [← hfin]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ U
    · have : glue ζ G x = ∑ n ∈ Finset.range N, ζ n x * G n x :=
        tsum_eq_sum fun n hn ↦ by rw [h0 n (by simpa using hn) x hx, zero_mul]
      rw [this, Finset.sum_mul]
    · have : divCLM Φ x = 0 := divCLM_eq_zero_of_notMem_tsupport Φ fun h ↦ hx (hKU h)
      simp [this]
  -- step B: integrate by parts in `ζ n`
  have hB (n) : ∫ x, ζ n x * G n x * divCLM Φ x =
      (∫ x, G n x * divCLM (smulSmooth (ζ n) (ζ n).contDiff Φ) x) - ∫ x, G n x * w n x := by
    have i1 : Integrable (fun x ↦ G n x * divCLM (smulSmooth (ζ n) (ζ n).contDiff Φ) x) := by
      simpa only [smul_eq_mul, mul_comm] using
        (divCLM (smulSmooth (ζ n) (ζ n).contDiff Φ)).integrable_smul
          ((hGc n).locallyIntegrable.locallyIntegrableOn _)
    rw [← integral_sub i1 (hwint (G n) (hGc n) n)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [divCLM_smulSmooth, hw]
    ring
  -- step C: the key local estimate
  have hC (n) : ∫ x, G n x * divCLM (smulSmooth (ζ n) (ζ n).contDiff Φ) x ≤
      ∫ x : Ω, ζ n x ∂μ + r n * μ.real univ := by
    have := hf.integral_mollifyFun_mul_div_le (ρ n) (ζ n) (hζ.1 n) Φ hΦ (hρ n) (hr n)
    simpa only [mul_comm, hG, hf₁] using this
  -- step D: `∑ Dζ_n = 0`
  have hf1w (n) : Integrable (fun x ↦ f₁ x * w n x) :=
    hf1.mul_bdd (hwc n).aestronglyMeasurable (Eventually.of_forall (hwb n))
  have hGf (n) : Integrable (fun x ↦ (G n x - f₁ x) * w n x) :=
    ((hGi n).sub hf1).mul_bdd (hwc n).aestronglyMeasurable (Eventually.of_forall (hwb n))
  have hsum0 : ∑ n ∈ Finset.range N, ∫ x, f₁ x * w n x = 0 := by
    have hfin := integral_finsetSum (Finset.range N) (f := fun n x ↦ f₁ x * w n x)
      fun n _ ↦ hf1w n
    rw [← hfin]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.zero_apply]
    rw [← Finset.mul_sum]
    have : ∑ n ∈ Finset.range N, w n x = 0 := sum_fderiv_apply_eq_zero ζ hU h1 Φ hKU x
    rw [this, mul_zero]
  have hD : ∑ n ∈ Finset.range N, ∫ x, G n x * w n x =
      ∑ n ∈ Finset.range N, ∫ x, (G n x - f₁ x) * w n x := by
    have hsplit (n) : ∫ x, G n x * w n x =
        (∫ x, (G n x - f₁ x) * w n x) + ∫ x, f₁ x * w n x := by
      rw [← integral_add (hGf n) (hf1w n)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    simp only [hsplit, Finset.sum_add_distrib, hsum0, add_zero]
  have hE (n) : |∫ x, (G n x - f₁ x) * w n x| ≤ L n * δ n := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ x, (G n x - f₁ x) * w n x‖ ≤ ∫ x, L n * ‖G n x - f₁ x‖ :=
          norm_integral_le_of_norm_le (((hGi n).sub hf1).norm.const_mul _)
            (Eventually.of_forall fun x ↦ by
              rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hwb n x) (norm_nonneg _) |>.trans_eq (by ring)
                |>.trans_eq' (by ring))
      _ = L n * ∫ x, ‖G n x - f₁ x‖ := integral_const_mul _ _
      _ ≤ L n * δ n := mul_le_mul_of_nonneg_left (hδ n) (hLnn n)
  -- the mass of the partition of unity
  have hmass : ∑ n ∈ Finset.range N, ∫ x : Ω, ζ n x ∂μ ≤ μ.real univ := by
    rw [← integral_finsetSum _ fun n _ ↦ (ζ n).integrable_of_isFiniteMeasure _]
    calc ∫ x : Ω, ∑ n ∈ Finset.range N, ζ n x ∂μ ≤ ∫ x : Ω, (1 : ℝ) ∂μ :=
          integral_mono (integrable_finsetSum _ fun n _ ↦ (ζ n).integrable_of_isFiniteMeasure _)
            (integrable_const 1) fun x ↦ hζ.2.1 N x
      _ = μ.real univ := by simp
  -- summation
  have hgeo := sum_div_two_pow_le hε N
  have hsm : ∑ n ∈ Finset.range N, (r n * μ.real univ + L n * δ n) ≤ ε :=
    (Finset.sum_le_sum fun n _ ↦ hsmall n).trans hgeo
  have hCs := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) ↦ hC n
  have hEs : -∑ n ∈ Finset.range N, ∫ x, (G n x - f₁ x) * w n x ≤
      ∑ n ∈ Finset.range N, L n * δ n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun n _ ↦ (neg_le_abs _).trans (hE n)
  rw [hA, Finset.sum_congr rfl fun n _ ↦ hB n, Finset.sum_sub_distrib, hD]
  rw [Finset.sum_add_distrib] at hCs hsm
  linarith

end VariationGlue

section Main

variable [(volume : Measure E).IsAddHaarMeasure]

theorem div_mul_le_aux {ε : ℝ} (hε : 0 < ε) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ε / (2 ^ (n + 2) * (a + 1)) * a ≤ ε / 2 ^ (n + 2) := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hε (pow_pos two_pos (n + 2))]

theorem contDiff_mollifyFun (ρ : ContDiffBump (0 : E)) {g : E → ℝ} (hg : Integrable g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifyFun ρ volume g) :=
  (ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ρ.contDiff_normed hg.locallyIntegrable

/-- **Smooth approximation of `BV` functions, quantitative form.** -/
theorem MemBV.exists_smooth_approx {f : E → ℝ} (hf : MemBV Ω f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g Ω ∧ IntegrableOn g Ω ∧
      (∫ x in Ω, ‖g x - f x‖) ≤ ε ∧ variation Ω g ≤ variation Ω f + ENNReal.ofReal ε := by
  obtain ⟨ζ, hζ⟩ := exists_isLocFinPoU Ω
  set f₁ : E → ℝ := (Ω : Set E).indicator f with hf₁
  have hf1 : Integrable f₁ := (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1
  set μ := totalVariation Ω f with hμ
  set M : ℝ := μ.real univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  choose L hL using fun n ↦ ((ζ n).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((ζ n).contDiff.continuous_fderiv (by simp))
  have hLnn (n) : 0 ≤ L n := (norm_nonneg _).trans (hL n 0)
  set δ : ℕ → ℝ := fun n ↦ ε / (2 ^ (n + 2) * (L n + 1)) with hδ
  set r : ℕ → ℝ := fun n ↦ ε / (2 ^ (n + 2) * (M + 1)) with hr
  have hδpos (n) : 0 < δ n := by have := hLnn n; positivity
  have hrpos (n) : 0 < r n := by positivity
  choose ρ hρ hρδ hρr using fun n ↦ exists_bump_data hf1 (ζ n) (hδpos n) (hrpos n)
  set G : ℕ → E → ℝ := fun n ↦ mollifyFun (ρ n) volume f₁ with hG
  set g : E → ℝ := glue ζ G with hg
  have hGsm (n) := contDiff_mollifyFun (ρ n) hf1
  have hGi (n) : Integrable (fun x ↦ G n x - f₁ x) :=
    (integrable_mollifyFun volume (ρ n) hf1).sub hf1
  have hδle (n) : δ n ≤ ε / 2 / 2 ^ n := by
    have := div_mul_le_aux hε n (hLnn n)
    have h2 : ε / (2 ^ (n + 2) * (L n + 1)) ≤ ε / 2 ^ (n + 2) := by
      rw [div_le_div_iff₀ (by have := hLnn n; positivity) (by positivity)]
      nlinarith [mul_pos hε (pow_pos two_pos (n + 2)), hLnn n]
    refine h2.trans ?_
    have e : ε / 2 ^ (n + 2) = ε / 4 / 2 ^ n := by rw [pow_add]; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsmall (n) : r n * M + L n * δ n ≤ ε / 2 ^ (n + 1) := by
    have h1 := div_mul_le_aux hε n hM0
    have h2 := div_mul_le_aux hε n (hLnn n)
    have h3 : L n * δ n = ε / (2 ^ (n + 2) * (L n + 1)) * L n := by rw [hδ]; ring
    have h4 : ε / 2 ^ (n + 2) + ε / 2 ^ (n + 2) = ε / 2 ^ (n + 1) := by
      rw [pow_succ _ (n + 1)]; field_simp; ring
    change ε / (2 ^ (n + 2) * (M + 1)) * M + L n * δ n ≤ _
    linarith
  -- smoothness
  have hsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g Ω := glue_contDiffOn hζ G hGsm
  have hf₁0 (x : E) (hx : x ∉ Ω) : f₁ x = 0 := indicator_of_notMem hx _
  have hg0 (x : E) (hx : x ∉ Ω) : g x = 0 := glue_eq_zero G hx
  -- the `L¹` estimate
  have hL1 := lintegral_glue_sub_le hζ G hf₁0 hGi hρδ
  have hsumδ : ∑' n, ENNReal.ofReal (δ n) ≤ ENNReal.ofReal ε := by
    have hs := hasSum_geometric_two' ε
    calc ∑' n, ENNReal.ofReal (δ n) ≤ ∑' n, ENNReal.ofReal (ε / 2 / 2 ^ n) :=
          tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (hδle n)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs.summable, hs.tsum_eq]
  have hgmeas : AEStronglyMeasurable g volume := by
    have : g = (Ω : Set E).indicator g := by
      ext x
      by_cases hx : x ∈ (Ω : Set E)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hg0 x hx]
    rw [this]
    exact (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
      (hsmooth.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
  have hdiffint : Integrable (fun x ↦ g x - f₁ x) :=
    ⟨hgmeas.sub hf1.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      exact hL1.trans_lt ((hsumδ).trans_lt ENNReal.ofReal_lt_top)⟩
  have hgint : Integrable g :=
    (hdiffint.add hf1).congr (Eventually.of_forall fun x ↦ by simp)
  refine ⟨g, hsmooth, hgint.integrableOn, ?_, ?_⟩
  · have h1 : ∫ x in Ω, ‖g x - f x‖ = ∫ x, ‖g x - f₁ x‖ := by
      calc ∫ x in Ω, ‖g x - f x‖ = ∫ x in Ω, ‖g x - f₁ x‖ :=
            setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
              simp [hf₁, indicator_of_mem hx]
        _ = ∫ x, ‖g x - f₁ x‖ :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
              rw [hg0 x hx, hf₁0 x hx]; simp
    rw [h1, integral_norm_eq_lintegral_eNorm hdiffint.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε.le (hL1.trans hsumδ)
  · refine variation_le_iff.2 fun Φ hΦ ↦ ?_
    have h := hf.integral_glue_mul_div_le hζ ρ hε.le hρ hρr hL hρδ hsmall Φ hΦ
    have hV : M = (variation Ω f).toReal := by
      rw [hM, measureReal_def, hμ, hf.totalVariation_univ_eq_variation]
    calc ENNReal.ofReal (∫ x, g x * divCLM Φ x) ≤ ENNReal.ofReal (M + ε) :=
          ENNReal.ofReal_le_ofReal h
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal ε := ENNReal.ofReal_add_le
      _ = variation Ω f + ENNReal.ofReal ε := by
          rw [hV, ENNReal.ofReal_toReal hf.2.ne]

end Main

section Strict

variable [(volume : Measure E).IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Smooth approximation converges against test functions. -/
theorem tendsto_integral_mul_testFunction_of_tendsto_integral_norm_sub {f : E → ℝ}
    (hf : IntegrableOn f Ω) {g : ℕ → E → ℝ} (hg : ∀ k, IntegrableOn (g k) Ω)
    (h : Tendsto (fun k ↦ ∫ x in Ω, ‖g k x - f x‖) atTop (𝓝 0)) (ψ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k ↦ ∫ x, g k x * ψ x) atTop (𝓝 (∫ x, f x * ψ x)) := by
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hint (u : E → ℝ) (hu : IntegrableOn u Ω) : Integrable (fun x ↦ u x * ψ x) := by
    simpa only [smul_eq_mul, mul_comm] using ψ.integrable_smul hu.locallyIntegrableOn
  have h2 : Tendsto (fun k ↦ C * ∫ x in Ω, ‖g k x - f x‖) atTop (𝓝 0) := by
    simpa using h.const_mul C
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) h2
  have e : (∫ x, g k x * ψ x) - ∫ x, f x * ψ x = ∫ x, (g k x - f x) * ψ x := by
    rw [← integral_sub (hint _ (hg k)) (hint _ hf)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [e]
  have hz : ∀ x ∉ (Ω : Set E), (g k x - f x) * ψ x = 0 := fun x hx ↦ by
    rw [show ψ x = 0 from ψ.zero_on_compl hx, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc ‖∫ x in Ω, (g k x - f x) * ψ x‖ ≤ ∫ x in Ω, C * ‖g k x - f x‖ :=
        norm_integral_le_of_norm_le (((hg k).sub hf).norm.const_mul C)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul]
            calc ‖g k x - f x‖ * ‖ψ x‖ ≤ ‖g k x - f x‖ * C :=
                  mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
              _ = C * ‖g k x - f x‖ := mul_comm _ _)
    _ = C * ∫ x in Ω, ‖g k x - f x‖ := integral_const_mul _ _

/-- **Strict approximation of `BV` functions by smooth functions** (Anzellotti–Giaquinta):
there are `g k ∈ C^∞(Ω) ∩ BV(Ω)` with `g k → f` in `L¹(Ω)` and `V(g k, Ω) → V(f, Ω)`. -/
theorem MemBV.exists_strict_approx_seq {f : E → ℝ} (hf : MemBV Ω f) :
    ∃ g : ℕ → E → ℝ, (∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k) Ω) ∧
      (∀ k, MemBV Ω (g k)) ∧
      Tendsto (fun k ↦ ∫ x in Ω, ‖g k x - f x‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ variation Ω (g k)) atTop (𝓝 (variation Ω f)) := by
  have hε (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  choose g hgs hgi hgL hgV using fun k : ℕ ↦ hf.exists_smooth_approx (hε k)
  have hεt : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hL1 : Tendsto (fun k ↦ ∫ x in Ω, ‖g k x - f x‖) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ integral_nonneg fun x ↦ norm_nonneg _) hgL hεt
  have hmem (k) : MemBV Ω (g k) :=
    ⟨hgi k, (hgV k).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, ENNReal.ofReal_lt_top⟩)⟩
  refine ⟨g, hgs, hmem, hL1, ?_⟩
  have hlow : variation Ω f ≤ liminf (fun k ↦ variation Ω (g k)) atTop :=
    variation_le_liminf (tendsto_integral_mul_testFunction_of_tendsto_integral_norm_sub hf.1 hgi
      hL1)
  have hup : limsup (fun k ↦ variation Ω (g k)) atTop ≤ variation Ω f := by
    have hb : Tendsto (fun k : ℕ ↦ variation Ω f + ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop
        (𝓝 (variation Ω f)) := by
      have := (ENNReal.tendsto_ofReal hεt)
      simpa using tendsto_const_nhds.add this
    calc limsup (fun k ↦ variation Ω (g k)) atTop
        ≤ limsup (fun k : ℕ ↦ variation Ω f + ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop :=
          limsup_le_limsup (Eventually.of_forall hgV)
      _ = variation Ω f := hb.limsup_eq
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

end Strict

end BV
