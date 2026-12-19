/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Basic.TotalVariationEq
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Mollification

This file requires `volume` to be a Haar measure on `E`.

For a smooth bump `ρ` (normalized to unit integral, supported in `ball 0 ρ.rOut`) and a test
function `Φ ∈ 𝓓(Ω', F)` with `closedBall x ρ.rOut ⊆ Ω` for all `x ∈ Ω'`, the convolution `ρ ⋆ Φ`
is a test function on `Ω`.

## Main results

* `divCLM_mollify`: mollification commutes with the divergence.
* `integral_mollifyFun_mul`: `∫ (f ⋆ ρ) ψ = ∫ f (ρ ⋆ ψ)`.
* `variation_mollifyFun_le`: `V(f ⋆ ρ, Ω') ≤ V(f, Ω)` if `Ω' + closedBall 0 ρ.rOut ⊆ Ω`.
* `variation_le_liminf_mollifyFun`: `V(f, Ω') ≤ liminf V(f ⋆ ρ_k, Ω')`.
* `exists_smooth_approx`: local smooth approximation with control of the variation.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Function Filter Topology LineDeriv
open scoped Distributions ENNReal Convolution Pointwise

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] {Ω Ω' : Opens E} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

open TestFunction

namespace BV

section Instances
variable (μ : Measure E) [μ.IsAddHaarMeasure]
example : μ.IsNegInvariant := inferInstance
example : μ.IsAddLeftInvariant := inferInstance
end Instances

/-- The mollified field `ρ ⋆ Φ`. -/
def mollifyFun (ρ : ContDiffBump (0 : E)) (μ : Measure E) (Φ : E → F) : E → F :=
  (ρ.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Φ

variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem mollifyFun_contDiff (ρ : ContDiffBump (0 : E)) (Φ : 𝓓(Ω', F)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifyFun ρ μ Φ) :=
  (ρ.hasCompactSupport_normed (μ := μ)).contDiff_convolution_left _ ρ.contDiff_normed
    (Φ.continuous.locallyIntegrable)

theorem mollifyFun_hasCompactSupport (ρ : ContDiffBump (0 : E)) (Φ : 𝓓(Ω', F)) :
    HasCompactSupport (mollifyFun ρ μ Φ) :=
  (ρ.hasCompactSupport_normed (μ := μ)).convolution _ Φ.hasCompactSupport

theorem tsupport_mollifyFun_subset (ρ : ContDiffBump (0 : E)) (Φ : 𝓓(Ω', F))
    (h : ∀ x ∈ tsupport Φ, closedBall x ρ.rOut ⊆ Ω) : tsupport (mollifyFun ρ μ Φ) ⊆ Ω := by
  have hc : IsClosed (closedBall (0 : E) ρ.rOut + tsupport Φ) :=
    ((isCompact_closedBall _ _).add Φ.hasCompactSupport).isClosed
  have h1 : tsupport (mollifyFun ρ μ Φ) ⊆ closedBall (0 : E) ρ.rOut + tsupport Φ := by
    refine closure_minimal ?_ hc
    refine (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)).trans
      (add_subset_add ?_ subset_closure)
    rw [ρ.support_normed_eq]
    exact ball_subset_closedBall
  intro x hx
  obtain ⟨b, hb, z, hz, rfl⟩ := h1 hx
  exact h z hz (by simpa [dist_eq_norm, add_comm] using hb)

/-- The mollified test field. -/
def mollify (ρ : ContDiffBump (0 : E)) (Φ : 𝓓(Ω', F))
    (h : ∀ x ∈ tsupport Φ, closedBall x ρ.rOut ⊆ Ω) : 𝓓(Ω, F) :=
  ⟨mollifyFun ρ μ Φ, mollifyFun_contDiff μ ρ Φ, mollifyFun_hasCompactSupport μ ρ Φ,
    tsupport_mollifyFun_subset μ ρ Φ h⟩

theorem mollifyFun_eq_flip (ρ : ContDiffBump (0 : E)) (Φ : E → F) :
    mollifyFun ρ μ Φ = Φ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip, μ]
      (ρ.normed μ) :=
  (convolution_flip _).symm

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem mollifyFun_apply (ρ : ContDiffBump (0 : E)) (Φ : E → F) (x : E) :
    mollifyFun ρ μ Φ x = ∫ t, ρ.normed μ t • Φ (x - t) ∂μ := rfl

theorem hasFDerivAt_mollifyFun (ρ : ContDiffBump (0 : E)) (Φ : 𝓓(Ω', E)) (x : E) :
    HasFDerivAt (mollifyFun ρ μ Φ)
      (∫ t, ρ.normed μ (x - t) • fderiv ℝ Φ t ∂μ) x := by
  rw [mollifyFun_eq_flip]
  have := Φ.hasCompactSupport.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
    (Φ.contDiff.of_le (by simp)) (ρ.continuous_normed (μ := μ)).locallyIntegrable (μ := μ) x
  convert this using 1
  rfl

theorem mollifyFun_apply' (ρ : ContDiffBump (0 : E)) (Φ : E → F) (x : E) :
    mollifyFun ρ μ Φ x = ∫ t, ρ.normed μ (x - t) • Φ t ∂μ := by
  rw [mollifyFun_apply, ← integral_sub_left_eq_self (fun t ↦ ρ.normed μ (x - t) • Φ t) μ x]
  simp only [sub_sub_cancel]

/-- Mollification commutes with the divergence. -/
theorem divCLM_mollify (ρ : ContDiffBump (0 : E)) (Φ : 𝓓(Ω', E))
    (h : ∀ x ∈ tsupport Φ, closedBall x ρ.rOut ⊆ Ω) (x : E) :
    divCLM (mollify μ ρ Φ h) x = mollifyFun ρ μ (divCLM Φ) x := by
  have hint : Integrable (fun t ↦ ρ.normed μ (x - t) • fderiv ℝ Φ t) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (ρ.continuous_normed.comp (continuous_const.sub continuous_id)).smul
        (Φ.contDiff.continuous_fderiv (by simp))
    · refine (Φ.hasCompactSupport.fderiv ℝ).mono' fun t ht ↦ subset_closure ?_
      intro h0
      exact ht (by simp [h0])
  rw [divCLM_apply, show ⇑(mollify μ ρ Φ h) = mollifyFun ρ μ Φ from rfl,
    (hasFDerivAt_mollifyFun μ ρ Φ x).fderiv, mollifyFun_apply', ← traceCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [divCLM_apply, traceCLM_apply]

theorem norm_mollifyFun_le (ρ : ContDiffBump (0 : E)) {Φ : E → F} {r : ℝ}
    (hΦ : ∀ y, ‖Φ y‖ ≤ r) (x : E) : ‖mollifyFun ρ μ Φ x‖ ≤ r := by
  rw [mollifyFun_apply]
  calc ‖∫ t, ρ.normed μ t • Φ (x - t) ∂μ‖ ≤ ∫ t, ρ.normed μ t * r ∂μ := by
        refine norm_integral_le_of_norm_le (ρ.integrable_normed (μ := μ).mul_const r)
          (Eventually.of_forall fun t ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hΦ _) (ρ.nonneg_normed t)
    _ = r := by rw [integral_mul_const, ρ.integral_normed (μ := μ), one_mul]

/-- Duality: mollification is self-adjoint (the mollifier being even). -/
theorem integral_mollifyFun_mul (ρ : ContDiffBump (0 : E)) {f : E → ℝ} (hf : Integrable f μ)
    {ψ : E → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    ∫ x, mollifyFun ρ μ f x * ψ x ∂μ = ∫ y, f y * mollifyFun ρ μ ψ y ∂μ := by
  have hint : Integrable (Function.uncurry fun x y : E ↦ ρ.normed μ (x - y) * f y * ψ x)
      (μ.prod μ) := by
    obtain ⟨C, hC⟩ := hψs.exists_bound_of_continuous hψc
    have h := hf.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ.integrable_normed (μ := μ))
    have h2 := h.bdd_mul (hψc.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hC p.1)
    refine h2.congr (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [Function.uncurry_def]
    ring
  have hsymm (x y : E) : ρ.normed μ (y - x) = ρ.normed μ (x - y) := by
    rw [← neg_sub, ρ.normed_neg]
  calc ∫ x, mollifyFun ρ μ f x * ψ x ∂μ
      = ∫ x, ∫ y, ρ.normed μ (x - y) * f y * ψ x ∂μ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [mollifyFun_apply', ← integral_mul_const]
        simp only [smul_eq_mul]
    _ = ∫ y, ∫ x, ρ.normed μ (x - y) * f y * ψ x ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ y, f y * mollifyFun ρ μ ψ y ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [mollifyFun_apply', ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [smul_eq_mul, hsymm]
        ring

section L1

theorem integrable_mollify_integrand (ρ : ContDiffBump (0 : E)) {g : E → ℝ} (hg : Integrable g μ)
    (x : E) : Integrable (fun t ↦ ρ.normed μ t • g (x - t)) μ := by
  obtain ⟨C, hC⟩ := (ρ.hasCompactSupport_normed (μ := μ)).exists_bound_of_continuous
    ρ.continuous_normed
  exact (hg.comp_sub_left x).bdd_smul C (ρ.continuous_normed (μ := μ)).aestronglyMeasurable
    (Eventually.of_forall hC)

theorem mollifyFun_sub (ρ : ContDiffBump (0 : E)) {g h : E → ℝ} (hg : Integrable g μ)
    (hh : Integrable h μ) (x : E) :
    mollifyFun ρ μ g x - mollifyFun ρ μ h x = mollifyFun ρ μ (g - h) x := by
  simp only [mollifyFun_apply, Pi.sub_apply, smul_sub]
  rw [integral_sub (integrable_mollify_integrand μ ρ hg x) (integrable_mollify_integrand μ ρ hh x)]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem norm_mollifyFun_le_mollifyFun_norm (ρ : ContDiffBump (0 : E)) {g : E → F} (x : E) :
    ‖mollifyFun ρ μ g x‖ ≤ mollifyFun ρ μ (fun y ↦ ‖g y‖) x := by
  rw [mollifyFun_apply, mollifyFun_apply]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (Eventually.of_forall fun t ↦ ?_)))
  simp only [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t), smul_eq_mul]

theorem mollifyFun_mono (ρ : ContDiffBump (0 : E)) {g₁ g₂ : E → ℝ} (h₁ : Integrable g₁ μ)
    (h₂ : Integrable g₂ μ) (h : ∀ y, g₁ y ≤ g₂ y) (x : E) :
    mollifyFun ρ μ g₁ x ≤ mollifyFun ρ μ g₂ x := by
  rw [mollifyFun_apply, mollifyFun_apply]
  refine integral_mono (integrable_mollify_integrand μ ρ h₁ x)
    (integrable_mollify_integrand μ ρ h₂ x) fun t ↦ ?_
  exact mul_le_mul_of_nonneg_left (h _) (ρ.nonneg_normed t)

theorem integrable_mollifyFun (ρ : ContDiffBump (0 : E)) {g : E → ℝ} (hg : Integrable g μ) :
    Integrable (mollifyFun ρ μ g) μ :=
  (ρ.integrable_normed (μ := μ)).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg

theorem integral_mollifyFun (ρ : ContDiffBump (0 : E)) {g : E → ℝ} (hg : Integrable g μ) :
    ∫ x, mollifyFun ρ μ g x ∂μ = ∫ x, g x ∂μ := by
  have := integral_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) (ρ.integrable_normed (μ := μ))
    hg (μ := μ) (ν := μ)
  simpa [ρ.integral_normed (μ := μ), mollifyFun] using this

/-- **Mollifiers form an approximate identity in `L¹`.** -/
theorem exists_integral_norm_mollifyFun_sub_le {g : E → ℝ} (hg : Integrable g μ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ ρ : ContDiffBump (0 : E), ρ.rOut < δ →
      ∫ x, ‖mollifyFun ρ μ g x - g x‖ ∂μ ≤ ε := by
  obtain ⟨h, hhs, hhint, hhc, hhI⟩ := Integrable.exists_hasCompactSupport_integral_sub_le hg
    (μ := μ) (show 0 < ε / 4 by positivity)
  set K : Set E := closedBall 0 1 + tsupport h with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).add hhs
  set ε₂ : ℝ := ε / (4 * (μ.real K + 1)) with hε₂
  have hμK : 0 ≤ μ.real K := measureReal_nonneg
  have hε₂pos : 0 < ε₂ := by positivity
  obtain ⟨δ₁, hδ₁, hδh⟩ := Metric.uniformContinuous_iff.1
    (hhs.uniformContinuous_of_continuous hhc) ε₂ hε₂pos
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun ρ hρ ↦ ?_⟩
  have hρ1 : ρ.rOut < δ₁ := lt_of_lt_of_le hρ (min_le_left _ _)
  have hρ2 : ρ.rOut ≤ 1 := (lt_of_lt_of_le hρ (min_le_right _ _)).le
  set w : E → ℝ := g - h with hw
  have hwint : Integrable w μ := hg.sub hhI
  -- the pointwise estimate
  have hpt (x : E) : ‖mollifyFun ρ μ g x - g x‖ ≤
      mollifyFun ρ μ (fun y ↦ ‖w y‖) x + ε₂ * K.indicator 1 x + ‖w x‖ := by
    have e1 : mollifyFun ρ μ g x - g x = mollifyFun ρ μ w x + (mollifyFun ρ μ h x - h x) +
        (h x - g x) := by
      rw [← mollifyFun_sub μ ρ hg hhI x]; ring
    have hhK : ‖mollifyFun ρ μ h x - h x‖ ≤ ε₂ * K.indicator 1 x := by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Pi.one_apply, mul_one, ← dist_eq_norm]
        refine ρ.dist_normed_convolution_le (μ := μ) hhc.aestronglyMeasurable
          fun y hy ↦ (hδh ?_).le
        exact lt_of_lt_of_le (mem_ball.1 hy) hρ1.le
      · rw [indicator_of_notMem hx, mul_zero]
        have h1 : h x = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦ hx
          ⟨0, mem_closedBall_self zero_le_one, x, hx', zero_add x⟩
        have h2 : mollifyFun ρ μ h x = 0 := by
          by_contra hne
          obtain ⟨a, ha, b, hb, hab⟩ :=
            support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ) hne
          refine hx ⟨a, ?_, b, subset_closure hb, hab⟩
          rw [ρ.support_normed_eq] at ha
          exact closedBall_subset_closedBall hρ2 (ball_subset_closedBall ha)
        simp [h1, h2]
    rw [e1]
    have h4 := norm_mollifyFun_le_mollifyFun_norm (F := ℝ) (g := w) μ ρ x
    have h5 : ‖h x - g x‖ = ‖w x‖ := by rw [norm_sub_rev]; rfl
    calc _ ≤ ‖mollifyFun ρ μ w x‖ + ‖mollifyFun ρ μ h x - h x‖ + ‖h x - g x‖ := norm_add₃_le
      _ ≤ _ := by linarith
  have hint1 : Integrable (mollifyFun ρ μ (fun y ↦ ‖w y‖)) μ :=
    integrable_mollifyFun μ ρ hwint.norm
  have hint2 : Integrable (fun x ↦ ε₂ * K.indicator (1 : E → ℝ) x) μ :=
    ((integrable_indicator_iff hKc.measurableSet).2
      (integrableOn_const hKc.measure_lt_top.ne) |>.const_mul ε₂)
  have hleft : Integrable (fun x ↦ ‖mollifyFun ρ μ g x - g x‖) μ :=
    ((integrable_mollifyFun μ ρ hg).sub hg).norm
  calc ∫ x, ‖mollifyFun ρ μ g x - g x‖ ∂μ
      ≤ ∫ x, (mollifyFun ρ μ (fun y ↦ ‖w y‖) x + ε₂ * K.indicator 1 x + ‖w x‖) ∂μ :=
        integral_mono hleft (((hint1.add hint2).add hwint.norm :)) hpt
    _ = ∫ x, ‖w x‖ ∂μ + ε₂ * μ.real K + ∫ x, ‖w x‖ ∂μ := by
        have hint12 : Integrable (fun x ↦ mollifyFun ρ μ (fun y ↦ ‖w y‖) x +
            ε₂ * K.indicator (1 : E → ℝ) x) μ := hint1.add hint2
        rw [integral_add hint12 hwint.norm, integral_add hint1 hint2,
          integral_mollifyFun μ ρ hwint.norm, integral_const_mul]
        simp [integral_indicator hKc.measurableSet]
    _ ≤ ε / 4 + ε / 4 + ε / 4 := by
        have h3 : ε₂ * μ.real K ≤ ε / 4 := by
          rw [hε₂, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have : ∫ x, ‖w x‖ ∂μ ≤ ε / 4 := hhint
        linarith
    _ ≤ ε := by linarith

end L1

section Variation

variable [(volume : Measure E).IsAddHaarMeasure]

/-- **Mollification does not increase the variation:** if `closedBall x ρ.rOut ⊆ Ω` for every
`x ∈ Ω'`, then `V(f ⋆ ρ, Ω') ≤ V(f, Ω)`. Here `f` is extended by `0` outside `Ω`. -/
theorem variation_mollifyFun_le {f : E → ℝ} (hf : IntegrableOn f Ω) (ρ : ContDiffBump (0 : E))
    (h : ∀ x ∈ Ω', closedBall x ρ.rOut ⊆ Ω) :
    variation Ω' (mollifyFun ρ volume ((Ω : Set E).indicator f)) ≤ variation Ω f := by
  have hf1 : Integrable ((Ω : Set E).indicator f) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  set Ψ := mollify volume ρ Φ (fun x hx ↦ h x (Φ.tsupport_subset hx)) with hΨ
  have hnorm : ∀ x, ‖Ψ x‖ ≤ 1 := fun x ↦ norm_mollifyFun_le volume ρ hΦ x
  refine le_trans (le_of_eq ?_) (le_variation Ψ hnorm)
  congr 1
  calc ∫ x, mollifyFun ρ volume ((Ω : Set E).indicator f) x * divCLM Φ x
      = ∫ y, (Ω : Set E).indicator f y * mollifyFun ρ volume (divCLM Φ) y :=
        integral_mollifyFun_mul volume ρ hf1 (divCLM Φ).continuous (divCLM Φ).hasCompactSupport
    _ = ∫ y, (Ω : Set E).indicator f y * divCLM Ψ y := by
        simp only [hΨ, divCLM_mollify volume ρ Φ _]
    _ = ∫ y, f y * divCLM Ψ y := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ (Ω : Set E)
        · simp [indicator_of_mem hy]
        · simp [indicator_of_notMem hy, (divCLM Ψ).zero_on_compl hy]

/-- Mollified functions converge to `f` against test functions. -/
theorem tendsto_integral_mollifyFun_mul {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ρ : ι → ContDiffBump (0 : E)} (hρ : Tendsto (fun k ↦ (ρ k).rOut) l (𝓝 0)) {g : E → ℝ}
    (hg : Integrable g) (ψ : 𝓓(Ω', ℝ)) :
    Tendsto (fun k ↦ ∫ x, mollifyFun (ρ k) volume g x * ψ x) l (𝓝 (∫ x, g x * ψ x)) := by
  have hdual k : ∫ x, mollifyFun (ρ k) volume g x * ψ x =
      ∫ y, g y * mollifyFun (ρ k) volume ψ y :=
    integral_mollifyFun_mul volume (ρ k) hg ψ.continuous ψ.hasCompactSupport
  simp only [hdual]
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖ * C) ?_ ?_
    (hg.norm.mul_const C) ?_
  · exact Eventually.of_forall fun k ↦ hg.aestronglyMeasurable.mul
      (mollifyFun_contDiff volume (ρ k) ψ).continuous.aestronglyMeasurable
  · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun y ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_mollifyFun_le volume (ρ k) hC y) (norm_nonneg _)
  · refine Eventually.of_forall fun y ↦ ?_
    exact (ContDiffBump.convolution_tendsto_right_of_continuous hρ ψ.continuous y).const_mul
      (g y)

/-- **Lower semicontinuity along mollifications**: `V(f, Ω') ≤ liminf V(f ⋆ ρ_k, Ω')`. -/
theorem variation_le_liminf_mollifyFun {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {ρ : ι → ContDiffBump (0 : E)}
    (hρ : Tendsto (fun k ↦ (ρ k).rOut) l (𝓝 0)) {f : E → ℝ} (hf : IntegrableOn f Ω)
    (hΩ : Ω' ≤ Ω) :
    variation Ω' f ≤
      liminf (fun k ↦ variation Ω' (mollifyFun (ρ k) volume ((Ω : Set E).indicator f))) l := by
  have hf1 : Integrable ((Ω : Set E).indicator f) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf
  refine variation_le_liminf fun ψ ↦ ?_
  have h := tendsto_integral_mollifyFun_mul hρ hf1 ψ
  convert h using 2
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ (Ω' : Set E)
  · simp [indicator_of_mem (hΩ hy)]
  · simp [ψ.zero_on_compl hy]

/-- **Local smooth approximation.** If `Ω'` stays at distance `r₀ > 0` from the complement of `Ω`
and `f` is integrable on `Ω`, there are smooth functions `f k → f` in the sense of distributions
on `Ω'` with `V(f, Ω') ≤ liminf V(f k, Ω')` and `V(f k, Ω') ≤ V(f, Ω)` for all `k`. -/
theorem exists_smooth_approx {f : E → ℝ} (hf : IntegrableOn f Ω) (hΩ : Ω' ≤ Ω) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (h : ∀ x ∈ Ω', closedBall x r₀ ⊆ Ω) :
    ∃ fk : ℕ → E → ℝ, (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fk k)) ∧
      (∀ ψ : 𝓓(Ω', ℝ), Tendsto (fun k ↦ ∫ x, fk k x * ψ x) atTop (𝓝 (∫ x, f x * ψ x))) ∧
      variation Ω' f ≤ liminf (fun k ↦ variation Ω' (fk k)) atTop ∧
      ∀ k, variation Ω' (fk k) ≤ variation Ω f := by
  have hpos (k : ℕ) : 0 < r₀ / ((k + 1 : ℕ) : ℝ) := by positivity
  let ρ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨r₀ / ((k + 1 : ℕ) : ℝ) / 2, r₀ / ((k + 1 : ℕ) : ℝ), by have := hpos k; positivity,
      by have := hpos k; linarith⟩
  have hρ : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat r₀).comp (tendsto_add_atTop_nat 1)
  have hρle (k : ℕ) : (ρ k).rOut ≤ r₀ := by
    change r₀ / ((k + 1 : ℕ) : ℝ) ≤ r₀
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  have hf1 : Integrable ((Ω : Set E).indicator f) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf
  refine ⟨fun k ↦ mollifyFun (ρ k) volume ((Ω : Set E).indicator f), fun k ↦ ?_,
    fun ψ ↦ ?_, variation_le_liminf_mollifyFun hρ hf hΩ, fun k ↦ ?_⟩
  · exact (ρ k).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).contDiff_normed hf1.locallyIntegrable
  · have h := tendsto_integral_mollifyFun_mul hρ hf1 ψ
    convert h using 2
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ (Ω' : Set E)
    · simp [indicator_of_mem (hΩ hy)]
    · simp [ψ.zero_on_compl hy]
  · exact variation_mollifyFun_le hf (ρ k) fun x hx ↦ (closedBall_subset_closedBall (hρle k)).trans
      (h x hx)

end Variation

end BV
