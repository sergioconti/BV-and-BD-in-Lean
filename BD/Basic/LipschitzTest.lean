/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.NullSets

/-!
# Lipschitz test functions

The equation `∂_ξ (u·ξ) = ⟨Eu ξ, ξ⟩` holds also for Lipschitz test functions `φ` with compact
support in `Ω`, with the directional derivative `lineDeriv ℝ φ x ξ` (which exists almost everywhere
by Rademacher's theorem). Proof: mollify `φ`; `∂_ξ (φ ⋆ ρ) = (∂_ξ φ) ⋆ ρ` by dominated convergence
of difference quotients, and `(∂_ξ φ) ⋆ ρ_ε → ∂_ξ φ` almost everywhere.

## Main declarations

* `fderiv_normed_convolution_lipschitz`: `∂_v (ρ ⋆ φ) = ρ ⋆ ∂_v φ` for Lipschitz `φ`.
* `IsStrain.integral_direction_lipschitz`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Convolution ContDiff

noncomputable section

namespace BD

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]

/-- The derivative of the mollification of a Lipschitz function is the mollification of its
line derivative (which exists almost everywhere by Rademacher's theorem). -/
theorem fderiv_normed_convolution_lipschitz (ρ : ContDiffBump (0 : G)) {φ : G → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (x v : G) :
    fderiv ℝ (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ) x v =
      (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun y ↦ lineDeriv ℝ φ y v) x := by
  set ψ := ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] φ
  have hd : ContDiff ℝ ∞ ψ := ρ.hasCompactSupport_normed.contDiff_convolution_left _
    ρ.contDiff_normed hφ.continuous.locallyIntegrable
  have h1 := ((hd.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  refine tendsto_nhds_unique h1 ?_
  have hi : ∀ y, Integrable (fun t ↦ ρ.normed μ t * φ (y - t)) μ := fun y ↦
    (ρ.continuous_normed.mul (hφ.continuous.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport ρ.hasCompactSupport_normed.mul_right
  have e : ∀ s : ℝ, s⁻¹ • (ψ (x + s • v) - ψ x) =
      ∫ t, ρ.normed μ t * (s⁻¹ * (φ (x - t + s • v) - φ (x - t))) ∂μ := fun s ↦ by
    simp only [ψ, convolution_lsmul, smul_eq_mul]
    rw [← integral_sub (hi _) (hi _), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [sub_add_eq_add_sub]
    ring
  simp only [e, convolution_lsmul, smul_eq_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ρ.normed μ t * (L * ‖v‖))
    (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ ?_)
    (ρ.integrable_normed.mul_const _) ?_
  · exact (ρ.continuous_normed.mul (continuous_const.mul ((hφ.continuous.comp
      ((continuous_const.sub continuous_id).add continuous_const)).sub
      (hφ.continuous.comp (continuous_const.sub continuous_id))))).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed t)
    rcases eq_or_ne s 0 with rfl | hs
    · simp only [inv_zero, zero_smul, add_zero, sub_self, mul_zero, norm_zero]; positivity
    have := hφ.norm_sub_le (x - t + s • v) (x - t)
    rw [add_sub_cancel_left, norm_smul] at this
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hs)]
    calc ‖φ (x - t + s • v) - φ (x - t)‖ ≤ L * (‖s‖ * ‖v‖) := this
      _ = ‖s‖ * (L * ‖v‖) := by ring
  · filter_upwards [(μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (hφ.ae_lineDifferentiableAt v)] with t ht
    exact (ht.hasLineDerivAt.tendsto_slope_zero.const_mul (ρ.normed μ t)).congr
      fun s ↦ by simp [smul_eq_mul]

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-- **`∂_ξ (u·ξ) = ⟨Eu ξ, ξ⟩` tested with Lipschitz functions.** -/
theorem IsStrain.integral_direction_lipschitz (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (ξ : E n) {φ : E n → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hs : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    ∫ x, ⟪u x, ξ⟫ * lineDeriv ℝ φ x ξ = - ∫ x, φ x * quad (σ x) ξ ∂m := by
  obtain ⟨δ, hδ, hδΩ⟩ := hs.isCompact.exists_cthickening_subset_open hΩ hsupp
  set K := cthickening δ (tsupport φ)
  have hK : IsCompact K := hs.isCompact.cthickening
  have hKc : IsClosed K := isClosed_cthickening
  have hφK : ∀ x ∉ K, x ∉ tsupport φ := fun x hx h' ↦ hx (self_subset_cthickening _ h')
  -- the mollifiers
  have hr : ∀ k : ℕ, 0 < δ / (k + 1) := fun k ↦ by positivity
  let ρ : ℕ → ContDiffBump (0 : E n) := fun k ↦
    ⟨δ / (k + 1) / 2, δ / (k + 1), half_pos (hr k), half_lt_self (hr k)⟩
  have hρ : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 1)).congr
      fun k ↦ by simp [ρ]
  have hρδ : ∀ k, (ρ k).rOut ≤ δ := fun k ↦
    div_le_self hδ.le (by simp)
  set ψ : ℕ → E n → ℝ := fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hψd : ∀ k, ContDiff ℝ ∞ (ψ k) := fun k ↦
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left _ (ρ k).contDiff_normed
      hφ.continuous.locallyIntegrable
  have hψt : ∀ k, tsupport (ψ k) ⊆ K := fun k ↦ by
    refine closure_minimal (fun x hx ↦ ?_) hKc
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset _ hx
    rw [(ρ k).support_normed_eq, mem_ball_zero_iff] at ha
    refine mem_cthickening_of_dist_le _ b _ _ (subset_tsupport _ hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact ha.le.trans (hρδ k)
  have hψc : ∀ k, HasCompactSupport (ψ k) := fun k ↦
    hK.of_isClosed_subset isClosed_closure (hψt k)
  have heq := fun k ↦ h.integral_direction hu ξ (hψd k) (hψc k) ((hψt k).trans hδΩ)
  -- the left side
  have huK : IntegrableOn u K := hu.integrableOn_compact_subset hδΩ hK
  have hL : Tendsto (fun k ↦ ∫ x, ⟪u x, ξ⟫ * fderiv ℝ (ψ k) x ξ) atTop
      (𝓝 (∫ x, ⟪u x, ξ⟫ * lineDeriv ℝ φ x ξ)) := by
    have e1 : ∀ k, ∫ x, ⟪u x, ξ⟫ * fderiv ℝ (ψ k) x ξ =
        ∫ x in K, ⟪u x, ξ⟫ * fderiv ℝ (ψ k) x ξ := fun k ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [show fderiv ℝ (ψ k) x = 0 from Function.notMem_support.1 fun h' ↦
          hx (hψt k (support_fderiv_subset ℝ h'))]
        simp).symm
    have e2 : ∫ x, ⟪u x, ξ⟫ * lineDeriv ℝ φ x ξ = ∫ x in K, ⟪u x, ξ⟫ * lineDeriv ℝ φ x ξ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [((notMem_tsupport_iff_eventuallyEq.1 (hφK x hx)).lineDeriv_eq (v := ξ))]
        simp [lineDeriv]).symm
    rw [e2]
    simp only [e1]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x‖ * ‖ξ‖ * (L * ‖ξ‖))
      (fun k ↦ ?_) ((huK.norm.mul_const _).mul_const _) (fun k ↦ ?_) ?_
    · exact (huK.aestronglyMeasurable.inner aestronglyMeasurable_const).mul
        (((hψd k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      rw [fderiv_normed_convolution_lipschitz _ hφ, norm_mul]
      refine mul_le_mul (norm_inner_le_norm _ _) ?_ (norm_nonneg _) (by positivity)
      have := dist_convolution_le (μ := volume) (z₀ := (0 : ℝ)) (x₀ := x) (ε := L * ‖ξ‖)
        (by positivity)
        (ρ k).support_normed_eq.subset (ρ k).nonneg_normed (ρ k).integral_normed
        (hφ.locallyIntegrable_lineDeriv ξ).aestronglyMeasurable
        fun y _ ↦ by rw [dist_zero_right]; exact norm_lineDeriv_le_of_lipschitz ℝ hφ
      rwa [dist_zero_right] at this
    · have := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
        (μ := volume) (K := 2) hρ (Eventually.of_forall fun k ↦
          show δ / (k + 1) ≤ 2 * (δ / (k + 1) / 2) by ring_nf; rfl)
        (hφ.locallyIntegrable_lineDeriv ξ)
      filter_upwards [ae_restrict_of_ae this] with x hx
      exact (hx.const_mul _).congr fun k ↦ by rw [fderiv_normed_convolution_lipschitz _ hφ]
  -- the right side
  have hq : IntegrableOn (fun x ↦ quad (σ x) ξ) K m :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (h.integrableOn_entry (i, j) K hδΩ hK).const_mul _
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hR : Tendsto (fun k ↦ ∫ x, ψ k x * quad (σ x) ξ ∂m) atTop
      (𝓝 (∫ x, φ x * quad (σ x) ξ ∂m)) := by
    have e1 : ∀ k, ∫ x, ψ k x * quad (σ x) ξ ∂m = ∫ x in K, ψ k x * quad (σ x) ξ ∂m :=
      fun k ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hψt k h'), zero_mul]).symm
    have e2 : ∫ x, φ x * quad (σ x) ξ ∂m = ∫ x in K, φ x * quad (σ x) ξ ∂m :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (hφK x hx), zero_mul]).symm
    rw [e2]
    simp only [e1]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M * ‖quad (σ x) ξ‖)
      (fun k ↦ (hψd k).continuous.aestronglyMeasurable.mul hq.aestronglyMeasurable)
      (hq.norm.const_mul _) (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦
        (ContDiffBump.convolution_tendsto_right_of_continuous hρ hφ.continuous x).mul_const _)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := dist_convolution_le (μ := volume) (z₀ := (0 : ℝ)) (x₀ := x) hM0
      (ρ k).support_normed_eq.subset (ρ k).nonneg_normed (ρ k).integral_normed
      hφ.continuous.aestronglyMeasurable fun y _ ↦ by rw [dist_zero_right]; exact hM y
    rwa [dist_zero_right] at this
  simp only [heq] at hL
  exact tendsto_nhds_unique hL hR.neg

end BD
