/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Decomposition.W11
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Lipschitz functions are `BV`

## Main declarations

* `variation_le_lintegral_enorm_of_hasWeakLineDeriv`: if `f` has weak line derivatives
  `v ↦ D x v` on `Ω`, then `V(f, Ω) ≤ ∫_Ω ‖D‖`.
* `LipschitzWith.hasWeakLineDeriv`: a Lipschitz function has the a.e. derivative (Rademacher) as
  weak derivative.
* `LipschitzWith.memBV_variation_le`: a compactly supported Lipschitz function is `BV` with
  `V(G, E) ≤ ∫ ‖∇G‖`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal Pointwise
open TestFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- If `f` has weak line derivatives `v ↦ D x v` on `Ω`, then `V(f, Ω) ≤ ∫_Ω ‖D‖`. -/
theorem variation_le_lintegral_enorm_of_hasWeakLineDeriv {f : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (hf : LocallyIntegrableOn f Ω) (hD : ∀ v : E, HasWeakLineDeriv Ω f v (fun x ↦ D x v)) :
    variation Ω f ≤ ∫⁻ x in Ω, ‖D x‖ₑ := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  have hint (i : Fin (Module.finrank ℝ E)) : Integrable
      (fun x ↦ finBasisCoord E i (Φ x) * D x (Module.finBasis ℝ E i)) := by
    simpa only [postcompCLM_apply, Function.comp_apply, smul_eq_mul] using
      (postcompCLM (finBasisCoord E i) Φ).integrable_smul (hD (Module.finBasis ℝ E i)).2.1
  set h : E → ℝ := fun x ↦ D x (Φ x) with hh
  have hhsum (x : E) : h x = ∑ i, finBasisCoord E i (Φ x) * D x (Module.finBasis ℝ E i) := by
    conv_lhs => rw [hh]; simp only; rw [← sum_finBasisCoord_smul (Φ x)]
    simp [map_sum]
  have hhint : Integrable h := by
    have : h = fun x ↦ ∑ i, finBasisCoord E i (Φ x) * D x (Module.finBasis ℝ E i) :=
      funext hhsum
    rw [this]
    exact integrable_finsetSum _ fun i _ ↦ hint i
  have hI : ∫ x, f x * divCLM Φ x = -∫ x, h x := by
    rw [integral_mul_divCLM_eq_of_hasWeakLineDeriv hf (fun i ↦ hD (Module.finBasis ℝ E i)) Φ]
    congr 1
    simp_rw [hhsum]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
  have hle : ∀ x, ‖h x‖ₑ ≤ (Ω : Set E).indicator (fun x ↦ ‖D x‖ₑ) x := by
    intro x
    by_cases hx : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hx]
      refine eNorm_le_iff_norm_le.2 ?_
      calc ‖h x‖ ≤ ‖D x‖ * ‖Φ x‖ := (D x).le_opNorm _
        _ ≤ ‖D x‖ * 1 := by gcongr; exact hΦ x
        _ = ‖D x‖ := mul_one _
    · have : Φ x = 0 := Φ.zero_on_compl hx
      simp [hh, this]
  calc ENNReal.ofReal (∫ x, f x * divCLM Φ x) = ENNReal.ofReal (-∫ x, h x) := by rw [hI]
    _ ≤ ENNReal.ofReal (∫ x, ‖h x‖) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc -∫ x, h x ≤ |∫ x, h x| := neg_le_abs _
          _ ≤ _ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
    _ = ∫⁻ x, ‖h x‖ₑ := ofReal_integral_norm_eq_lintegral_eNorm hhint
    _ ≤ ∫⁻ x, (Ω : Set E).indicator (fun x ↦ ‖D x‖ₑ) x := lintegral_mono hle
    _ = ∫⁻ x in Ω, ‖D x‖ₑ := lintegral_indicator Ω.isOpen.measurableSet _

/-- The variation of a `C¹` function on `Ω` is at most `∫_Ω ‖∇f‖`. -/
theorem variation_le_lintegral_enorm_fderiv_of_contDiffOn {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) : variation Ω f ≤ ∫⁻ x in Ω, ‖fderiv ℝ f x‖ₑ :=
  variation_le_lintegral_enorm_of_hasWeakLineDeriv
    (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) fun v ↦ hf.hasWeakLineDeriv v

/-- Slopes along a sequence `1/(k+1) → 0` converge to the derivative. -/
theorem tendsto_slope_seq {F : ℝ → ℝ} {d : ℝ} (hF : HasDerivAt F d 0) :
    Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1))⁻¹ * (F (1 / ((k : ℝ) + 1)) - F 0)) atTop (𝓝 d) := by
  have h := hF.tendsto_slope_zero
  have hc : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  refine (h.comp hc).congr fun k ↦ ?_
  simp

/-- **A Lipschitz function has its a.e. derivative as weak derivative.** -/
theorem _root_.LipschitzWith.hasWeakLineDeriv {G : E → ℝ} {L : ℝ≥0} (hG : LipschitzWith L G)
    (v : E) :
    HasWeakLineDeriv (⊤ : Opens E) G v (fun x ↦ fderiv ℝ G x v) := by
  have hGc : Continuous G := hG.continuous
  have hgm : Measurable fun x ↦ fderiv ℝ G x v :=
    (measurable_fderiv ℝ G).apply_continuousLinearMap v
  have hgb : ∀ x, ‖fderiv ℝ G x v‖ ≤ L * ‖v‖ := fun x ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hG) (norm_nonneg _))
  have hgli : LocallyIntegrable (fun x ↦ fderiv ℝ G x v) := by
    rw [locallyIntegrable_iff]
    intro k hk
    exact Measure.integrableOn_of_bounded (M := L * ‖v‖) hk.measure_lt_top.ne
      hgm.aestronglyMeasurable (ae_of_all _ hgb)
  rw [hasWeakLineDeriv_iff]
  refine ⟨locallyIntegrableOn_univ.2 hGc.locallyIntegrable, locallyIntegrableOn_univ.2 hgli,
    fun φ ↦ ?_⟩
  obtain ⟨M, hM⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (φ.contDiff.continuous_fderiv (by simp))
  have hφL : LipschitzWith M.toNNReal φ := lipschitzWith_of_nnNorm_fderiv_le
    (φ.contDiff.differentiable (by simp)) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hM x).trans (Real.le_coe_toNNReal M)
  set h : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hh
  have hpos : ∀ k, 0 < h k := fun k ↦ by simp only [hh]; positivity
  have hle1 : ∀ k, h k ≤ 1 := fun k ↦ by
    simp only [hh]
    rw [div_le_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  set F : ℕ → E → ℝ := fun k y ↦ G (y + h k • v) * φ y with hF
  have hGs : ∀ k, Continuous fun y ↦ G (y + h k • v) := fun k ↦
    hGc.comp (continuous_id.add continuous_const)
  have hFint : ∀ k, Integrable (F k) := fun k ↦
    ((hGs k).mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hGφ : Integrable (fun x ↦ G x * φ x) :=
    (hGc.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hshift : ∀ k, ∫ x, F k (x - h k • v) = ∫ x, F k x := fun k ↦
    integral_sub_right_eq_self (F k) (h k • v)
  have heqL : ∀ k, ∫ x, (G (x + h k • v) - G x) / h k * φ x =
      (h k)⁻¹ * ((∫ x, F k x) - ∫ x, G x * φ x) := by
    intro k
    have hk := (hpos k).ne'
    have : (fun x ↦ (G (x + h k • v) - G x) / h k * φ x) =
        fun x ↦ (h k)⁻¹ * (F k x - G x * φ x) := by
      funext x; simp only [hF]; ring
    rw [this, integral_const_mul, integral_sub (hFint k) hGφ]
  have heqR : ∀ k, ∫ x, G x * ((φ (x - h k • v) - φ x) / h k) =
      (h k)⁻¹ * ((∫ x, F k x) - ∫ x, G x * φ x) := by
    intro k
    have hk := (hpos k).ne'
    have : (fun x ↦ G x * ((φ (x - h k • v) - φ x) / h k)) =
        fun x ↦ (h k)⁻¹ * (F k (x - h k • v) - G x * φ x) := by
      funext x; simp only [hF, sub_add_cancel]; ring
    rw [this, integral_const_mul, integral_sub ((hFint k).comp_sub_right _) hGφ, hshift]
  have hL : Tendsto (fun k ↦ ∫ x, (G (x + h k • v) - G x) / h k * φ x) atTop
      (𝓝 (∫ x, fderiv ℝ G x v * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ L * ‖v‖ * ‖φ x‖) (fun k ↦ ?_)
      ?_ (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · exact (((hGs k).sub hGc).div_const _ |>.mul φ.continuous).aestronglyMeasurable
    · exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.const_mul _
    · rw [norm_mul, norm_div, Real.norm_of_nonneg (hpos k).le]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ (hpos k)]
      have := hG.dist_le_mul (x + h k • v) x
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hpos k).le] at this
      calc ‖G (x + h k • v) - G x‖ ≤ L * (h k * ‖v‖) := this
        _ = L * ‖v‖ * h k := by ring
    · filter_upwards [hG.ae_differentiableAt (μ := volume)] with x hx
      refine Tendsto.mul_const _ ?_
      refine (tendsto_slope_seq ((DifferentiableAt.hasFDerivAt hx).hasLineDerivAt v)).congr
        fun k ↦ ?_
      simp [hh, div_eq_inv_mul]
  have hR : Tendsto (fun k ↦ ∫ x, G x * ((φ (x - h k • v) - φ x) / h k)) atTop
      (𝓝 (∫ x, G x * (-fderiv ℝ φ x v))) := by
    set S : Set E := tsupport φ + closedBall (0 : E) ‖v‖ with hS
    have hSc : IsCompact S := φ.hasCompactSupport.isCompact.add (isCompact_closedBall _ _)
    refine tendsto_integral_of_dominated_convergence
      (S.indicator fun x ↦ |G x| * (M.toNNReal * ‖v‖)) (fun k ↦ ?_) ?_
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · exact (hGc.mul (((φ.continuous.comp (continuous_id.sub continuous_const)).sub
        φ.continuous).div_const _)).aestronglyMeasurable
    · refine (integrable_indicator_iff hSc.isClosed.measurableSet).2 ?_
      exact (hGc.abs.mul continuous_const).continuousOn.integrableOn_compact hSc
    · by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, norm_mul, norm_div, Real.norm_of_nonneg (hpos k).le,
          Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [div_le_iff₀ (hpos k)]
        have := hφL.dist_le_mul (x - h k • v) x
        rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (hpos k).le] at this
        calc ‖φ (x - h k • v) - φ x‖ ≤ M.toNNReal * (h k * ‖v‖) := this
          _ = M.toNNReal * ‖v‖ * h k := by ring
      · rw [indicator_of_notMem hx]
        have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦ hx
          ⟨x, hx', 0, by simp, by simp⟩
        have h2 : φ (x - h k • v) = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦ hx
          ⟨x - h k • v, hx', h k • v, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hpos k).le]
            exact mul_le_of_le_one_left (norm_nonneg _) (hle1 k), by simp⟩
        simp [h1, h2]
    · have hd : DifferentiableAt ℝ φ x := φ.contDiff.differentiable (by simp) x
      have h1 := (tendsto_slope_seq ((DifferentiableAt.hasFDerivAt hd).hasLineDerivAt
        (-v))).const_mul (G x)
      rw [map_neg] at h1
      refine h1.congr fun k ↦ ?_
      simp [hh, sub_eq_add_neg, div_eq_inv_mul]
  have hAB := tendsto_nhds_unique (hL.congr heqL) (hR.congr heqR)
  simp only [TestFunction.lineDerivOp_apply', smul_eq_mul]
  calc ∫ x, fderiv ℝ φ x v * G x = -∫ x, G x * (-fderiv ℝ φ x v) := by
        rw [← integral_neg]; congr 1; funext x; ring
    _ = -∫ x, fderiv ℝ G x v * φ x := by rw [hAB]
    _ = _ := by congr 1; congr 1; funext x; ring

theorem _root_.LipschitzWith.memBV_variation_le {G : E → ℝ} {L : ℝ≥0} (hG : LipschitzWith L G)
    (hc : HasCompactSupport G) :
    MemBV (⊤ : Opens E) G ∧ variation (⊤ : Opens E) G ≤ ∫⁻ x, ‖fderiv ℝ G x‖ₑ := by
  have hle : variation (⊤ : Opens E) G ≤ ∫⁻ x, ‖fderiv ℝ G x‖ₑ := by
    simpa using variation_le_lintegral_enorm_of_hasWeakLineDeriv (Ω := ⊤) (D := fderiv ℝ G)
      (hG.continuous.locallyIntegrable.locallyIntegrableOn _) hG.hasWeakLineDeriv
  have hK : IsCompact (tsupport (fderiv ℝ G)) := (hc.fderiv ℝ).isCompact
  have hfin : ∫⁻ x, ‖fderiv ℝ G x‖ₑ < ∞ := by
    calc ∫⁻ x, ‖fderiv ℝ G x‖ₑ
        ≤ ∫⁻ x, (tsupport (fderiv ℝ G)).indicator (fun _ ↦ (L : ℝ≥0∞)) x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ tsupport (fderiv ℝ G)
          · rw [indicator_of_mem hx]
            rw [eNorm_eq_nnNorm]
            exact ENNReal.coe_le_coe.2 (by
              rw [← NNReal.coe_le_coe]; simpa using norm_fderiv_le_of_lipschitz ℝ hG)
          · simp [image_eq_zero_of_notMem_tsupport hx]
      _ = L * volume (tsupport (fderiv ℝ G)) :=
          lintegral_indicator_const (isClosed_tsupport _).measurableSet _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hK.measure_lt_top
  exact ⟨⟨(hG.continuous.integrable_of_hasCompactSupport hc).integrableOn, hle.trans_lt hfin⟩, hle⟩

end BV
