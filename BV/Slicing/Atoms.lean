/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Slicing.Basic
import BV.Decomposition.CantorPart

/-!
# Atoms of the derivative of a function of one variable

Let `Ω ⊆ ℝ` be open and `f ∈ BV(Ω)`. If `f` has an approximate limit `a` at `x`, then `Df` has no
atom at `x`: testing with `φ_r(t) = ψ((t - x)/r)`,
`∫ f φ_r' = ∫ (f - a) φ_r' = O(⨍_{B_r(x)} |f - a|)` tends to `0`, while `-∫ φ_r dDf → -Df({x})`.
Consequently, if the singular part `D^s f` is concentrated on a countable set, then
`f ∈ SBV(Ω)`. (In dimension one the fine theory of `BV/Fine`, which assumes `n ≥ 2`, does not
apply; this direct argument is enough for slices.)

## Main declarations

* `MemBV.totalVariation_singleton_eq_zero`: `|Df|({x}) = 0` if `x ∉ S_f`.
* `MemBV.isSBV_of_countable`: `f ∈ SBV(Ω)` if `|D^s f|` is concentrated on a countable set.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal ContDiff

noncomputable section

namespace BV

variable {Ω : Opens ℝ} {f : ℝ → ℝ}

/-- **`Df` has no atom at a point of approximate continuity.** -/
theorem MemBV.totalVariation_singleton_eq_zero (hf : MemBV Ω f) {x : Ω}
    (hx : x ∉ approxDiscSetIn Ω f) : totalVariation Ω f {x} = 0 := by
  set F := (Ω : Set ℝ).indicator f with hF
  obtain ⟨a, ha⟩ : ∃ a, HasApproxLimit F x a := not_not.1 hx
  have hFi : Integrable F := (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x x.2
  -- the bump function and the radii
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hbs : ContDiff ℝ ∞ (⇑b) := b.contDiff
  obtain ⟨M, hM⟩ := (b.hasCompactSupport.deriv).exists_bound_of_continuous
    (hbs.continuous_deriv (by simp))
  set r : ℕ → ℝ := fun k ↦ δ / (k + 2) with hr
  have hr0 : ∀ k, 0 < r k := fun k ↦ by positivity
  have hrδ : ∀ k, r k < δ := fun k ↦ by
    rw [hr, div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hrlim : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hr0⟩
    have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_const_nhds (x := δ)).div_atTop h2
  -- the test functions
  set g : ℕ → ℝ → ℝ := fun k t ↦ b ((t - x) / r k) with hg
  have hgs : ∀ k, ContDiff ℝ ∞ (g k) := fun k ↦
    hbs.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hgsupp : ∀ k, tsupport (g k) ⊆ closedBall (x : ℝ) (r k) := fun k ↦ by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_closedBall
    have h1 : (t - x) / r k ∈ ball (0 : ℝ) 1 := by rw [← b.support_eq]; exact ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos (hr0 k),
      div_lt_one (hr0 k)] at h1
    rw [mem_closedBall, Real.dist_eq]; exact h1.le
  have hgΩ : ∀ k, closedBall (x : ℝ) (r k) ⊆ Ω := fun k ↦
    (closedBall_subset_ball (hrδ k)).trans hδΩ
  let φ : ℕ → 𝓓(Ω, ℝ) := fun k ↦ ⟨g k, hgs k,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hgsupp k),
    (hgsupp k).trans (hgΩ k)⟩
  have hφ : ∀ k t, φ k t = g k t := fun _ _ ↦ rfl
  -- the derivative of the test functions
  have hderiv : ∀ k t, lineDeriv ℝ (φ k) t 1 = deriv b ((t - x) / r k) / r k := fun k t ↦ by
    rw [lineDeriv_real]
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - x) / r k) (1 / r k) t :=
      ((hasDerivAt_id t).sub_const _).div_const _
    have h2 := ((hbs.differentiable (by simp)) ((t - x) / r k)).hasDerivAt.comp t h1
    rw [show (⇑(φ k) : ℝ → ℝ) = ⇑b ∘ fun t ↦ (t - x) / r k from rfl, h2.deriv]
    ring
  have hdbd : ∀ k t, |lineDeriv ℝ (φ k) t 1| ≤
      (closedBall (x : ℝ) (r k)).indicator (fun _ ↦ M / r k) t := fun k t ↦ by
    rw [hderiv]
    by_cases ht : t ∈ closedBall (x : ℝ) (r k)
    · rw [indicator_of_mem ht, abs_div, abs_of_pos (hr0 k)]
      exact div_le_div_of_nonneg_right ((Real.norm_eq_abs _).symm.trans_le (hM _)) (hr0 k).le
    · rw [indicator_of_notMem ht]
      have h1 : (t - x) / r k ∉ tsupport b := by
        rw [b.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div,
          abs_of_pos (hr0 k), div_le_one (hr0 k)]
        rw [mem_closedBall, Real.dist_eq] at ht; exact ht
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ h1 (tsupport_deriv_subset h), zero_div,
        abs_zero]
  have hLi : ∀ k, Integrable fun t ↦ lineDeriv ℝ (φ k) t 1 := fun k ↦ by
    refine Integrable.mono' (IntegrableOn.integrable_indicator
      (integrableOn_const (measure_closedBall_lt_top (x := (x : ℝ)) (r := r k)).ne)
      measurableSet_closedBall) ?_ (ae_of_all _ fun t ↦ (Real.norm_eq_abs _).trans_le (hdbd k t))
    rw [funext (hderiv k)]
    exact (((hbs.continuous_deriv (by simp)).comp (by fun_prop)).div_const _).aestronglyMeasurable
  -- `∫ ∂φ = 0`
  have hzero : ∀ k, ∫ t, lineDeriv ℝ (φ k) t 1 = 0 := fun k ↦ by
    have h := integral_mul_deriv_testFunction (g := fun _ ↦ (1 : ℝ)) contDiff_const (φ k)
    simp only [one_mul, deriv_const', zero_mul, integral_zero, neg_zero] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun t ↦ lineDeriv_real _ t)
  -- the left-hand side tends to zero
  have hL : Tendsto (fun k ↦ ∫ t, f t * lineDeriv ℝ (φ k) t 1) atTop (𝓝 0) := by
    have hint : ∀ k, IntegrableOn (fun t ↦ |F t - a|) (closedBall (x : ℝ) (r k)) := fun k ↦
      (hFi.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).abs
    have hbound : ∀ k, |∫ t, f t * lineDeriv ℝ (φ k) t 1| ≤
        2 * M * ⨍ t in closedBall (x : ℝ) (r k), |F t - a| := fun k ↦ by
      have e1 : ∫ t, f t * lineDeriv ℝ (φ k) t 1 = ∫ t, (F t - a) * lineDeriv ℝ (φ k) t 1 := by
        have hi := integrable_mul_lineDeriv (Ω := Ω) hf.1 (φ k) 1
        have hi' : Integrable fun t ↦ a * lineDeriv ℝ (φ k) t 1 := (hLi k).const_mul a
        simp only [sub_mul]
        rw [integral_sub (hi.congr (ae_of_all _ fun t ↦ ?_)) hi', integral_const_mul, hzero,
          mul_zero, sub_zero]
        · refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          by_cases ht : t ∈ (Ω : Set ℝ)
          · simp [hF, ht]
          · have : t ∉ closedBall (x : ℝ) (r k) := fun h ↦ ht (hgΩ k h)
            have h0 := hdbd k t
            rw [indicator_of_notMem this] at h0
            simp [abs_nonpos_iff.1 h0]
        · by_cases ht : t ∈ (Ω : Set ℝ)
          · simp [hF, ht]
          · have : t ∉ closedBall (x : ℝ) (r k) := fun h ↦ ht (hgΩ k h)
            have h0 := hdbd k t
            rw [indicator_of_notMem this] at h0
            simp [abs_nonpos_iff.1 h0]
      rw [e1, setAverage_eq, Real.volume_real_closedBall (hr0 k).le, smul_eq_mul]
      calc |∫ t, (F t - a) * lineDeriv ℝ (φ k) t 1|
          ≤ ∫ t, (closedBall (x : ℝ) (r k)).indicator (fun t ↦ M / r k * |F t - a|) t := by
            refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
              (ae_of_all _ fun _ ↦ abs_nonneg _) (IntegrableOn.integrable_indicator
                (Integrable.const_mul (hint k) (M / r k)) measurableSet_closedBall)
                (ae_of_all _ fun t ↦ ?_))
            beta_reduce
            rw [abs_mul, mul_comm]
            by_cases ht : t ∈ closedBall (x : ℝ) (r k)
            · have h1 := hdbd k t
              rw [indicator_of_mem ht] at h1 ⊢
              exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            · have h1 := hdbd k t
              rw [indicator_of_notMem ht] at h1 ⊢
              rw [abs_nonpos_iff.1 h1, abs_zero, zero_mul]
        _ = M / r k * ∫ t in closedBall (x : ℝ) (r k), |F t - a| := by
            rw [integral_indicator measurableSet_closedBall, integral_const_mul]
        _ = 2 * M * ((2 * r k)⁻¹ * ∫ t in closedBall (x : ℝ) (r k), |F t - a|) := by
            field_simp [(hr0 k).ne']
    have hlim := ha.comp hrlim
    refine squeeze_zero_norm (fun k ↦ (Real.norm_eq_abs _).trans_le (hbound k)) ?_
    simpa using hlim.const_mul (2 * M)
  -- the right-hand side tends to `Df({x})`
  obtain ⟨hpm, hpn, -⟩ := hf.polarDensity_spec
  set p : Ω → ℝ := fun z ↦ polarDensity Ω f z 1 with hp
  have hR : Tendsto (fun k ↦ ∫ z : Ω, φ k z * p z ∂(totalVariation Ω f)) atTop
      (𝓝 (∫ z in ({x} : Set Ω), p z ∂(totalVariation Ω f))) := by
    rw [← integral_indicator (measurableSet_singleton x)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun k ↦ (((φ k).continuous.comp continuous_subtype_val).measurable.mul
        (hpm.apply_continuousLinearMap 1)).aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · filter_upwards [hpn] with z hz
      rw [norm_mul, hφ, Real.norm_of_nonneg (b.nonneg' _)]
      have h1 : ‖p z‖ ≤ 1 := by
        simpa [hp, hz] using (polarDensity Ω f z).le_opNorm 1
      calc _ ≤ 1 * ‖p z‖ := mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
        _ ≤ 1 := by rw [one_mul]; exact h1
    · by_cases hz : z = x
      · subst hz
        rw [indicator_of_mem (mem_singleton _)]
        refine tendsto_const_nhds.congr fun k ↦ ?_
        rw [hφ, hg]
        simp [b.one_of_mem_closedBall (show (0 : ℝ) ∈ closedBall 0 (1 / 2) by simp)]
      · rw [indicator_of_notMem (by simpa using hz)]
        have hd : 0 < dist (z : ℝ) x := dist_pos.2 fun h ↦ hz (Subtype.ext h)
        have hev : ∀ᶠ k in atTop, r k < dist (z : ℝ) x :=
          (tendsto_nhdsWithin_iff.1 hrlim).1.eventually (gt_mem_nhds hd)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        rw [hφ, image_eq_zero_of_notMem_tsupport fun h ↦ (not_le.2 hk) (hgsupp k h), zero_mul]
  -- conclusion
  have heq : ∀ k, ∫ t, f t * lineDeriv ℝ (φ k) t 1 =
      -∫ z : Ω, φ k z * p z ∂(totalVariation Ω f) := fun k ↦
    hf.integral_mul_lineDeriv_eq_polar (φ k) 1
  have hlim0 : ∫ z in ({x} : Set Ω), p z ∂(totalVariation Ω f) = 0 := by
    have h1 : Tendsto (fun k ↦ ∫ z : Ω, φ k z * p z ∂(totalVariation Ω f)) atTop (𝓝 0) := by
      simpa [heq] using hL.neg
    exact tendsto_nhds_unique hR h1
  rw [integral_singleton, smul_eq_mul] at hlim0
  by_contra hne
  have hx1 : ‖polarDensity Ω f x‖ = 1 := by
    by_contra h
    exact hne (measure_mono_null (by simpa using h) (ae_iff.1 hpn))
  have hp1 : p x ≠ 0 := by
    intro h
    rw [norm_eq_abs_apply_one] at hx1
    rw [show polarDensity Ω f x 1 = p x from rfl, h, abs_zero] at hx1
    exact zero_ne_one hx1
  rcases mul_eq_zero.1 hlim0 with h | h
  · exact hne ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h)
  · exact hp1 h

/-- **A criterion for `SBV` in one dimension**: if the singular part of `Df` is concentrated on a
countable set, then `f ∈ SBV(Ω)`. -/
theorem MemBV.isSBV_of_countable (hf : MemBV Ω f) {C : Set Ω} (hC : C.Countable)
    (h : (derivSing Ω f).variation (V := ℝ →L[ℝ] ℝ) Cᶜ = 0) : IsSBV Ω f := by
  refine hf.isSBV_iff.2 (measure_mono_null (t := Cᶜ ∪ (C \ approxDiscSetIn Ω f))
    (fun z hz ↦ ?_) (measure_union_null h ?_))
  · by_cases hzC : z ∈ C
    · exact Or.inr ⟨hzC, hz⟩
    · exact Or.inl hzC
  · have hle : (derivSing Ω f).variation (V := ℝ →L[ℝ] ℝ) ≤ totalVariation Ω f := by
      rw [totalVariation_eq_add]; exact Measure.le_add_left le_rfl
    rw [← biUnion_of_singleton (C \ approxDiscSetIn Ω f)]
    refine (measure_biUnion_null_iff (hC.mono sdiff_subset)).2 fun z hz ↦ ?_
    exact le_antisymm ((hle _).trans (hf.totalVariation_singleton_eq_zero hz.2).le) bot_le

end BV
