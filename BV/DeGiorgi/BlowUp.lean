/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.BlowUp.Compact
import BV.DeGiorgi.BlowUp.Rigidity

/-!
# De Giorgi's blow-up theorem

At a point `x` of the reduced boundary of `1_A`, the rescaled sets `(A - x)/r` converge in
`L¹_loc` to the half-space `{y | 0 < ν_x y}` as `r → 0`.

Proof: along a sequence `r_k → 0` a subsequence converges to `1_F` (`exists_blowup_subseq`); the
pairing identity (`blowup_pairing_tendsto`) shows `D_w 1_F = 0` for `w ∈ ker ν_x` and
`D_e 1_F ≥ 0`, so `F` is a half-space by `ae_eq_halfSpace_of_distribution`; the density bounds
exclude `∅`, `univ` and shifted half-spaces. Since the limit does not depend on the subsequence,
the full family converges.

## Main declarations

* `blowup_tendsto_halfSpace`: `|((A - x)/r ∆ {ν_x > 0}) ∩ B_R(0)| → 0` as `r ↓ 0`, for every `R`.
* `blowup_subseq_halfSpace`: the same along a subsequence of a given sequence `r_k → 0`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction LineDeriv

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

section Generic

theorem exists_apply_eq_one_of_ne_zero (ν : E →L[ℝ] ℝ) (h : ν ≠ 0) : ∃ e, ν e = 1 := by
  obtain ⟨y, hy⟩ : ∃ y, ν y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (ContinuousLinearMap.ext hc)
  exact ⟨(ν y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩

theorem lintegral_enorm_indicator_sub {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (R : ℝ) :
    ∫⁻ y in ball (0 : E) R, ‖S.indicator (fun _ ↦ (1 : ℝ)) y - T.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ =
      volume (symmDiff S T ∩ ball (0 : E) R) := by
  have h : ∀ y, ‖S.indicator (fun _ ↦ (1 : ℝ)) y - T.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ =
      (symmDiff S T).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hS' : y ∈ S <;> by_cases hT' : y ∈ T <;> simp [Set.indicator, hS', hT', symmDiff_def]
  simp_rw [h]
  rw [lintegral_indicator_const (hS.symmDiff hT), one_mul, Measure.restrict_apply (hS.symmDiff hT)]

/-- `L¹_loc` convergence of indicators implies convergence of pairings with compactly supported
continuous functions. -/
theorem tendsto_integral_indicator_mul {S : ℕ → Set E} {F : Set E} (hS : ∀ k, MeasurableSet (S k))
    (hF : MeasurableSet F) (g : E → ℝ)
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (hconv : ∀ R : ℝ, Tendsto (fun k ↦ ∫⁻ y in ball (0 : E) R,
      ‖(S k).indicator (fun _ ↦ (1 : ℝ)) y - F.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ y, (S k).indicator (fun _ ↦ (1 : ℝ)) y * g y) atTop
      (𝓝 (∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * g y)) := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgs
  obtain ⟨R, hR⟩ : ∃ R, Function.support g ⊆ ball 0 R :=
    (hgs.isCompact.isBounded.subset_ball 0).imp fun _ h ↦ (subset_tsupport g).trans h
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgs
  have hint : ∀ T : Set E, MeasurableSet T →
      Integrable (fun y ↦ T.indicator (fun _ ↦ (1 : ℝ)) y * g y) := by
    intro T hT
    have : (fun y ↦ T.indicator (fun _ ↦ (1 : ℝ)) y * g y) = T.indicator g := by
      funext y; by_cases hy : y ∈ T <;> simp [hy]
    rw [this]; exact hgi.indicator hT
  have hbound : ∀ k, ‖(∫ y, (S k).indicator (fun _ ↦ (1 : ℝ)) y * g y) -
      ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * g y‖ ≤
      M * (∫⁻ y in ball (0 : E) R, ‖(S k).indicator (fun _ ↦ (1 : ℝ)) y -
        F.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ).toReal := by
    intro k
    rw [← integral_sub (hint _ (hS k)) (hint _ hF)]
    have hd : Integrable
        (fun y ↦ (S k).indicator (fun _ ↦ (1 : ℝ)) y - F.indicator (fun _ ↦ (1 : ℝ)) y)
        (volume.restrict (ball (0 : E) R)) := by
      refine Integrable.sub ?_ ?_
      · exact (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).indicator (hS k)
      · exact (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).indicator hF
    have hout : ∀ y ∉ ball (0 : E) R, g y = 0 := fun y hy ↦
      not_not.1 fun h ↦ hy (hR h)
    have e1 : (fun y ↦ (S k).indicator (fun _ ↦ (1 : ℝ)) y * g y -
        F.indicator (fun _ ↦ (1 : ℝ)) y * g y) = fun y ↦
        ((S k).indicator (fun _ ↦ (1 : ℝ)) y - F.indicator (fun _ ↦ (1 : ℝ)) y) * g y := by
      funext y; ring
    rw [e1]
    set d : E → ℝ := fun y ↦ (S k).indicator (fun _ ↦ (1 : ℝ)) y - F.indicator (fun _ ↦ (1 : ℝ)) y
      with hd'
    have hdg : Integrable (fun y ↦ d y * g y) := by
      have := (hint _ (hS k)).sub (hint _ hF)
      refine this.congr (Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.sub_apply, hd']; ring
    calc ‖∫ y, d y * g y‖ ≤ ∫ y, ‖d y * g y‖ := norm_integral_le_integral_norm _
      _ = ∫ y in ball (0 : E) R, ‖d y * g y‖ := by
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
          rw [hout y hy]; simp
      _ ≤ ∫ y in ball (0 : E) R, M * ‖d y‖ := by
          refine integral_mono hdg.norm.integrableOn (hd.norm.const_mul M) fun y ↦ ?_
          simp only [norm_mul]
          nlinarith [norm_nonneg (d y), hM y, norm_nonneg (g y)]
      _ = M * (∫⁻ y in ball (0 : E) R, ‖d y‖ₑ).toReal := by
          rw [integral_const_mul, integral_norm_eq_lintegral_eNorm hd.aestronglyMeasurable]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k ↦ norm_nonneg _) hbound ?_)
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hconv R)).const_mul M
  simpa using this

theorem integral_lineDeriv_testFunction (ψ : 𝓓((⊤ : Opens E), ℝ)) (w : E) :
    ∫ y, lineDeriv ℝ ψ y w = 0 := by
  have hdiff : Differentiable ℝ (ψ : E → ℝ) := ψ.contDiff.differentiable (by simp)
  have hd : ∀ y, HasLineDerivAt ℝ (ψ : E → ℝ) (lineDeriv ℝ ψ y w) y w := fun y ↦ by
    have hy : DifferentiableAt ℝ (ψ : E → ℝ) y := hdiff y
    have := hy.hasFDerivAt.hasLineDerivAt w
    rwa [← hy.lineDeriv_eq_fderiv] at this
  have hc : Continuous fun y ↦ lineDeriv ℝ (ψ : E → ℝ) y w := by
    have h1 : ContDiff ℝ 1 (ψ : E → ℝ) := ψ.contDiff.of_le (by simp)
    have : (fun y ↦ lineDeriv ℝ (ψ : E → ℝ) y w) = fun y ↦ fderiv ℝ (ψ : E → ℝ) y w := by
      ext y
      have hy : DifferentiableAt ℝ (ψ : E → ℝ) y := hdiff y
      exact hy.lineDeriv_eq_fderiv
    rw [this]
    exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport fun y ↦ lineDeriv ℝ (ψ : E → ℝ) y w := by
    refine ψ.hasCompactSupport.mono' ?_
    intro y hy
    by_contra hn
    apply hy
    have : lineDeriv ℝ (ψ : E → ℝ) y w = 0 := by
      have hz : (ψ : E → ℝ) =ᶠ[nhds y] 0 := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        exact ⟨(tsupport (ψ : E → ℝ))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hn,
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz⟩
      exact hz.lineDeriv_eq.trans (by simp [lineDeriv])
    exact this
  have hI : Integrable (fun y ↦ lineDeriv ℝ (ψ : E → ℝ) y w) :=
    hc.integrable_of_hasCompactSupport hcs
  have hψ : Integrable (ψ : E → ℝ) :=
    ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E))
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := fun _ ↦ (1 : ℝ)) (f' := fun _ ↦ (0 : ℝ))
    (g := (ψ : E → ℝ)) (g' := fun y ↦ lineDeriv ℝ (ψ : E → ℝ) y w) (v := w)
    (by simp) (by simpa using hI) (by simpa using hψ)
    (fun x _ ↦ by simpa using (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt w) (fun y _ ↦ hd y)
  simpa using this

/-- A smooth cutoff, `1` on `B_1(0)`, supported in `B_2(0)`, with values in `[0,1]`. -/
theorem exists_testFunction_one_on_ball :
    ∃ ψ : 𝓓((⊤ : Opens E), ℝ), (∀ y, 0 ≤ ψ y) ∧ (∀ y ∈ ball (0 : E) 1, ψ y = 1) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, fun _ _ ↦ trivial⟩, fun y ↦ b.nonneg, fun y hy ↦ ?_⟩
  exact b.one_of_mem_closedBall (ball_subset_closedBall hy)

theorem volume_preimage_dilate (x : E) {r : ℝ} (hr : 0 < r) (T : Set E) :
    volume {y : E | x + r • y ∈ T} = ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) * volume T := by
  have h := Measure.addHaar_preimage_smul (volume : Measure E) hr.ne' ((fun z ↦ x + z) ⁻¹' T)
  rw [measure_preimage_add, abs_of_pos (by positivity)] at h
  exact h

theorem mem_ball_dilate_iff (x : E) {r : ℝ} (hr : 0 < r) (ρ : ℝ) (y : E) :
    x + r • y ∈ ball x (r * ρ) ↔ y ∈ ball (0 : E) ρ := by
  simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
    sub_zero]
  exact mul_lt_mul_iff_right₀ hr

theorem volume_blowupSet_inter_ball {A : Set E} (x : E) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    volume (blowupSet A x r ∩ ball (0 : E) ρ) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) * volume (A ∩ ball x (r * ρ)) := by
  rw [← volume_preimage_dilate x hr]
  congr 1
  ext y
  simp only [blowupSet, mem_inter_iff, mem_ofPred_eq, mem_ball_dilate_iff x hr]

theorem volume_ball_diff_blowupSet {A : Set E} (x : E) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    volume (ball (0 : E) ρ \ blowupSet A x r) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) * volume (ball x (r * ρ) \ A) := by
  rw [← volume_preimage_dilate x hr]
  congr 1
  ext y
  simp only [blowupSet, Set.mem_sdiff, mem_ofPred_eq, mem_ball_dilate_iff x hr]

theorem measurableSet_blowupSet {A : Set E} (hA : MeasurableSet A) (x : E) (r : ℝ) :
    MeasurableSet (blowupSet A x r) :=
  (measurable_const.add (measurable_const.smul measurable_id)) hA

theorem volume_le_of_forall_subset_union {P : ℕ → Set E} {D : ℕ → Set E} {Q : Set E} {m : ℝ≥0∞}
    (hsub : ∀ k, P k ⊆ Q ∪ D k) (hD : Tendsto (fun k ↦ volume (D k)) atTop (𝓝 0))
    (hm : ∀ᶠ k in atTop, m ≤ volume (P k)) : m ≤ volume Q := by
  have h1 : Tendsto (fun k ↦ volume Q + volume (D k)) atTop (𝓝 (volume Q + 0)) :=
    tendsto_const_nhds.add hD
  rw [add_zero] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [hm] with k hk
  exact hk.trans ((measure_mono (hsub k)).trans (measure_union_le _ _))

/-- Scaling of the density bound: `c ρⁿ ≤ |A_r ∩ B_ρ|` if `c (rρ)ⁿ ≤ |A ∩ B_{rρ}(x)|`. -/
theorem ofReal_inv_pow_mul_aux {r ρ : ℝ} (hr : 0 < r) (_hρ : 0 ≤ ρ) (c : ℝ≥0∞) (n : ℕ) :
    ENNReal.ofReal ((r ^ n)⁻¹) * (c * ENNReal.ofReal (r * ρ) ^ n) = c * ENNReal.ofReal ρ ^ n := by
  have ha : ENNReal.ofReal r ^ n ≠ 0 := pow_ne_zero _ (by simpa using hr)
  have ha' : ENNReal.ofReal r ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hr.le,
    ENNReal.ofReal_mul hr.le, mul_pow]
  calc (ENNReal.ofReal r ^ n)⁻¹ * (c * (ENNReal.ofReal r ^ n * ENNReal.ofReal ρ ^ n))
      = ((ENNReal.ofReal r ^ n)⁻¹ * ENNReal.ofReal r ^ n) * (c * ENNReal.ofReal ρ ^ n) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel ha ha', one_mul]

theorem le_volume_blowupSet_inter_ball {A : Set E} {x : E} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ)
    {c : ℝ≥0}
    (h : c * ENNReal.ofReal (r * ρ) ^ (Module.finrank ℝ E) ≤ volume (A ∩ ball x (r * ρ))) :
    c * ENNReal.ofReal ρ ^ (Module.finrank ℝ E) ≤ volume (blowupSet A x r ∩ ball (0 : E) ρ) := by
  rw [volume_blowupSet_inter_ball x hr, ← ofReal_inv_pow_mul_aux hr hρ]
  gcongr

theorem le_volume_ball_diff_blowupSet {A : Set E} {x : E} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ)
    {c : ℝ≥0}
    (h : c * ENNReal.ofReal (r * ρ) ^ (Module.finrank ℝ E) ≤ volume (ball x (r * ρ) \ A)) :
    c * ENNReal.ofReal ρ ^ (Module.finrank ℝ E) ≤ volume (ball (0 : E) ρ \ blowupSet A x r) := by
  rw [volume_ball_diff_blowupSet x hr, ← ofReal_inv_pow_mul_aux hr hρ]
  gcongr

end Generic

variable {A : Set E} {x : E}

/-- The pairing identities along a subsequence converging in `L¹_loc`. -/
theorem blowup_pairing_limit (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) [Nontrivial E]
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (hs0 : Tendsto s atTop (𝓝 0)) {F : Set E}
    (hF : MeasurableSet F)
    (hconv : ∀ R : ℝ, Tendsto (fun k ↦ ∫⁻ y in ball (0 : E) R,
      ‖(blowupSet A x (s k)).indicator (fun _ ↦ (1 : ℝ)) y - F.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ)
      atTop (𝓝 0))
    (ψ : 𝓓((⊤ : Opens E), ℝ)) (v : E) :
    Tendsto (fun k ↦ reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x v *
        blowupPairing Ω (A.indicator fun _ ↦ (1 : ℝ)) x ψ (s k)) atTop
      (𝓝 (-∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y v)) := by
  obtain ⟨R, hR⟩ : ∃ R, tsupport (ψ : E → ℝ) ⊆ ball 0 R :=
    ψ.hasCompactSupport.isCompact.isBounded.subset_ball 0
  have hs' : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hs0, Eventually.of_forall hs⟩
  have h1 := (blowup_pairing_tendsto hA hf hx (ψ := ψ) (by exact ψ.contDiff) hR v).comp hs'
  have hfun : (fun y ↦ lineDeriv ℝ (ψ : E → ℝ) y v) = ⇑(∂_{v} ψ : 𝓓((⊤ : Opens E), ℝ)) := by
    funext y
    rw [TestFunction.lineDerivOp_apply']
    exact ((ψ.contDiff.differentiable (by simp)) y).lineDeriv_eq_fderiv.symm ▸ rfl
  have hg : Continuous fun y ↦ lineDeriv ℝ (ψ : E → ℝ) y v := by
    rw [hfun]; exact (∂_{v} ψ : 𝓓((⊤ : Opens E), ℝ)).continuous
  have hgs : HasCompactSupport fun y ↦ lineDeriv ℝ (ψ : E → ℝ) y v := by
    rw [hfun]; exact (∂_{v} ψ : 𝓓((⊤ : Opens E), ℝ)).hasCompactSupport
  have h2 := tendsto_integral_indicator_mul (S := fun k ↦ blowupSet A x (s k)) (F := F)
    (fun k ↦ measurableSet_blowupSet hA _ _) hF _ hg hgs hconv
  have h3 := h1.sub h2
  simp only [Function.comp_apply] at h3
  convert h3 using 2 <;> simp

/-- Subsequential limits are the half-space. -/
theorem blowup_subseq_halfSpace {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    (s : ℕ → ℝ) (hs : ∀ k, 0 < s k) (hs0 : Tendsto s atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R : ℝ, Tendsto (fun k ↦ volume (symmDiff
        (blowupSet A x (s (φ k)))
        {y | 0 < reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x y} ∩ ball 0 R)) atTop (𝓝 0) := by
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨φ, hφ, F, hF, hconv⟩ := exists_blowup_subseq hA hf hx s hs hs0
  refine ⟨φ, hφ, ?_⟩
  set ν := reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x with hν
  have hn1 : ‖ν‖ = 1 := norm_reducedNormal hx
  obtain ⟨e, he⟩ := exists_apply_eq_one_of_ne_zero ν (by
    intro h; rw [h, norm_zero] at hn1; exact zero_ne_one hn1)
  have hs₁ : ∀ k, 0 < s (φ k) := fun k ↦ hs _
  have hs₂ : Tendsto (fun k ↦ s (φ k)) atTop (𝓝 0) := hs0.comp hφ.tendsto_atTop
  have key : ∀ (ψ : 𝓓((⊤ : Opens E), ℝ)) (v : E), Tendsto (fun k ↦ ν v *
      blowupPairing Ω (A.indicator fun _ ↦ (1 : ℝ)) x ψ (s (φ k))) atTop
      (𝓝 (-∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y v)) :=
    fun ψ v ↦ blowup_pairing_limit hA hf hx hs₁ hs₂ hF hconv ψ v
  -- classification of `F`
  have h0 : ∀ (ψ : 𝓓((⊤ : Opens E), ℝ)) (w : E), ν w = 0 →
      ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y w = 0 := by
    intro ψ w hw
    have := key ψ w
    simp only [hw, zero_mul] at this
    exact neg_eq_zero.1 (tendsto_nhds_unique this tendsto_const_nhds)
  have h1 : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), (∀ y, 0 ≤ ψ y) →
      ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y e ≤ 0 := by
    intro ψ hψ
    have := key ψ e
    simp only [he, one_mul] at this
    have hnn : 0 ≤ -∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y e :=
      ge_of_tendsto' this fun k ↦ blowupPairing_nonneg x hψ (hs _)
    linarith
  have hcls := ae_eq_halfSpace_of_distribution hF ν e he h0 h1
  -- density lower bounds for `A` and its complement
  obtain ⟨c, hc, r₀, hr₀, hvol⟩ := reducedBoundary_volume_lower hA hf hx hp
  obtain ⟨c', hc', hlow⟩ := blowupPairing_lower hA hf hx hp
  -- the limit is a half-space through the origin
  have hsd : ∀ ρ : ℝ, Tendsto (fun k ↦ volume (symmDiff (blowupSet A x (s (φ k))) F ∩
      ball (0 : E) ρ)) atTop (𝓝 0) := fun ρ ↦
    (hconv ρ).congr fun k ↦ lintegral_enorm_indicator_sub (measurableSet_blowupSet hA _ _) hF ρ
  have hn : 0 < Module.finrank ℝ E := by exact_mod_cast hp.pos
  -- `F` is not null
  have hFlow : ∀ ρ : ℝ, 0 < ρ → (c : ℝ≥0∞) * ENNReal.ofReal ρ ^ (Module.finrank ℝ E) ≤
      volume (F ∩ ball (0 : E) ρ) := by
    intro ρ hρ
    refine volume_le_of_forall_subset_union (P := fun k ↦ blowupSet A x (s (φ k)) ∩ ball (0 : E) ρ)
      (D := fun k ↦ symmDiff (blowupSet A x (s (φ k))) F ∩ ball (0 : E) ρ) (fun k y hy ↦ ?_)
      (hsd ρ) ?_
    · by_cases hyF : y ∈ F
      · exact Or.inl ⟨hyF, hy.2⟩
      · exact Or.inr ⟨Or.inl ⟨hy.1, hyF⟩, hy.2⟩
    · have : ∀ᶠ k in atTop, s (φ k) * ρ < r₀ := by
        have := (hs₂.mul_const ρ).eventually (gt_mem_nhds (show 0 * ρ < r₀ by simpa using hr₀))
        simpa using this
      filter_upwards [this] with k hk
      exact le_volume_blowupSet_inter_ball (hs₁ k) hρ.le (hvol _ (mul_pos (hs₁ k) hρ) hk).1
  have hFclow : ∀ ρ : ℝ, 0 < ρ → (c : ℝ≥0∞) * ENNReal.ofReal ρ ^ (Module.finrank ℝ E) ≤
      volume (ball (0 : E) ρ \ F) := by
    intro ρ hρ
    refine volume_le_of_forall_subset_union (P := fun k ↦ ball (0 : E) ρ \ blowupSet A x (s (φ k)))
      (D := fun k ↦ symmDiff (blowupSet A x (s (φ k))) F ∩ ball (0 : E) ρ) (fun k y hy ↦ ?_)
      (hsd ρ) ?_
    · by_cases hyF : y ∈ F
      · exact Or.inr ⟨Or.inr ⟨hyF, hy.2⟩, hy.1⟩
      · exact Or.inl ⟨hy.1, hyF⟩
    · have : ∀ᶠ k in atTop, s (φ k) * ρ < r₀ := by
        have := (hs₂.mul_const ρ).eventually (gt_mem_nhds (show 0 * ρ < r₀ by simpa using hr₀))
        simpa using this
      filter_upwards [this] with k hk
      exact le_volume_ball_diff_blowupSet (hs₁ k) hρ.le (hvol _ (mul_pos (hs₁ k) hρ) hk).2
  have hpos : ∀ ρ : ℝ, 0 < ρ → (c : ℝ≥0∞) * ENNReal.ofReal ρ ^ (Module.finrank ℝ E) ≠ 0 := by
    intro ρ hρ
    refine mul_ne_zero (by exact_mod_cast hc.ne') (pow_ne_zero _ ?_)
    simpa using hρ
  -- `F` is not a.e. empty nor a.e. everything: the pairing with a bump is bounded below
  obtain ⟨ψ₀, hψ₀, hψ₀1⟩ := exists_testFunction_one_on_ball (E := E)
  have hlow' :
      ∀ᶠ k in atTop, c' ≤ blowupPairing Ω (A.indicator fun _ ↦ (1 : ℝ)) x ψ₀ (s (φ k)) := by
    have := hlow 1 one_pos ψ₀ hψ₀ (fun y hy ↦ (hψ₀1 y hy).ge)
      ψ₀.continuous ψ₀.hasCompactSupport
    have := (tendsto_nhdsWithin_iff.2 ⟨hs₂, Eventually.of_forall hs₁⟩).eventually this
    filter_upwards [this] with k hk
    simpa using hk
  have hIneg : c' ≤ -∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ₀ y e := by
    have hk := key ψ₀ e
    simp only [he, one_mul] at hk
    exact ge_of_tendsto hk hlow'
  have hH : F =ᵐ[volume] {y | 0 < ν y} := by
    rcases hcls with h | h | ⟨a, h⟩
    · exfalso
      have : ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ₀ y e = 0 := by
        rw [← integral_zero (μ := (volume : Measure E)) (G := ℝ)]
        refine integral_congr_ae ?_
        filter_upwards [indicator_ae_eq_of_ae_eq_set (f := fun _ ↦ (1 : ℝ)) h] with y hy
        simp [hy]
      linarith
    · exfalso
      have : ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ₀ y e = 0 := by
        rw [← integral_lineDeriv_testFunction ψ₀ e]
        refine integral_congr_ae ?_
        filter_upwards [indicator_ae_eq_of_ae_eq_set (f := fun _ ↦ (1 : ℝ)) h] with y hy
        simp [hy]
      linarith
    · have ha : a = 0 := by
        rcases lt_trichotomy a 0 with ha | ha | ha
        · exfalso
          have hρ : 0 < -a / 2 := by linarith
          have h1 := hFclow _ hρ
          have h2 : volume (ball (0 : E) (-a / 2) \ F) = 0 := by
            rw [measure_congr (ae_eq_set_sdiff .rfl h)]
            refine measure_mono_null (fun y hy ↦ ?_) measure_empty
            refine absurd hy.2 (not_not.2 ?_)
            have h3 : |ν y| ≤ ‖y‖ := by
              calc |ν y| = ‖ν y‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖ν‖ * ‖y‖ := ν.le_opNorm y
                _ = ‖y‖ := by rw [hn1, one_mul]
            have h4 : ‖y‖ < -a / 2 := by simpa using hy.1
            have := (abs_le.1 h3).1
            change a < ν y
            linarith
          rw [h2] at h1
          exact hpos _ hρ (le_antisymm h1 bot_le)
        · exact ha
        · exfalso
          have hρ : 0 < a / 2 := by linarith
          have h1 := hFlow _ hρ
          have h2 : volume (F ∩ ball (0 : E) (a / 2)) = 0 := by
            rw [measure_congr (ae_eq_set_inter h .rfl)]
            refine measure_mono_null (fun y hy ↦ ?_) measure_empty
            have h3 : |ν y| ≤ ‖y‖ := by
              calc |ν y| = ‖ν y‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖ν‖ * ‖y‖ := ν.le_opNorm y
                _ = ‖y‖ := by rw [hn1, one_mul]
            have h4 : ‖y‖ < a / 2 := by simpa using hy.2
            have h5 : a < ν y := hy.1
            have := (abs_le.1 h3).2
            linarith
          rw [h2] at h1
          exact hpos _ hρ (le_antisymm h1 bot_le)
      subst ha
      exact h
  have hTend : ∀ R : ℝ, Tendsto (fun k ↦ ∫⁻ y in ball (0 : E) R,
      ‖(blowupSet A x (s (φ k))).indicator (fun _ ↦ (1 : ℝ)) y -
        ({y | 0 < ν y} : Set E).indicator (fun _ ↦ (1 : ℝ)) y‖ₑ) atTop (𝓝 0) := by
    intro R
    refine (hconv R).congr' (Eventually.of_forall fun k ↦ ?_)
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [indicator_ae_eq_of_ae_eq_set (f := fun _ ↦ (1 : ℝ)) hH] with y hy
    rw [hy]
  intro R
  refine (hTend R).congr fun k ↦ ?_
  exact lintegral_enorm_indicator_sub (measurableSet_blowupSet hA _ _)
    (isOpen_lt continuous_const ν.continuous).measurableSet R

theorem blowup_tendsto_halfSpace {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) (R : ℝ) :
    Tendsto (fun r : ℝ ↦ volume (symmDiff (blowupSet A x r)
        {y | 0 < reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x y} ∩ ball 0 R))
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hs' := tendsto_nhdsWithin_iff.1 hns
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs'.2
  obtain ⟨φ, -, hφ⟩ := blowup_subseq_halfSpace hA hf hx hp (fun k ↦ ns (k + N))
    (fun k ↦ hN _ (by omega)) (hs'.1.comp (tendsto_add_atTop_nat N))
  exact ⟨fun k ↦ φ k + N, hφ R⟩

end BV
