/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.NullSets

/-!
# The chord estimate

For `u ∈ BD(B)`, `B` a ball of radius `t`, the longitudinal differences of `u` satisfy
`∬_{B × B} |(u(x) - u(y))·(x - y)| dx dy ≤ C t² |B| |Eu|(B)`. For smooth `u` this follows from the
fundamental theorem of calculus on segments, since `⟨Dv h, h⟩ = ⟨Ev h, h⟩`. In general `u` is
mollified; pointwise a.e. convergence and Fatou's lemma suffice.

## Main declarations

* `chord u x y = (u(x) - u(y))·(x - y)`.
* `lintegral_chord_le_of_contDiff`: the estimate for `C¹` fields.
* `enorm_symGrad_mollify_le`: `|E(ρ ⋆ u)| ≤ ρ ⋆ |Eu|`.
* `IsStrain.lintegral_chord_le`: the estimate for `BD` fields.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal ContDiff RealInnerProductSpace Convolution

noncomputable section

namespace BD

variable {n : ℕ} {u v : E n → E n}

/-- The longitudinal difference `(u(x) - u(y))·(x - y)`. -/
def chord (u : E n → E n) (x y : E n) : ℝ := ⟪u x - u y, x - y⟫

theorem chord_comm (u : E n → E n) (x y : E n) : chord u x y = chord u y x := by
  rw [chord, chord, ← neg_sub (u y), ← neg_sub y, inner_neg_neg]

/-- `⟨Dv ξ, ξ⟩ = ⟨Ev ξ, ξ⟩`. -/
theorem inner_fderiv_eq_quad (hv : ContDiff ℝ 1 v) (x ξ : E n) :
    ⟪fderiv ℝ v x ξ, ξ⟫ = quad (symGrad v x) ξ := by
  have h1 : ∀ i, fderiv ℝ v x ξ i = ∑ j, ξ j * pderiv j (fun y ↦ v y i) x := fun i ↦ by
    rw [← fderiv_apply_eq_sum]
    have h : HasFDerivAt (fun y ↦ v y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).comp (fderiv ℝ v x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp x
        (hv.differentiable one_ne_zero x).hasFDerivAt
    rw [h.fderiv]; rfl
  set D : Fin n → Fin n → ℝ := fun i j ↦ pderiv j (fun y ↦ v y i) x with hD
  have a : ⟪fderiv ℝ v x ξ, ξ⟫ = ∑ i, ∑ j, ξ i * ξ j * D i j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h1]
    simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [hD]; ring
  have b : ∑ i, ∑ j, ξ i * ξ j * D i j = ∑ i, ∑ j, ξ i * ξ j * D j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have c : quad (symGrad v x) ξ =
      (∑ i, ∑ j, ξ i * ξ j * D i j + ∑ i, ∑ j, ξ i * ξ j * D j i) / 2 := by
    rw [quad, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [symGrad, hD]; ring
  rw [a, c, ← b]; ring

/-- The fundamental theorem of calculus on the segment from `y` to `x`. -/
theorem enorm_chord_le (hv : ContDiff ℝ 1 v) (x y : E n) :
    ‖chord v x y‖ₑ ≤ ENNReal.ofReal (‖x - y‖ ^ 2) *
      ∫⁻ τ in Icc (0 : ℝ) 1, ‖symGrad v (y + τ • (x - y))‖ₑ := by
  set h := x - y with hh
  set γ : ℝ → E n := fun τ ↦ y + τ • h with hγ
  have hγc : Continuous γ := by fun_prop
  have hd : ∀ τ, HasDerivAt (fun τ ↦ ⟪v (γ τ), h⟫) (quad (symGrad v (γ τ)) h) τ := fun τ ↦ by
    have h1 : HasDerivAt γ h τ := by
      have := ((hasDerivAt_id τ).smul_const h).const_add y
      rwa [one_smul] at this
    have h2 : HasDerivAt (fun τ ↦ v (γ τ)) (fderiv ℝ v (γ τ) h) τ :=
      (hv.differentiable one_ne_zero (γ τ)).hasFDerivAt.comp_hasDerivAt τ h1
    have h3 := h2.inner ℝ (hasDerivAt_const τ h)
    simpa [inner_fderiv_eq_quad hv] using h3
  have hqc : Continuous fun τ ↦ quad (symGrad v (γ τ)) h := by
    have := (continuous_symGrad hv).comp hγc
    unfold quad
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n × Fin n)
      (i, j)).continuous.comp this)
  have ftc : ∫ τ in (0 : ℝ)..1, quad (symGrad v (γ τ)) h = chord v x y := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      (hqc.intervalIntegrable _ _)]
    simp [hγ, hh, chord, inner_sub_left]
  rw [← ftc, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun τ ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  exact ENNReal.ofReal_le_ofReal (abs_quad_le _ _)

/-- Change of variables `x ↦ a + τ x`. -/
theorem lintegral_comp_add_smul {g : E n → ℝ≥0∞} (hg : Measurable g) (a : E n) {τ : ℝ}
    (hτ : 0 < τ) : ∫⁻ x, g (a + τ • x) = ENNReal.ofReal ((τ ^ n)⁻¹) * ∫⁻ x, g x := by
  have h1 := Measure.map_addHaar_smul (volume : Measure (E n)) hτ.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h1
  calc ∫⁻ x, g (a + τ • x) = ∫⁻ y, g (a + y) ∂(Measure.map (τ • ·) (volume : Measure (E n))) :=
        (lintegral_map (hg.comp (measurable_const_add a)) (measurable_const_smul τ)).symm
    _ = _ := by rw [h1, lintegral_smul_measure, smul_eq_mul, lintegral_add_left_eq_self g a]

theorem ofReal_inv_pow_le {τ : ℝ} (hτ : 1 / 2 ≤ τ) : ENNReal.ofReal ((τ ^ n)⁻¹) ≤ 2 ^ n := by
  have h0 : 0 < τ := by linarith
  have : (τ ^ n)⁻¹ ≤ 2 ^ n := by
    rw [← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [inv_le_comm₀ h0 two_pos]; linarith
  refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]

/-- **The chord estimate for `C¹` fields.** -/
theorem lintegral_chord_le_of_contDiff (hv : ContDiff ℝ 1 v) (z : E n) {t : ℝ} :
    ∫⁻ x in ball z t, ∫⁻ y in ball z t, ‖chord v x y‖ₑ ≤
      ENNReal.ofReal ((2 * t) ^ 2) * (2 ^ n * volume (ball z t) *
        ∫⁻ x in ball z t, ‖symGrad v x‖ₑ) := by
  set B := ball z t with hB
  set g : E n → ℝ≥0∞ := B.indicator fun x ↦ ‖symGrad v x‖ₑ with hg
  have hgm : Measurable g :=
    (continuous_symGrad hv).measurable.eNorm.indicator measurableSet_ball
  set G := ∫⁻ x, g x with hG
  have hGB : ∫⁻ x in B, ‖symGrad v x‖ₑ = G := (lintegral_indicator measurableSet_ball _).symm
  -- pointwise
  have h1 : ∀ x ∈ B, ∀ y ∈ B, ‖chord v x y‖ₑ ≤ ENNReal.ofReal ((2 * t) ^ 2) *
      ∫⁻ τ in Icc (0 : ℝ) 1, g (y + τ • (x - y)) := fun x hx y hy ↦ by
    refine (enorm_chord_le hv x y).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (le_of_eq ?_))
    · gcongr
      rw [← dist_eq_norm]
      have a := dist_triangle_right x y z
      have b := mem_ball.1 hx
      have c := mem_ball.1 hy
      linarith
    · refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
      have : y + τ • (x - y) ∈ B := (convex_ball z t).add_smul_sub_mem hy hx hτ
      simp [hg, this]
  have hm3 : Measurable fun p : (E n × E n) × ℝ ↦ g (p.1.2 + p.2 • (p.1.1 - p.1.2)) :=
    hgm.comp (by fun_prop)
  calc ∫⁻ x in B, ∫⁻ y in B, ‖chord v x y‖ₑ
      ≤ ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal ((2 * t) ^ 2) *
          ∫⁻ τ in Icc (0 : ℝ) 1, g (y + τ • (x - y)) := by
        refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
        exact setLIntegral_mono' measurableSet_ball fun y hy ↦ h1 x hx y hy
    _ = ENNReal.ofReal ((2 * t) ^ 2) * ∫⁻ τ in Icc (0 : ℝ) 1, ∫⁻ x in B, ∫⁻ y in B,
          g (y + τ • (x - y)) := by
        simp only [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top (r := (2 * t) ^ 2))]
        congr 1
        refine (lintegral_congr fun x ↦ lintegral_lintegral_swap
          (f := fun y τ ↦ g (y + τ • (x - y))) ?_).trans (lintegral_lintegral_swap
            (f := fun x τ ↦ ∫⁻ y in B, g (y + τ • (x - y))) ?_)
        · exact (hm3.comp (by fun_prop : Measurable fun q : E n × ℝ ↦ ((x, q.1), q.2))).aemeasurable
        · refine Measurable.aemeasurable ?_
          have : Measurable fun q : (E n × ℝ) × E n ↦ g (q.2 + q.1.2 • (q.1.1 - q.2)) :=
            hgm.comp (by fun_prop)
          exact this.lintegral_prod_right'
    _ ≤ ENNReal.ofReal ((2 * t) ^ 2) * ∫⁻ _ in Icc (0 : ℝ) 1, 2 ^ n * volume B * G := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun τ hτ ↦ ?_) _
        rcases le_total (1 / 2) τ with h | h
        · -- integrate first in `x`
          have hsw : AEMeasurable (Function.uncurry fun x y : E n ↦ g (y + τ • (x - y)))
              ((volume.restrict B).prod (volume.restrict B)) :=
            (hgm.comp (by fun_prop :
              Measurable fun q : E n × E n ↦ q.2 + τ • (q.1 - q.2))).aemeasurable
          rw [lintegral_lintegral_swap hsw]
          have : ∀ y, ∫⁻ x in B, g (y + τ • (x - y)) ≤ 2 ^ n * G := fun y ↦ by
            refine (setLIntegral_le_lintegral _ _).trans ?_
            have e : ∀ x : E n, y + τ • (x - y) = (y - τ • y) + τ • x := fun x ↦ by
              rw [smul_sub]; abel
            simp only [e]
            rw [lintegral_comp_add_smul hgm _ (by linarith)]
            gcongr
            exact ofReal_inv_pow_le h
          refine (lintegral_mono this).trans (le_of_eq ?_)
          rw [setLIntegral_const]; ring
        · have : ∀ x, ∫⁻ y in B, g (y + τ • (x - y)) ≤ 2 ^ n * G := fun x ↦ by
            refine (setLIntegral_le_lintegral _ _).trans ?_
            have e : ∀ y : E n, y + τ • (x - y) = τ • x + (1 - τ) • y := fun y ↦ by
              rw [smul_sub, sub_smul, one_smul]; abel
            simp only [e]
            rw [lintegral_comp_add_smul hgm _ (by linarith)]
            gcongr
            exact ofReal_inv_pow_le (by linarith)
          refine (lintegral_mono this).trans (le_of_eq ?_)
          rw [setLIntegral_const]; ring
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, hGB]; simp

/-! ## Mollification -/

/-- The mollified field `ρ ⋆ w`. -/
def mollify (ρ : ContDiffBump (0 : E n)) (w : E n → E n) : E n → E n :=
  ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w

theorem contDiff_mollify (ρ : ContDiffBump (0 : E n)) {w : E n → E n} (hw : LocallyIntegrable w) :
    ContDiff ℝ 1 (mollify ρ w) :=
  (ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _ ρ.contDiff_normed hw

theorem contDiff_normed_comp (ρ : ContDiffBump (0 : E n)) (x : E n) :
    ContDiff ℝ ∞ fun y ↦ ρ.normed volume (x - y) :=
  ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id)

theorem tsupport_normed_comp_subset (ρ : ContDiffBump (0 : E n)) (x : E n) :
    tsupport (fun y ↦ ρ.normed volume (x - y)) ⊆ closedBall x ρ.rOut := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  have : x - y ∈ Function.support (ρ.normed (volume : Measure (E n))) := hy
  rw [ρ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at this
  exact mem_closedBall.2 this.le

theorem hasCompactSupport_normed_comp (ρ : ContDiffBump (0 : E n)) (x : E n) :
    HasCompactSupport fun y ↦ ρ.normed (volume : Measure (E n)) (x - y) :=
  (isCompact_closedBall x ρ.rOut).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_normed_comp_subset ρ x)

/-- The derivatives of `ρ ⋆ w` in terms of the test function `ρ(x - ·)`. -/
theorem pderiv_mollify (ρ : ContDiffBump (0 : E n)) {w : E n → E n} (hw : LocallyIntegrable w)
    (x : E n) (i j : Fin n) : pderiv j (fun y ↦ mollify ρ w y i) x =
      - ∫ y, w y i * pderiv j (fun y ↦ ρ.normed volume (x - y)) y := by
  have hρ1 : ContDiff ℝ 1 (ρ.normed (volume : Measure (E n))) := ρ.contDiff_normed
  have h1 := (ρ.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hρ1 hw x
  have h2 : HasFDerivAt (fun y ↦ mollify ρ w y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((fderiv ℝ (ρ.normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n), volume] w) x))
      x := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp x h1
  have hcont : Continuous (fderiv ℝ (ρ.normed (volume : Measure (E n)))) :=
    hρ1.continuous_fderiv one_ne_zero
  have hce : ConvolutionExistsAt (fderiv ℝ (ρ.normed volume)) w x
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (E n)) volume :=
    (ρ.hasCompactSupport_normed.fderiv (𝕜 := ℝ)).convolutionExists_left _ hcont hw x
  rw [pderiv, h2.fderiv, ContinuousLinearMap.comp_apply, convolution_eq_swap]
  have hce' := hce.integrable_swap
  rw [ContinuousLinearMap.integral_apply hce']
  have hce2 := hce'.apply_continuousLinearMap (EuclideanSpace.single j 1)
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm hce2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have h3 : HasFDerivAt (fun y ↦ ρ.normed volume (x - y))
      ((fderiv ℝ (ρ.normed volume) (x - y)).comp (-ContinuousLinearMap.id ℝ (E n))) y :=
    (hρ1.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  simp only [pderiv, h3.fderiv]
  simp [ContinuousLinearMap.precompL_apply, mul_comm]

/-- **`|E(ρ ⋆ u)| ≤ ρ ⋆ |Eu|`** at points with distance larger than the mollification radius from
the complement of `Ω`. -/
theorem enorm_symGrad_mollify_le {Ω : Set (E n)} {m : Measure (E n)} {σ : E n → Mat n}
    (h : IsStrain Ω u m σ) (hu : IntegrableOn u Ω) (hΩ : MeasurableSet Ω)
    (ρ : ContDiffBump (0 : E n)) {x : E n} (hx : closedBall x ρ.rOut ⊆ Ω) :
    ‖symGrad (mollify ρ (Ω.indicator u)) x‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (ρ.normed volume (x - y)) ∂m := by
  set φ : E n → ℝ := fun y ↦ ρ.normed volume (x - y) with hφ
  have hφc : ContDiff ℝ ∞ φ := contDiff_normed_comp ρ x
  have hφs : HasCompactSupport φ := hasCompactSupport_normed_comp ρ x
  have hφt : tsupport φ ⊆ Ω := (tsupport_normed_comp_subset ρ x).trans hx
  have hw : LocallyIntegrable (Ω.indicator u) :=
    ((integrable_indicator_iff hΩ).2 hu).locallyIntegrable
  have hind : ∀ i j, ∫ y, Ω.indicator u y i * pderiv j φ y = ∫ y, u y i * pderiv j φ y := by
    intro i j
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ω
    · simp [hy]
    · have : pderiv j φ y = 0 := image_eq_zero_of_notMem_tsupport
        fun hy' ↦ hy (hφt (tsupport_pderiv_subset φ j hy'))
      simp [this]
  have hσi : Integrable (fun y ↦ φ y • σ y) m :=
    integrable_test_smul h.integrableOn hφc.continuous hφs hφt
  have key : symGrad (mollify ρ (Ω.indicator u)) x = ∫ y, φ y • σ y ∂m := by
    ext ⟨i, j⟩
    have e1 : (∫ y, φ y • σ y ∂m) (i, j) = ∫ y, φ y * σ y (i, j) ∂m := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n × Fin n) (i, j)).integral_comp_comm hσi
      simpa using this.symm
    have e2 := h.integral_eq φ hφc hφs hφt i j
    have hul := hu.locallyIntegrableOn
    rw [integral_div, integral_add (integrable_coord_mul_pderiv hul hφc hφs hφt i j)
      (integrable_coord_mul_pderiv hul hφc hφs hφt j i)] at e2
    rw [e1]
    simp only [symGrad]
    rw [pderiv_mollify ρ hw, pderiv_mollify ρ hw, hind, hind]
    linarith
  rw [key]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [h.norm_eq_one] with y hy
  rw [← ofReal_norm, norm_smul, hy, mul_one, Real.norm_of_nonneg (ρ.nonneg_normed _)]

/-- `∫_{B'} |E(ρ ⋆ u)| ≤ |Eu|(Ω)`. -/
theorem lintegral_symGrad_mollify_le {Ω : Set (E n)} {m : Measure (E n)} [SFinite m]
    {σ : E n → Mat n} (h : IsStrain Ω u m σ) (hu : IntegrableOn u Ω) (hΩ : MeasurableSet Ω)
    (ρ : ContDiffBump (0 : E n)) {B : Set (E n)} (hB : MeasurableSet B)
    (hBΩ : ∀ x ∈ B, closedBall x ρ.rOut ⊆ Ω) :
    ∫⁻ x in B, ‖symGrad (mollify ρ (Ω.indicator u)) x‖ₑ ≤ m univ := by
  have hρc : Continuous (ρ.normed (volume : Measure (E n))) := ρ.continuous_normed
  calc ∫⁻ x in B, ‖symGrad (mollify ρ (Ω.indicator u)) x‖ₑ
      ≤ ∫⁻ x, (∫⁻ y, ENNReal.ofReal (ρ.normed volume (x - y)) ∂m) :=
        (setLIntegral_mono' hB fun x hx ↦ enorm_symGrad_mollify_le h hu hΩ ρ (hBΩ x hx)).trans
          (setLIntegral_le_lintegral _ _)
    _ = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (ρ.normed volume (x - y))) ∂m := by
        refine lintegral_lintegral_swap (f := fun x y ↦ ENNReal.ofReal (ρ.normed volume (x - y)))
          (Measurable.aemeasurable ?_)
        exact (hρc.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
    _ = ∫⁻ _, 1 ∂m := by
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (ρ.normed volume x)) y,
          ← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
            (Eventually.of_forall fun x ↦ ρ.nonneg_normed x), ρ.integral_normed, ENNReal.ofReal_one]
    _ = m univ := by rw [lintegral_one]

/-- Fatou's lemma for the double integrals in the chord estimate. -/
theorem lintegral_chord_le_of_tendsto {B : Set (E n)} (hB : MeasurableSet B) {w : E n → E n}
    {v : ℕ → E n → E n} (hvc : ∀ k, Continuous (v k)) (hwu : ∀ x ∈ B, w x = u x)
    (hvlim : ∀ᵐ x, Tendsto (fun k ↦ v k x) atTop (𝓝 (w x))) {b : ℕ → Set (E n)}
    (hbm : ∀ k, MeasurableSet (b k)) (hbev : ∀ x ∈ B, ∀ᶠ k in atTop, x ∈ b k) {C : ℝ≥0∞}
    (hC : ∀ k, ∫⁻ x in b k, ∫⁻ y in b k, ‖chord (v k) x y‖ₑ ≤ C) :
    ∫⁻ x in B, ∫⁻ y in B, ‖chord u x y‖ₑ ≤ C := by
  set g : ℕ → E n → E n → ℝ≥0∞ := fun k x y ↦
    (b k).indicator 1 x * ((b k).indicator 1 y * ‖chord (v k) x y‖ₑ) with hg
  have hch : ∀ k, Measurable fun p : E n × E n ↦ ‖chord (v k) p.1 p.2‖ₑ := fun k ↦ by
    have hc := hvc k
    have : Continuous fun p : E n × E n ↦ chord (v k) p.1 p.2 := by unfold chord; fun_prop
    exact this.measurable.eNorm
  have hgm : ∀ k, Measurable fun p : E n × E n ↦ g k p.1 p.2 := fun k ↦
    ((measurable_one.indicator (hbm k)).comp measurable_fst).mul
      (((measurable_one.indicator (hbm k)).comp measurable_snd).mul (hch k))
  have hgle : ∀ k, ∫⁻ x in B, ∫⁻ y in B, g k x y ≤ C := fun k ↦ by
    refine le_trans ?_ (hC k)
    rw [← lintegral_indicator (hbm k)]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x ↦ ?_)
    by_cases hx : x ∈ b k
    · simp only [hg, hx, indicator_of_mem, Pi.one_apply, one_mul]
      rw [← lintegral_indicator (hbm k)]
      refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y ↦ ?_)
      by_cases hy : y ∈ b k <;> simp [hy]
    · simp [hg, hx]
  have hlim : ∀ᵐ x ∂(volume.restrict B), ∀ᵐ y ∂(volume.restrict B),
      ‖chord u x y‖ₑ ≤ liminf (fun k ↦ g k x y) atTop := by
    filter_upwards [ae_restrict_of_ae hvlim, ae_restrict_mem hB] with x hx hxB
    filter_upwards [ae_restrict_of_ae hvlim, ae_restrict_mem hB] with y hy hyB
    rw [hwu x hxB] at hx
    rw [hwu y hyB] at hy
    have l : Tendsto (fun k ↦ ‖chord (v k) x y‖ₑ) atTop (𝓝 ‖chord u x y‖ₑ) :=
      ((hx.sub hy).inner tendsto_const_nhds).eNorm
    have l' : Tendsto (fun k ↦ g k x y) atTop (𝓝 ‖chord u x y‖ₑ) := by
      refine l.congr' ?_
      filter_upwards [hbev x hxB, hbev y hyB] with k h1 h2
      simp [hg, h1, h2]
    exact l'.liminf_eq.ge
  calc ∫⁻ x in B, ∫⁻ y in B, ‖chord u x y‖ₑ
      ≤ ∫⁻ x in B, ∫⁻ y in B, liminf (fun k ↦ g k x y) atTop :=
        lintegral_mono_ae (hlim.mono fun x hx ↦ lintegral_mono_ae hx)
    _ ≤ ∫⁻ x in B, liminf (fun k ↦ ∫⁻ y in B, g k x y) atTop :=
        lintegral_mono fun x ↦ lintegral_liminf_le fun k ↦
          (hgm k).comp (measurable_const.prodMk measurable_id)
    _ ≤ liminf (fun k ↦ ∫⁻ x in B, ∫⁻ y in B, g k x y) atTop :=
        lintegral_liminf_le fun k ↦ (hgm k).lintegral_prod_right'
    _ ≤ C := liminf_le_of_le (by isBoundedDefault) fun c hc ↦
        let ⟨k, hk⟩ := hc.exists; hk.trans (hgle k)

/-- **The chord estimate for `BD` fields.** -/
theorem IsStrain.lintegral_chord_le {z : E n} {t : ℝ} (ht : 0 < t) {m : Measure (E n)}
    {σ : E n → Mat n} (h : IsStrain (ball z t) u m σ) (hu : IntegrableOn u (ball z t)) :
    ∫⁻ x in ball z t, ∫⁻ y in ball z t, ‖chord u x y‖ₑ ≤
      ENNReal.ofReal ((2 * t) ^ 2) * (2 ^ n * volume (ball z t) * m univ) := by
  have := h.sigmaFinite isOpen_ball
  have hwi : Integrable ((ball z t).indicator u) :=
    (integrable_indicator_iff measurableSet_ball).2 hu
  -- radii
  set r : ℕ → ℝ := fun k ↦ t / (k + 2) with hr
  have hr0 : ∀ k, 0 < r k := fun k ↦ by positivity
  have hrt : ∀ k, r k ≤ t := fun k ↦ div_le_self ht.le (by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith)
  have hrlim : Tendsto r atTop (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let ρ : ℕ → ContDiffBump (0 : E n) := fun k ↦
    ⟨r k / 4, r k / 2, by have := hr0 k; positivity, by have := hr0 k; linarith⟩
  have hρ : ∀ k, (ρ k).rOut = r k / 2 := fun k ↦ rfl
  have hρ' : ∀ k, (ρ k).rIn = r k / 4 := fun k ↦ rfl
  clear_value ρ
  have hvc : ∀ k, ContDiff ℝ 1 (mollify (ρ k) ((ball z t).indicator u)) := fun k ↦
    contDiff_mollify _ hwi.locallyIntegrable
  refine lintegral_chord_le_of_tendsto measurableSet_ball (fun k ↦ (hvc k).continuous)
    (fun x hx ↦ indicator_of_mem hx u) ?_ (b := fun k ↦ ball z (t - r k))
    (fun k ↦ measurableSet_ball) (fun x hx ↦ ?_) fun k ↦ ?_
  · refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_ ?_
      hwi.locallyIntegrable
    · simpa [hρ] using hrlim.div_const 2
    · exact Eventually.of_forall fun k ↦ by rw [hρ, hρ']; linarith
  · have : 0 < t - dist x z := sub_pos.2 (mem_ball.1 hx)
    filter_upwards [hrlim.eventually (gt_mem_nhds this)] with k hk
    exact mem_ball.2 (by linarith)
  · refine (lintegral_chord_le_of_contDiff (hvc k) z).trans ?_
    have h1 := hr0 k
    have h2 := hrt k
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul' (mul_le_mul_right
      (measure_mono (ball_subset_ball (by linarith))) _) (lintegral_symGrad_mollify_le h hu
        measurableSet_ball _ measurableSet_ball fun x hx ↦ ?_))
    · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · refine closedBall_subset_ball' ?_
      have := mem_ball.1 hx
      rw [hρ]
      linarith

end BD
