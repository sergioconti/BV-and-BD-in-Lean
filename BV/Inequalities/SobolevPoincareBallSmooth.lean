/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Inequalities.LipschitzBV
import BV.ForMathlib.LipschitzChangeVar
import BV.ForMathlib.BallGeometry
import BV.Inequalities.SobolevPoincare
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Sobolev–Poincaré inequality on a ball for smooth functions

Extending `u - u_B` by radial reflection across `∂B` and cutting off gives a compactly supported
Lipschitz function `G`; the Sobolev inequality for `G` gives `‖u - u_B‖_{L^p(B)} ≤ C ∫_B ‖∇u‖`.

## Main declarations

* `exists_eLpNorm_sub_setAverage_le_lintegral_fderiv`: the inequality above, with `C` depending
  only on `E`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

theorem lipschitzWith_mul_comp {χ v : E → ℝ} {R : E → E} {S : Set E} {a b c N : ℝ≥0}
    (hχ : LipschitzWith a χ) (hχ1 : ∀ y, |χ y| ≤ 1) (hv : LipschitzOnWith b v S)
    (hvN : ∀ z ∈ S, |v z| ≤ N) (hR : LipschitzWith c R) (hRS : ∀ y, R y ∈ S) :
    LipschitzWith (a * N + c * b) (fun y ↦ χ y * v (R y)) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  have h1 : |χ y - χ z| ≤ a * dist y z := by
    simpa [Real.dist_eq] using hχ.dist_le_mul y z
  have h2 : |v (R y) - v (R z)| ≤ b * dist (R y) (R z) := by
    simpa [Real.dist_eq] using hv.dist_le_mul _ (hRS y) _ (hRS z)
  have h3 : dist (R y) (R z) ≤ c * dist y z := hR.dist_le_mul y z
  have h4 : χ y * v (R y) - χ z * v (R z) =
      (χ y - χ z) * v (R y) + χ z * (v (R y) - v (R z)) := by ring
  rw [Real.dist_eq, h4]
  have hN : |v (R y)| ≤ N := hvN _ (hRS y)
  calc |(χ y - χ z) * v (R y) + χ z * (v (R y) - v (R z))|
      ≤ |χ y - χ z| * |v (R y)| + |χ z| * |v (R y) - v (R z)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ (a * dist y z) * N + 1 * (b * (c * dist y z)) := by
        exact add_le_add (mul_le_mul h1 hN (abs_nonneg _) (by positivity))
          (mul_le_mul (hχ1 z) (h2.trans (mul_le_mul_of_nonneg_left h3 b.2)) (abs_nonneg _)
            zero_le_one)
    _ = ((a * N + c * b : ℝ≥0) : ℝ) * dist y z := by push_cast; ring

theorem norm_fderiv_mul_comp_le {χ v : E → ℝ} {R : E → E} {y : E}
    (hχ : Differentiable ℝ χ) (hv : Differentiable ℝ v) (hRy : DifferentiableAt ℝ R y)
    (hR : LipschitzWith 3 R) (hχ1 : |χ y| ≤ 1) :
    ‖fderiv ℝ (fun z ↦ χ z * v (R z)) y‖ ≤
      ‖fderiv ℝ χ y‖ * |v (R y)| + 3 * ‖fderiv ℝ v (R y)‖ := by
  have hd := (hχ y).hasFDerivAt.mul ((hv (R y)).hasFDerivAt.comp y hRy.hasFDerivAt)
  rw [show (fun z ↦ χ z * v (R z)) = χ * v ∘ R from rfl, hd.fderiv]
  have hR' : ‖fderiv ℝ R y‖ ≤ 3 := by simpa using norm_fderiv_le_of_lipschitz ℝ hR (x₀ := y)
  calc _ ≤ ‖χ y • (fderiv ℝ v (R y)).comp (fderiv ℝ R y)‖ + ‖v (R y) • fderiv ℝ χ y‖ :=
        norm_add_le _ _
    _ ≤ 1 * (‖fderiv ℝ v (R y)‖ * 3) + |v (R y)| * ‖fderiv ℝ χ y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
    _ = _ := by ring

theorem mem_annulus_iff {x y : E} {r : ℝ} :
    y ∈ ball x (2 * r) \ closedBall x r ↔ r < ‖y - x‖ ∧ ‖y - x‖ < 2 * r := by
  simp [mem_ball, mem_closedBall, dist_eq_norm, and_comm]

theorem lintegral_annulus_comp_le {x : E} {r : ℝ} (hr : 0 < r) {h : E → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y in ball x (2 * r) \ closedBall x r, h (ballRetr x r y) ≤
      (12 : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ z in ball x r, h z := by
  have key (y : E) (hy : y ∈ ball x (2 * r) \ closedBall x r) :
      ballRetr x r y = ballInv x r y ∧ r / 2 ≤ ‖ballRetr x r y - x‖ ∧ ‖ballRetr x r y - x‖ < r := by
    obtain ⟨h1, h2⟩ := mem_annulus_iff.1 hy
    have hne : y ≠ x := by
      intro hyx; rw [hyx, sub_self, norm_zero] at h1; linarith
    have hpos : 0 < ‖y - x‖ := by linarith
    have e := ballRetr_of_lt h1
    refine ⟨e, ?_, ?_⟩
    · rw [e, norm_ballInv_sub hr hne, le_div_iff₀ hpos]; nlinarith
    · rw [e, norm_ballInv_sub hr hne, div_lt_iff₀ hpos]; nlinarith
  have := lintegral_comp_le_of_leftInverse (E := E) (A := ball x (2 * r) \ closedBall x r)
    (T := ball x r) (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)
    isOpen_ball.measurableSet (φ := ballRetr x r) (ψ := ballInv x r)
    (lipschitzWith_ballRetr hr).continuous.measurable (K := 12)
    ((lipschitzOnWith_ballInv hr).mono ?_) ?_ ?_ hh
  · simpa using this
  · rintro _ ⟨y, hy, rfl⟩
    exact (key y hy).2.1
  · intro y hy
    rw [(key y hy).1, ballInv_ballInv hr]
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball, dist_eq_norm]
    exact (key y hy).2.2

theorem lintegral_enorm_fderiv_ball_lt_top {u : E → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (x : E) (r : ℝ) :
    ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ < ∞ := by
  have hc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have : IntegrableOn (fderiv ℝ u) (ball x r) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  exact this.2

theorem lintegral_enorm_sub_average_le_smooth {u : E → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) {x : E} {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z‖ₑ ≤
      2 ^ (Module.finrank ℝ E + 1) * ENNReal.ofReal r * ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ := by
  set I := ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ with hI
  have hIfin : I < ∞ := lintegral_enorm_fderiv_ball_lt_top hu x r
  have hVle : variation (⟨ball x r, isOpen_ball⟩ : Opens E) u ≤ I :=
    variation_le_lintegral_enorm_fderiv_of_contDiffOn
      (Ω := (⟨ball x r, isOpen_ball⟩ : Opens E)) (hu.contDiffOn.of_le (by simp))
  have hVfin : variation (⟨ball x r, isOpen_ball⟩ : Opens E) u ≠ ∞ := (hVle.trans_lt hIfin).ne
  have hint : IntegrableOn u (ball x r) :=
    (hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  refine (lintegral_enorm_sub_setAverage_ball_le x hr hint hVfin).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul hr.le, ENNReal.ofReal_toReal hVfin]
  gcongr

/-- The integrand controlling the gradient of the reflected function on the exterior. -/
def reflIntegrand (K r c : ℝ) (u : E → ℝ) (z : E) : ℝ≥0∞ :=
  ENNReal.ofReal (K / r) * ‖u z - c‖ₑ + 3 * ‖fderiv ℝ u z‖ₑ

theorem measurable_reflIntegrand {u : E → ℝ} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (K r c : ℝ) : Measurable (reflIntegrand K r c u) := by
  have h1 : Continuous fun z ↦ ‖u z - c‖ₑ := (hu.continuous.sub continuous_const).eNorm
  have h2 : Continuous fun z ↦ ‖fderiv ℝ u z‖ₑ :=
    (hu.continuous_fderiv (by simp)).eNorm
  exact (h1.measurable.const_mul _).add (h2.measurable.const_mul _)

theorem enorm_fderiv_reflected_le {u χ : E → ℝ} {K c : ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχ0 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hχ1 : ∀ y ∈ closedBall x r, χ y = 1) (hts : tsupport χ ⊆ ball x (2 * r))
    (hχ' : ∀ y, ‖fderiv ℝ χ y‖ ≤ K / r) :
    ∀ᵐ y, ‖fderiv ℝ (fun z ↦ χ z * (u (ballRetr x r z) - c)) y‖ₑ ≤
      (ball x r).indicator (fun y ↦ ‖fderiv ℝ u y‖ₑ) y +
        (ball x (2 * r) \ closedBall x r).indicator
          (fun y ↦ reflIntegrand K r c u (ballRetr x r y)) y := by
  have hR : LipschitzWith 3 (ballRetr x r) := lipschitzWith_ballRetr hr
  filter_upwards [LipschitzWith.ae_differentiableAt (μ := volume) hR,
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero volume x hr.ne')]
    with y hRy hsph
  by_cases h1 : y ∈ ball x r
  · have hev : (fun z ↦ χ z * (u (ballRetr x r z) - c)) =ᶠ[nhds y] fun z ↦ u z - c := by
      filter_upwards [isOpen_ball.mem_nhds h1] with z hz
      rw [hχ1 z (ball_subset_closedBall hz), ballRetr_of_mem_closedBall hr
        (ball_subset_closedBall hz), one_mul]
    rw [hev.fderiv_eq, fderiv_sub_const, indicator_of_mem h1]
    exact le_self_add
  have h1' : r < ‖y - x‖ := by
    have : ¬ ‖y - x‖ < r := by simpa [mem_ball, dist_eq_norm] using h1
    refine lt_of_le_of_ne (not_lt.1 this) fun h ↦ hsph ?_
    simp [h]
  by_cases h2 : y ∈ ball x (2 * r)
  · have hA : y ∈ ball x (2 * r) \ closedBall x r :=
      mem_annulus_iff.2 ⟨h1', by simpa [mem_ball, dist_eq_norm] using h2⟩
    rw [indicator_of_mem hA, indicator_of_notMem h1, zero_add]
    have hb := norm_fderiv_mul_comp_le (χ := χ) (v := fun z ↦ u z - c) (R := ballRetr x r)
      (hχ.differentiable (by simp)) ((hu.differentiable (by simp)).sub_const c) hRy hR
      (by rw [abs_of_nonneg (hχ0 y).1]; exact (hχ0 y).2)
    rw [fderiv_sub_const] at hb
    have hK : 0 ≤ K / r := (norm_nonneg _).trans (hχ' y)
    have hreal : ‖fderiv ℝ (fun z ↦ χ z * (u (ballRetr x r z) - c)) y‖ ≤
        K / r * |u (ballRetr x r y) - c| + 3 * ‖fderiv ℝ u (ballRetr x r y)‖ :=
      hb.trans (add_le_add (mul_le_mul_of_nonneg_right (hχ' y) (abs_nonneg _)) le_rfl)
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hK,
      ENNReal.ofReal_mul (by norm_num), ← Real.eNorm_eq_ofReal_abs, ofReal_norm]
    simp [reflIntegrand]
  · have hev : (fun z ↦ χ z * (u (ballRetr x r z) - c)) =ᶠ[nhds y] fun _ ↦ 0 := by
      have : y ∈ (tsupport χ)ᶜ := fun h ↦ h2 (hts h)
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds this] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    rw [hev.fderiv_eq]
    simp

/-- The reflected function `χ · (u ∘ R - c)` is Lipschitz. -/
theorem exists_lipschitzWith_reflected {u χ : E → ℝ} {K c : ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχ0 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hχ' : ∀ y, ‖fderiv ℝ χ y‖ ≤ K / r) :
    ∃ L : ℝ≥0, LipschitzWith L (fun z ↦ χ z * (u (ballRetr x r z) - c)) := by
  have hK : 0 ≤ K / r := (norm_nonneg _).trans (hχ' x)
  have hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z ↦ u z - c) := hu.sub contDiff_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    ((hv.continuous_fderiv (by simp)).continuousOn)
  obtain ⟨N, hN⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    hv.continuous.continuousOn
  have hχl : LipschitzWith (K / r).toNNReal χ := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hχ.differentiable (by simp)) fun y ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK]
    exact hχ' y
  have hvl : LipschitzOnWith M.toNNReal (fun z ↦ u z - c) (closedBall x r) := by
    refine (convex_closedBall x r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hv.differentiable (by simp) z) fun z hz ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM z hz).trans (Real.le_coe_toNNReal M)
  have hχ1 : ∀ y, |χ y| ≤ 1 := fun y ↦ by rw [abs_of_nonneg (hχ0 y).1]; exact (hχ0 y).2
  exact ⟨(K / r).toNNReal * N.toNNReal + 3 * M.toNNReal,
    lipschitzWith_mul_comp (v := fun z ↦ u z - c) (R := ballRetr x r) hχl hχ1 hvl
    (fun z hz ↦ (hN z hz).trans (Real.le_coe_toNNReal N))
    (lipschitzWith_ballRetr hr) fun y ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact norm_ballRetr_sub_le hr y⟩

theorem exists_eLpNorm_sub_setAverage_le_lintegral_fderiv {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {u : E → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → ∀ {x : E} {r : ℝ},
      0 < r → eLpNorm ((ball x r).indicator fun y ↦ u y - ⨍ z in ball x r, u z) p volume ≤
        C * ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_fderiv_unitBump (E := E)
  set Cs : ℝ≥0∞ := (eLpNormLESNormFDerivOneConst (volume : Measure E) p : ℝ≥0∞) with hCs
  set n := Module.finrank ℝ E with hn
  refine ⟨Cs * (1 + 12 ^ n * (ENNReal.ofReal K * 2 ^ (n + 1) + 3)), ?_, ?_⟩
  · refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
          ENNReal.ofNat_ne_top⟩)⟩)
  intro u hu x r hr
  set c : ℝ := ⨍ z in ball x r, u z with hc
  set I := ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ with hI
  obtain ⟨χ, hχ01, hχ1, hχ'⟩ := exists_scaled_cutoff hK x hr
  set G : E → ℝ := fun z ↦ χ z * (u (ballRetr x r z) - c) with hG
  obtain ⟨L, hL⟩ := exists_lipschitzWith_reflected (c := c) hr hu χ.contDiff hχ01 hχ'
  have hcs : HasCompactSupport G := χ.hasCompactSupport.mul_right
  obtain ⟨hGbv, hGV⟩ := hL.memBV_variation_le hcs
  have step1 : eLpNorm ((ball x r).indicator fun y ↦ u y - c) p volume ≤ eLpNorm G p volume := by
    refine eLpNorm_mono ((hu.continuous.sub continuous_const).aestronglyMeasurable.indicator
      isOpen_ball.measurableSet) fun y ↦ ?_
    by_cases hy : y ∈ ball x r
    · rw [indicator_of_mem hy, hG]
      simp only [hχ1 y (ball_subset_closedBall hy), one_mul,
        ballRetr_of_mem_closedBall hr (ball_subset_closedBall hy)]
      exact le_rfl
    · rw [indicator_of_notMem hy]; simp only [norm_zero]; exact norm_nonneg _
  have hS := hGbv.eLpNorm_le_of_hasCompactSupport hcs hp
  have hae := enorm_fderiv_reflected_le (c := c) hr hu χ.contDiff hχ01 hχ1 χ.tsupport_subset hχ'
  have hmeas1 : Measurable ((ball x r).indicator fun y ↦ ‖fderiv ℝ u y‖ₑ) :=
    ((hu.continuous_fderiv (by simp)).eNorm.measurable).indicator isOpen_ball.measurableSet
  have hA : MeasurableSet (ball x (2 * r) \ closedBall x r) :=
    isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet
  have hgrad : ∫⁻ y, ‖fderiv ℝ G y‖ₑ ≤
      I + (12 : ℝ≥0∞) ^ n * (ENNReal.ofReal (K / r) * (∫⁻ y in ball x r, ‖u y - c‖ₑ) + 3 * I) := by
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_add_left hmeas1, lintegral_indicator isOpen_ball.measurableSet,
      lintegral_indicator hA]
    refine add_le_add le_rfl ((lintegral_annulus_comp_le hr
      (measurable_reflIntegrand hu K r c)).trans (mul_le_mul' le_rfl (le_of_eq ?_)))
    have h1 : Measurable fun z ↦ ‖u z - c‖ₑ :=
      (hu.continuous.sub continuous_const).eNorm.measurable
    have h2 : Measurable fun z ↦ ‖fderiv ℝ u z‖ₑ :=
      (hu.continuous_fderiv (by simp)).eNorm.measurable
    simp only [reflIntegrand]
    rw [lintegral_add_left (h1.const_mul _), lintegral_const_mul _ h1, lintegral_const_mul _ h2]
  have hpoin : ∫⁻ y in ball x r, ‖u y - c‖ₑ ≤ 2 ^ (n + 1) * ENNReal.ofReal r * I :=
    lintegral_enorm_sub_average_le_smooth hu hr
  have hab : ENNReal.ofReal (K / r) * ENNReal.ofReal r = ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_mul (div_nonneg hK0 hr.le), div_mul_cancel₀ _ hr.ne']
  calc eLpNorm ((ball x r).indicator fun y ↦ u y - c) p volume
      ≤ eLpNorm G p volume := step1
    _ ≤ Cs * variation ⊤ G := hS
    _ ≤ Cs * ∫⁻ y, ‖fderiv ℝ G y‖ₑ := by gcongr
    _ ≤ Cs * (I + 12 ^ n * (ENNReal.ofReal (K / r) * (2 ^ (n + 1) * ENNReal.ofReal r * I) +
          3 * I)) := by
        gcongr
        refine hgrad.trans ?_
        have := mul_le_mul' (le_refl (ENNReal.ofReal (K / r))) hpoin
        exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add this le_rfl))
    _ = _ := by
        rw [← hab]
        ring

end BV
