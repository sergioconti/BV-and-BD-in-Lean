/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Inequalities.SobolevPoincareBallSmooth
import BV.Inequalities.SmoothVariation

/-!
# The Sobolev–Poincaré inequality on a ball for `BV` functions

For `n = dim E ≥ 2`, `p = n/(n-1)`: `‖f - f_B‖_{L^p(B)} ≤ C |Df|(B)` for every ball `B = B_r(x)`
and `f ∈ BV(B)`, with `C` depending only on `E`.

## Main declarations

* `exists_eLpNorm_sub_setAverage_ball_le`: the inequality above.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- Fatou for `eLpNorm` along a.e. convergent sequences. -/
theorem eLpNorm_le_of_ae_tendsto {p : ℝ≥0∞} {h : ℕ → E → ℝ} {h₀ : E → ℝ} {M : ℝ≥0∞}
    (hm : ∀ n, AEStronglyMeasurable (h n) volume) (hm₀ : AEStronglyMeasurable h₀ volume)
    (hlim : ∀ᵐ y, Tendsto (fun n ↦ h n y) atTop (𝓝 (h₀ y)))
    (hM : ∀ n, eLpNorm (h n) p volume ≤ M) : eLpNorm h₀ p volume ≤ M :=
  (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm hm h₀ hm₀ hlim).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hM))

/-- The estimate on a strictly smaller concentric ball, from the estimate for smooth functions. -/
theorem eLpNorm_sub_setAverage_ball_le_of_lt {p : ℝ≥0} {C₀ : ℝ≥0∞}
    (hC : ∀ {u : E → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → ∀ {x : E} {r : ℝ}, 0 < r →
      eLpNorm ((ball x r).indicator fun y ↦ u y - ⨍ z in ball x r, u z) p volume ≤
        C₀ * ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ)
    {f : E → ℝ} {x : E} {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (hf : MemBV (⟨ball x r, isOpen_ball⟩ : Opens E) f) :
    eLpNorm ((ball x s).indicator fun y ↦ f y - ⨍ z in ball x s, f z) p volume ≤
      C₀ * variation (⟨ball x r, isOpen_ball⟩ : Opens E) f := by
  set U : Opens E := ⟨ball x r, isOpen_ball⟩ with hU
  set g : E → ℝ := (ball x r).indicator f with hg
  have hg1 : Integrable g := (integrable_indicator_iff isOpen_ball.measurableSet).2 hf.1
  set δ : ℝ := (r - s) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hpos (k : ℕ) : 0 < δ / ((k + 1 : ℕ) : ℝ) := by positivity
  let ρ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨δ / ((k + 1 : ℕ) : ℝ) / 2, δ / ((k + 1 : ℕ) : ℝ), by have := hpos k; positivity,
      by have := hpos k; linarith⟩
  have hρ : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 1)
  have hρle (k : ℕ) : (ρ k).rOut ≤ δ := by
    change δ / ((k + 1 : ℕ) : ℝ) ≤ δ
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := ρ) (l := atTop) (K := 2) hρ (Eventually.of_forall fun k ↦ by
      change δ / ((k + 1 : ℕ) : ℝ) ≤ 2 * (δ / ((k + 1 : ℕ) : ℝ) / 2)
      linarith) hg1.locallyIntegrable
  set u : ℕ → E → ℝ := fun k ↦ mollifyFun (ρ k) volume g with hu
  have hsm (k : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u k) := contDiff_mollifyFun (ρ k) hg1
  -- bound for each `k`
  have hk (k : ℕ) : eLpNorm ((ball x s).indicator fun y ↦ u k y - ⨍ z in ball x s, u k z) p
      volume ≤ C₀ * variation U f := by
    refine (hC (hsm k) hs).trans ?_
    gcongr
    set Ω' : Opens E := ⟨ball x (r - δ), isOpen_ball⟩ with hΩ'
    have hKΩ : closedBall x s ⊆ (Ω' : Set E) := by
      refine closedBall_subset_ball ?_
      rw [hδ]; linarith
    calc ∫⁻ y in ball x s, ‖fderiv ℝ (u k) y‖ₑ
        ≤ ∫⁻ y in interior (closedBall x s), ‖fderiv ℝ (u k) y‖ₑ :=
          lintegral_mono_set ball_subset_interior_closedBall
      _ ≤ variation Ω' (u k) :=
          lintegral_enorm_fderiv_le_variation_of_contDiff (hsm k) (isCompact_closedBall x s) hKΩ
      _ ≤ variation U f := by
          refine variation_mollifyFun_le (Ω := U) (Ω' := Ω') hf.1 (ρ k) fun z hz ↦ ?_
          intro w hw
          have h1 : dist w z ≤ δ := (mem_closedBall.1 hw).trans (hρle k)
          have h2 : dist z x < r - δ := mem_ball.1 hz
          change w ∈ ball x r
          rw [mem_ball]
          exact (dist_triangle w z x).trans_lt (by linarith)
  -- convergence of the averages
  have hL1 : Tendsto (fun k ↦ ∫ z, ‖u k z - g z‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ', hδ', hδ'ρ⟩ := exists_integral_norm_mollifyFun_sub_le (μ := volume) hg1
      (half_pos hε)
    filter_upwards [(hρ.eventually (gt_mem_nhds hδ'))] with k hk
    have := hδ'ρ (ρ k) hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z ↦ norm_nonneg _)]
    linarith
  have hint (k : ℕ) : Integrable (u k) := integrable_mollifyFun volume (ρ k) hg1
  have hset : Tendsto (fun k ↦ ∫ z in ball x s, u k z) atTop (𝓝 (∫ z in ball x s, f z)) := by
    have hfg : ∫ z in ball x s, f z = ∫ z in ball x s, g z :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
        simp [hg, indicator_of_mem (ball_subset_ball hsr.le hz)]
    rw [hfg, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hL1
    rw [← integral_sub (hint k).integrableOn hg1.integrableOn]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_le_integral (hint k |>.sub hg1).norm
      (Eventually.of_forall fun z ↦ norm_nonneg _)
  have havg : Tendsto (fun k ↦ ⨍ z in ball x s, u k z) atTop (𝓝 (⨍ z in ball x s, f z)) := by
    simp only [setAverage_eq]
    exact hset.const_smul _
  -- Fatou
  refine eLpNorm_le_of_ae_tendsto (h := fun k ↦ (ball x s).indicator fun y ↦
    u k y - ⨍ z in ball x s, u k z) (fun k ↦ ?_) ?_ ?_ hk
  · exact (((hsm k).continuous.sub continuous_const).aestronglyMeasurable).indicator
      isOpen_ball.measurableSet
  · refine (aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet).2 ?_
    exact ((hf.1.mono_set (ball_subset_ball hsr.le)).aestronglyMeasurable.sub
      aestronglyMeasurable_const)
  · filter_upwards [hae] with y hy
    by_cases hyB : y ∈ ball x s
    · simp only [indicator_of_mem hyB]
      have hgy : g y = f y := by simp [hg, indicator_of_mem (ball_subset_ball hsr.le hyB)]
      rw [hgy] at hy
      exact hy.sub havg
    · simp [indicator_of_notMem hyB]

theorem exists_eLpNorm_sub_setAverage_ball_le {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {Ω : Opens E} {f : E → ℝ}, MemBV Ω f → ∀ {x : E} {r : ℝ}, 0 < r →
      ball x r ⊆ Ω →
      eLpNorm ((ball x r).indicator fun y ↦ f y - ⨍ z in ball x r, f z) p volume ≤
        C * variation (⟨ball x r, isOpen_ball⟩ : Opens E) f := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_eLpNorm_sub_setAverage_le_lintegral_fderiv (E := E) hp
  refine ⟨C₀, hC₀, fun {Ω f} hf x r hr hball ↦ ?_⟩
  set U : Opens E := ⟨ball x r, isOpen_ball⟩ with hU
  have hfU : MemBV U f := hf.mono hball
  -- radii `s j ↑ r`
  set s : ℕ → ℝ := fun j ↦ r * (1 - 1 / ((j : ℝ) + 2)) with hs
  have hs0 (j : ℕ) : 0 < s j := by
    have : (1 : ℝ) / ((j : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    simp only [hs]; exact mul_pos hr (by linarith)
  have hsr (j : ℕ) : s j < r := by
    simp only [hs]; have : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    nlinarith
  have hsmono : Monotone s := by
    intro i j hij
    simp only [hs]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) := by
      gcongr
    linarith
  have hstend : Tendsto s atTop (𝓝 r) := by
    have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun j ↦ ?_
      simp only [Function.comp]
      push_cast; ring_nf
    have h2 : Tendsto (fun j : ℕ ↦ r * (1 - 1 / ((j : ℝ) + 2))) atTop (𝓝 (r * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
    have h3 : r * (1 - 0) = r := by ring
    rw [h3] at h2
    exact h2
  have hUnion : (⋃ j, ball x (s j)) = ball x r := by
    refine Subset.antisymm (iUnion_subset fun j ↦ ball_subset_ball (hsr j).le) fun y hy ↦ ?_
    have : ∀ᶠ j in atTop, dist y x < s j := hstend.eventually (lt_mem_nhds (mem_ball.1 hy))
    obtain ⟨j, hj⟩ := this.exists
    exact mem_iUnion.2 ⟨j, mem_ball.2 hj⟩
  have hmono : Monotone fun j ↦ ball x (s j) := fun i j hij ↦ ball_subset_ball (hsmono hij)
  have hset : Tendsto (fun j ↦ ∫ z in ball x (s j), f z) atTop (𝓝 (∫ z in ball x r, f z)) := by
    have := tendsto_setIntegral_of_monotone (μ := volume) (f := f) (fun j ↦ measurableSet_ball)
      hmono (by rw [hUnion]; exact hfU.1)
    rwa [hUnion] at this
  have hvol : Tendsto (fun j ↦ volume.real (ball x (s j))) atTop (𝓝 (volume.real (ball x r))) := by
    have := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hUnion] at this
    exact (ENNReal.tendsto_toReal measure_ball_lt_top.ne).comp this
  have havg : Tendsto (fun j ↦ ⨍ z in ball x (s j), f z) atTop (𝓝 (⨍ z in ball x r, f z)) := by
    simp only [setAverage_eq]
    have hpos : 0 < volume.real (ball x r) :=
      ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
    exact (hvol.inv₀ hpos.ne').smul hset
  refine eLpNorm_le_of_ae_tendsto (h := fun j ↦ (ball x (s j)).indicator fun y ↦
    f y - ⨍ z in ball x (s j), f z) (fun j ↦ ?_) ?_ (Eventually.of_forall fun y ↦ ?_)
    (fun j ↦ eLpNorm_sub_setAverage_ball_le_of_lt hC (hs0 j) (hsr j) hfU)
  · refine (aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet).2 ?_
    exact ((hfU.1.mono_set (ball_subset_ball (hsr j).le)).aestronglyMeasurable.sub
      aestronglyMeasurable_const)
  · exact (aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet).2
      (hfU.1.aestronglyMeasurable.sub aestronglyMeasurable_const)
  · by_cases hy : y ∈ ball x r
    · have : ∀ᶠ j in atTop, y ∈ ball x (s j) := by
        have h := hstend.eventually (lt_mem_nhds (mem_ball.1 hy))
        exact h.mono fun j hj ↦ mem_ball.2 hj
      rw [indicator_of_mem hy]
      refine (havg.const_sub (f y)).congr' (this.mono fun j hj ↦ ?_)
      simp only [indicator_of_mem hj]
    · have : ∀ j, y ∉ ball x (s j) := fun j hj ↦ hy (ball_subset_ball (hsr j).le hj)
      simp [indicator_of_notMem hy, indicator_of_notMem (this _)]

end BV
