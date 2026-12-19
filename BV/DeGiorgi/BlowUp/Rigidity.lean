/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.BallCutoff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# One-dimensional rigidity for blow-up limits

If `F ⊆ E` is measurable, `ν ∈ E*`, `ν e = 1`, `D_w 1_F = 0` for `w ∈ ker ν` and `D_e 1_F ≥ 0`
(as distributions on `E`), then `F` is a.e. empty, everything, or a half-space `{ν > a}`.
(Proof idea: mollify; the mollification is a function of `ν y` only and nondecreasing.)

## Main declarations

* `ae_eq_halfSpace_of_distribution`: the rigidity statement above.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal Convolution
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- The hyperplane `{ν = a}` is Lebesgue-null when `ν e = 1`. -/
theorem volume_hyperplane_eq_zero (ν : E →L[ℝ] ℝ) (e : E) (he : ν e = 1) (a : ℝ) :
    volume {y : E | ν y = a} = 0 := by
  have hker : LinearMap.ker (ν : E →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro h
    have : e ∈ LinearMap.ker (ν : E →ₗ[ℝ] ℝ) := by rw [h]; trivial
    simp [LinearMap.mem_ker, he] at this
  have h0 := Measure.addHaar_submodule (volume : Measure E) _ hker
  have : {y : E | ν y = a} =
      (fun y : E ↦ y + (-(a • e))) ⁻¹' (LinearMap.ker (ν : E →ₗ[ℝ] ℝ) : Set E) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_add, map_neg, map_smul, he, smul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [this, measure_preimage_add_right]
  exact h0

/-- A differentiable function with zero derivative along `ker ν` and nonnegative derivative along
`e` is a nondecreasing function of `ν`. -/
theorem le_of_lineDeriv {G : E → ℝ} (ν : E →L[ℝ] ℝ) (e : E) (he : ν e = 1)
    (hG : ∀ y, DifferentiableAt ℝ G y) (hw : ∀ y w, ν w = 0 → lineDeriv ℝ G y w = 0)
    (hpos : ∀ y, 0 ≤ lineDeriv ℝ G y e) {y y' : E} (h : ν y ≤ ν y') : G y ≤ G y' := by
  set s := ν (y' - y) with hs
  have hs0 : 0 ≤ s := by rw [hs, map_sub]; linarith
  set w := y' - y - s • e with hw'
  have hνw : ν w = 0 := by simp [hw', hs, he]
  have hy' : y' = (y + s • e) + w := by simp [hw']
  -- constancy along `w`
  have h1 : G (y + s • e + w) = G (y + s • e) := by
    set φ : ℝ → ℝ := fun t ↦ G ((y + s • e) + t • w) with hφ
    have hd : ∀ t, HasDerivAt φ (lineDeriv ℝ G ((y + s • e) + t • w) w) t := by
      intro t
      have h2 : HasDerivAt (fun t : ℝ ↦ (y + s • e) + t • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add (y + s • e)
      have h3 := (hG ((y + s • e) + t • w)).hasFDerivAt.comp_hasDerivAt t h2
      rwa [← (hG _).lineDeriv_eq_fderiv] at h3
    have hconst : φ 1 = φ 0 := by
      refine is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ ?_) 1 0
      rw [(hd t).deriv]; exact hw _ _ hνw
    simpa [hφ] using hconst
  -- monotonicity along `e`
  have h2 : G y ≤ G (y + s • e) := by
    set φ : ℝ → ℝ := fun t ↦ G (y + t • e) with hφ
    have hd : ∀ t, HasDerivAt φ (lineDeriv ℝ G (y + t • e) e) t := by
      intro t
      have h2 : HasDerivAt (fun t : ℝ ↦ y + t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add y
      have h3 := (hG (y + t • e)).hasFDerivAt.comp_hasDerivAt t h2
      rwa [← (hG _).lineDeriv_eq_fderiv] at h3
    have hm : Monotone φ :=
      monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt)
        (fun t ↦ by rw [(hd t).deriv]; exact hpos _)
    simpa [hφ] using hm hs0
  rw [hy', h1]; exact h2

/-- Convolution `y ↦ ∫ ρ(y - t) u(t) dt` has line derivative `∫ (∂_w ρ)(y - t) u(t) dt`. -/
theorem hasFDerivAt_conv_aux (u ρ : E → ℝ) (hu : LocallyIntegrable u volume)
    (hcs : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (y : E) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ) L y ∧
      ∀ w, L w = ∫ t, u t * fderiv ℝ ρ (y - t) w := by
  have h := hcs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
    hu hρ y
  refine ⟨_, h, fun w ↦ ?_⟩
  rw [convolution_precompR_apply _ hu (hcs.fderiv ℝ) (hρ.continuous_fderiv one_ne_zero)]
  simp [convolution_def]

/-- The reflected-translated test function `t ↦ ρ₀(y - t)`. -/
def reflTest (ρ₀ : E → ℝ) (hcs : HasCompactSupport ρ₀)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ₀) (y : E) : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨fun t ↦ ρ₀ (y - t), hρ.comp (contDiff_const.sub contDiff_id),
    hcs.comp_homeomorph (Homeomorph.subLeft y), fun _ _ ↦ by simp⟩

theorem lineDeriv_reflTest (ρ₀ : E → ℝ) (hcs : HasCompactSupport ρ₀)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ₀) (y t w : E) :
    lineDeriv ℝ (reflTest ρ₀ hcs hρ y) t w = -fderiv ℝ ρ₀ (y - t) w := by
  have hd : DifferentiableAt ℝ ρ₀ (y - t) := (hρ.differentiable (by simp)) _
  have h := hd.hasFDerivAt.comp t ((hasFDerivAt_id t).const_sub y)
  change lineDeriv ℝ (ρ₀ ∘ HSub.hSub y) t w = _
  rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
  simp

theorem conv_mono_aux {F : Set E} (hF : MeasurableSet F) (ν : E →L[ℝ] ℝ) (e : E)
    (he : ν e = 1)
    (h0 : ∀ (ψ : 𝓓((⊤ : Opens E), ℝ)) (w : E), ν w = 0 →
      ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y w = 0)
    (h1 : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), (∀ y, 0 ≤ ψ y) →
      ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y e ≤ 0)
    (ρ₀ : E → ℝ) (hcs : HasCompactSupport ρ₀)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ₀) (hnn : ∀ t, 0 ≤ ρ₀ t) {y y' : E}
    (h : ν y ≤ ν y') :
    ∫ t, F.indicator (fun _ ↦ (1 : ℝ)) t * ρ₀ (y - t) ≤
      ∫ t, F.indicator (fun _ ↦ (1 : ℝ)) t * ρ₀ (y' - t) := by
  set u := F.indicator (fun _ ↦ (1 : ℝ)) with hu
  have hul : LocallyIntegrable u volume := (locallyIntegrable_const (1 : ℝ)).indicator hF
  have hρ1 : ContDiff ℝ 1 ρ₀ := hρ.of_le (by simp)
  have key : ∀ z, ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun y ↦ ∫ t, u t * ρ₀ (y - t)) L z ∧
      ∀ w, L w = -∫ t, u t * lineDeriv ℝ (reflTest ρ₀ hcs hρ z) t w := by
    intro z
    obtain ⟨L, hL, hLw⟩ := hasFDerivAt_conv_aux u ρ₀ hul hcs hρ1 z
    refine ⟨L, ?_, fun w ↦ ?_⟩
    · exact hL
    · rw [hLw, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [lineDeriv_reflTest]; ring
  choose L hL hLw using key
  refine le_of_lineDeriv ν e he (fun z ↦ (hL z).differentiableAt) (fun z w hw ↦ ?_)
    (fun z ↦ ?_) h
  · rw [(hL z).differentiableAt.lineDeriv_eq_fderiv, (hL z).fderiv, hLw, h0 _ _ hw, neg_zero]
  · rw [(hL z).differentiableAt.lineDeriv_eq_fderiv, (hL z).fderiv, hLw]
    have := h1 (reflTest ρ₀ hcs hρ z) (fun t ↦ hnn _)
    linarith

theorem ae_eq_halfSpace_of_distribution {F : Set E} (hF : MeasurableSet F) (ν : E →L[ℝ] ℝ) (e : E)
    (he : ν e = 1)
    (h0 : ∀ (ψ : 𝓓((⊤ : Opens E), ℝ)) (w : E), ν w = 0 →
      ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y w = 0)
    (h1 : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), (∀ y, 0 ≤ ψ y) →
      ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y e ≤ 0) :
    F =ᵐ[volume] ∅ ∨ F =ᵐ[volume] univ ∨ ∃ a : ℝ, F =ᵐ[volume] {y | a < ν y} := by
  set u := F.indicator (fun _ ↦ (1 : ℝ)) with hu
  have hul : LocallyIntegrable u volume := (locallyIntegrable_const (1 : ℝ)).indicator hF
  -- bump functions
  let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity, by
      have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) this]; nlinarith⟩
  have hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ' : ∀ᶠ k in atTop, (φ k).rOut ≤ 2 * (φ k).rIn :=
    Eventually.of_forall fun k ↦ le_of_eq (by
      change 1 / ((k : ℝ) + 1) = 2 * (1 / (2 * ((k : ℝ) + 1)))
      field_simp)
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure E)) hφ hφ' hul
  have hG : ∀ k y, ((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) y =
      ∫ t, u t * (φ k).normed volume (y - t) := by
    intro k y
    have := mollifyFun_apply' volume (φ k) u y
    simp only [mollifyFun] at this
    rw [this]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])
  have hmono : ∀ y y',
      y ∈ {y | Tendsto (fun k ↦ ((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] u) y) atTop (𝓝 (u y))} →
      y' ∈ {y | Tendsto (fun k ↦ ((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] u) y) atTop (𝓝 (u y))} → ν y ≤ ν y' → u y ≤ u y' := by
    intro y y' hy hy' hle
    refine le_of_tendsto_of_tendsto hy hy' (Eventually.of_forall fun k ↦ ?_)
    simp only []
    rw [hG, hG]
    exact conv_mono_aux hF ν e he h0 h1 _ ((φ k).hasCompactSupport_normed)
      ((φ k).contDiff_normed) ((φ k).nonneg_normed) hle
  set Good := {y | Tendsto (fun k ↦ ((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
      volume] u) y) atTop (𝓝 (u y))} with hGood
  have hN : volume Goodᶜ = 0 := hae
  have hu01 : ∀ y, u y = 1 ↔ y ∈ F := fun y ↦ by
    by_cases h : y ∈ F <;> simp [hu, h]
  -- the set of heights of good points of `F`
  set S : Set ℝ := ν '' (F ∩ Good) with hS
  have hup : ∀ y ∈ Good, ∀ s ∈ S, s < ν y → y ∈ F := by
    intro y hy s hs hlt
    obtain ⟨y0, ⟨hy0F, hy0G⟩, rfl⟩ := hs
    have := hmono y0 y hy0G hy hlt.le
    by_contra hyF
    have h0' : u y = 0 := by simp [hu, hyF]
    have h1' : u y0 = 1 := (hu01 y0).2 hy0F
    linarith
  by_cases hSe : S = ∅
  · left
    have : F ⊆ Goodᶜ := by
      intro y hy hyG
      have : ν y ∈ S := ⟨y, ⟨hy, hyG⟩, rfl⟩
      rw [hSe] at this; exact this
    exact (ae_eq_empty.2 (measure_mono_null this hN))
  by_cases hSb : BddBelow S
  · right; right
    obtain ⟨a, ha⟩ : ∃ a, IsGLB S a :=
      ⟨sInf S, isGLB_csInf (Set.nonempty_iff_ne_empty.2 hSe) hSb⟩
    refine ⟨a, ?_⟩
    have h2 : ∀ᵐ y ∂(volume : Measure E), y ∉ {y | ν y = a} :=
      measure_eq_zero_iff_ae_notMem.1 (volume_hyperplane_eq_zero ν e he a)
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae, h2] with y hy hy2
    constructor
    · intro hyF
      have : a ≤ ν y := ha.1 ⟨y, ⟨hyF, hy⟩, rfl⟩
      exact lt_of_le_of_ne this (fun h ↦ hy2 h.symm)
    · intro hlt
      obtain ⟨c, hc, -, hcy⟩ := ha.exists_between hlt
      exact hup y hy c hc hcy
  · right; left
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae] with y hy
    simp only [mem_univ, iff_true]
    obtain ⟨c, hc, hcy⟩ := not_bddBelow_iff.1 hSb (ν y)
    exact hup y hy c hc hcy

end BV
