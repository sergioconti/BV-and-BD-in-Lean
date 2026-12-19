/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Inequalities.Poincare
import BV.Decomposition.DerivSubTestFunction
import BV.Decomposition.DerivDifferentiation
import BV.ForMathlib.DyadicAverage
import BV.Basic.PartitionOfUnity
import BV.GMT.ApproxLimit

/-!
# Approximate differentiability of `BV` functions

**Theorem (Calderón–Zygmund).** If `f ∈ BV(Ω)`, then for almost every `x ∈ Ω`
`⨍_{B_r(x)} |f(y) - f(x) - ∇f(x)(y - x)| dy = o(r)`.

Proof: with `g(y) = f(y) - f(x) - c(y - x)`, `c = ∇f(x)`, the function `g` agrees on a ball with
`f - θ` for a test function `θ`, so `V(g, B_r) = ∫_{B_r} ‖∇f - c‖ + |D^s f|(B_r)` (from the
Lebesgue decomposition of `D(f - θ)`), which is `o(r^n)` at a.e. `x`. The Poincaré inequality on
balls gives `⨍_{B_r} |g - g_{B_r}| ≤ r ε(r)` with `ε(r) → 0`, and the dyadic lemma
(`tendsto_setAverage_abs_div_of_poincare_closedBall`) gives `⨍_{B_r} |g| = o(r)`.

## Main declarations

* `exists_testFunction_affine`: a test function equal to an affine function near `x`.
* `MemBV.ae_approxDifferentiable`: approximate differentiability a.e.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal
open TestFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A test function that coincides with an affine function near `x`. -/
theorem exists_testFunction_affine {x : E} (hx : x ∈ (Ω : Set E)) (a : ℝ) (c : E →L[ℝ] ℝ) :
    ∃ R > 0, closedBall x R ⊆ (Ω : Set E) ∧ ∃ θ : 𝓓(Ω, ℝ),
      (∀ y ∈ closedBall x R, θ y = a + c (y - x)) ∧ (∀ y ∈ ball x R, fderiv ℝ θ y = c) := by
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  set R := R₀ / 2 with hRdef
  have hR : 0 < R := half_pos hR₀
  have hKU : closedBall x R ⊆ ball x R₀ := closedBall_subset_ball (half_lt_self hR₀)
  obtain ⟨χ, hχ01, hχ1, hχs⟩ := TestFunction.exists_cutoff (Ω := Ω) (isCompact_closedBall x R)
    isOpen_ball hKU hball
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E ↦ a + c (y - x)) :=
    contDiff_const.add (c.contDiff.comp (contDiff_id.sub contDiff_const))
  refine ⟨R, hR, hKU.trans hball, TestFunction.smulSmooth _ hs χ, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [TestFunction.smulSmooth_apply, hχ1 y hy, smul_eq_mul, mul_one]
  · have hev : TestFunction.smulSmooth _ hs χ =ᶠ[𝓝 y] fun z : E ↦ a + c (z - x) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [TestFunction.smulSmooth_apply, hχ1 z (ball_subset_closedBall hz), smul_eq_mul, mul_one]
    rw [hev.fderiv_eq]
    have : HasFDerivAt (fun z : E ↦ a + c (z - x)) c y := by
      simpa using (c.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_add a
    exact this.fderiv

instance (f : E → ℝ) : IsFiniteMeasure ((derivSing Ω f).variation (V := E →L[ℝ] ℝ)) :=
  isFiniteMeasure_of_le (totalVariation Ω f) (by
    rw [totalVariation_eq_add]
    exact Measure.le_add_left le_rfl)

/-- The variation of `f - θ` on a small ball, where `θ` is a test function with `∇θ = c` on the
ball, is controlled by the average of `‖∇f - c‖` and the singular part. -/
theorem MemBV.variation_ball_sub_testFunction_le {f : E → ℝ} (hf : MemBV Ω f) {x : E}
    (c : E →L[ℝ] ℝ) {R : ℝ} (hRΩ : closedBall x R ⊆ (Ω : Set E)) (θ : 𝓓(Ω, ℝ))
    (hθ : ∀ y ∈ ball x R, fderiv ℝ θ y = c) {r : ℝ} (_hr : 0 < r) (hrR : r ≤ R) :
    (variation ⟨ball x r, isOpen_ball⟩ (f - ⇑θ)).toReal ≤
      (∫ y in closedBall x r, ‖derivDensityExt Ω f y - c‖) +
        ((derivSing Ω f).variation (V := E →L[ℝ] ℝ)
          (Subtype.val ⁻¹' closedBall x r)).toReal := by
  have hle : (⟨ball x r, isOpen_ball⟩ : Opens E) ≤ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR)).trans hRΩ
  have hint : IntegrableOn (fun y ↦ derivDensityExt Ω f y - c) (closedBall x r) :=
    (integrable_derivDensityExt (Ω := Ω) f).integrableOn.sub
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hS : (derivSing Ω f).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' closedBall x r) ≠ ∞ :=
    measure_ne_top _ _
  have hL : ∫⁻ z in Subtype.val ⁻¹' ball x r, ‖derivDensity Ω f z - fderiv ℝ θ z‖ₑ ∂(Opens.leb Ω)
      ≤ ENNReal.ofReal (∫ y in closedBall x r, ‖derivDensityExt Ω f y - c‖) := by
    have h1 : ∫⁻ z in Subtype.val ⁻¹' ball x r, ‖derivDensity Ω f z - fderiv ℝ θ z‖ₑ
          ∂(Opens.leb Ω) =
        ∫⁻ z in Subtype.val ⁻¹' ball x r, ‖derivDensity Ω f z - c‖ₑ ∂(Opens.leb Ω) := by
      refine setLIntegral_congr_fun (measurable_subtype_coe measurableSet_ball) fun z hz ↦ ?_
      rw [hθ z (ball_subset_ball hrR hz)]
    rw [h1, lintegral_subtype_derivDensity f c measurableSet_ball,
      ofReal_integral_norm_eq_lintegral_eNorm hint]
    exact lintegral_mono_set (inter_subset_left.trans ball_subset_closedBall)
  have hkey : variation ⟨ball x r, isOpen_ball⟩ (f - ⇑θ) ≤
      ENNReal.ofReal (∫ y in closedBall x r, ‖derivDensityExt Ω f y - c‖) +
        (derivSing Ω f).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' closedBall x r) := by
    rw [hf.variation_sub_testFunction_eq θ hle]
    exact add_le_add hL (measure_mono (preimage_mono ball_subset_closedBall))
  calc _ ≤ (ENNReal.ofReal (∫ y in closedBall x r, ‖derivDensityExt Ω f y - c‖) +
        (derivSing Ω f).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' closedBall x r)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hS⟩) hkey
    _ = _ := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hS,
          ENNReal.toReal_ofReal (integral_nonneg fun y ↦ norm_nonneg _)]

theorem volume_real_closedBall_eq_ball (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall x r) = volume.real (ball x r) := by
  have hsph : volume (sphere x r) = 0 := Measure.addHaar_sphere_of_ne_zero volume x hr.ne'
  rw [Measure.real, Measure.real]
  congr 1
  refine le_antisymm ?_ (measure_mono ball_subset_closedBall)
  calc volume (closedBall x r) ≤ volume (ball x r ∪ sphere x r) := by
        refine measure_mono fun y hy ↦ ?_
        rcases (mem_closedBall.1 hy).lt_or_eq with h | h
        · exact Or.inl (mem_ball.2 h)
        · exact Or.inr (mem_sphere.2 h)
    _ ≤ volume (ball x r) + volume (sphere x r) := measure_union_le _ _
    _ = volume (ball x r) := by rw [hsph, add_zero]

/-- **Approximate differentiability** of `BV` functions (Calderón–Zygmund): for almost every
`x ∈ Ω`, `⨍_{B_r(x)} |f(y) - f(x) - ∇f(x)(y - x)| dy = o(r)`. -/
theorem MemBV.ae_approxDifferentiable {f : E → ℝ} (hf : MemBV Ω f) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set E)),
      Tendsto (fun r : ℝ ↦ (⨍ y in closedBall x r,
        |f y - f x - derivDensityExt Ω f x (y - x)|) / r) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [hf.ae_tendsto_lebesgue, ae_restrict_mem Ω.isOpen.measurableSet]
    with x ⟨h1, h2, h3⟩ hxΩ
  set c := derivDensityExt Ω f x with hc
  obtain ⟨R, hR, hRΩ, θ, hθ, hθd⟩ := exists_testFunction_affine hxΩ (f x) c
  set g : E → ℝ := fun y ↦ (Ω : Set E).indicator f y - (f x + c (y - x)) with hg
  have hf0 : Integrable ((Ω : Set E).indicator f) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1
  have hgloc : LocallyIntegrable g :=
    hf0.locallyIntegrable.sub
      (by fun_prop : Continuous fun y : E ↦ f x + c (y - x)).locallyIntegrable
  -- `g = f - θ` on the closed ball
  have hgθ : ∀ y ∈ closedBall x R, g y = (f - ⇑θ) y := by
    intro y hy
    simp only [hg, Pi.sub_apply, indicator_of_mem (hRΩ hy), hθ y hy]
  set ε : ℝ → ℝ := fun r ↦ 2 ^ (Module.finrank ℝ E + 1) *
    ((⨍ y in closedBall x r, ‖derivDensityExt Ω f y - c‖) +
      ((derivSing Ω f).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' closedBall x r) /
        volume (closedBall x r)).toReal) with hεdef
  have hε : Tendsto ε (𝓝[>] 0) (𝓝 0) := by
    have h3' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    have := (h2.add h3').const_mul ((2 : ℝ) ^ (Module.finrank ℝ E + 1))
    simpa [hεdef, hc] using this
  have hP : ∀ r ∈ Ioo 0 R, ⨍ y in ball x r, |g y - ⨍ z in ball x r, g z| ≤ r * ε r := by
    rintro r ⟨hr0, hrR⟩
    have hball : ball x r ⊆ closedBall x R :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)
    have hle : (⟨ball x r, isOpen_ball⟩ : Opens E) ≤ Ω := (hball.trans hRΩ)
    have hF := hf.sub_testFunction θ
    have hFV : variation ⟨ball x r, isOpen_ball⟩ (f - ⇑θ) ≠ ∞ := (hF.mono hle).2.ne
    have hFi : IntegrableOn (f - ⇑θ) (ball x r) := hF.1.mono_set (hball.trans hRΩ)
    have hpoin := BV.integral_abs_sub_setAverage_ball_le x hr0 hFi hFV
    have hvar := hf.variation_ball_sub_testFunction_le c hRΩ θ hθd hr0 hrR.le
    have hm := volume_real_ball_pos x hr0
    have hm' := volume_real_closedBall_eq_ball x hr0
    have hgF : ∀ y ∈ ball x r, g y = (f - ⇑θ) y := fun y hy ↦ hgθ y (hball hy)
    have e1 : ⨍ z in ball x r, g z = ⨍ z in ball x r, (f - ⇑θ) z :=
      setAverage_congr_fun measurableSet_ball (Eventually.of_forall hgF)
    rw [e1]
    have e2 : ⨍ y in ball x r, |g y - ⨍ z in ball x r, (f - ⇑θ) z| =
        ⨍ y in ball x r, |(f - ⇑θ) y - ⨍ z in ball x r, (f - ⇑θ) z| :=
      setAverage_congr_fun measurableSet_ball
        (Eventually.of_forall fun y hy ↦ by rw [hgF y hy])
    rw [e2, setAverage_eq, smul_eq_mul]
    have hS : ((derivSing Ω f).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' closedBall x r) /
        volume (closedBall x r)).toReal =
        ((derivSing Ω f).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' closedBall x r)).toReal /
          volume.real (closedBall x r) := by
      rw [ENNReal.toReal_div]; rfl
    have hI : ⨍ y in closedBall x r, ‖derivDensityExt Ω f y - c‖ =
        (volume.real (closedBall x r))⁻¹ * ∫ y in closedBall x r, ‖derivDensityExt Ω f y - c‖ := by
      rw [setAverage_eq, smul_eq_mul]
    simp only [hεdef]
    rw [hI, hS, hm']
    have hm0 : (0 : ℝ) < 2 ^ (Module.finrank ℝ E + 1) := by positivity
    have : (volume.real (ball x r))⁻¹ *
        ∫ y in ball x r, |(f - ⇑θ) y - ⨍ z in ball x r, (f - ⇑θ) z| ≤
        (volume.real (ball x r))⁻¹ * (2 ^ (Module.finrank ℝ E + 1) * r *
          ((∫ y in closedBall x r, ‖derivDensityExt Ω f y - c‖) +
            ((derivSing Ω f).variation (V := E →L[ℝ] ℝ)
              (Subtype.val ⁻¹' closedBall x r)).toReal)) :=
      mul_le_mul_of_nonneg_left (hpoin.trans (mul_le_mul_of_nonneg_left hvar (by positivity)))
        (inv_nonneg.2 hm.le)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h0 : Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r, |g y|) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ ↦ (⨍ y in closedBall x r, |f y - f x|) + ‖c‖ * r)
        (𝓝[>] 0) (𝓝 0) := by
      have h4 : Tendsto (fun r : ℝ ↦ ‖c‖ * r) (𝓝[>] 0) (𝓝 0) := by
        have := ((continuous_const.mul continuous_id : Continuous fun r : ℝ ↦ ‖c‖ * r).tendsto' 0 0
          (by simp))
        exact this.mono_left nhdsWithin_le_nhds
      simpa using h1.add h4
    refine squeeze_zero' (Eventually.of_forall fun r ↦ by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (integral_nonneg fun y ↦ abs_nonneg _)) ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hcb : closedBall x r ⊆ Ω := (closedBall_subset_closedBall hr.2.le).trans hRΩ
    have hi := integrableOn_abs_sub hf0.locallyIntegrable (x := x) (f x) r
    have hconst : IntegrableOn (fun _ : E ↦ ‖c‖ * r) (closedBall x r) :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hgi : IntegrableOn (fun y ↦ |g y|) (closedBall x r) := hgloc.integrableOn_isCompact
      (isCompact_closedBall x r) |>.abs
    have e : ⨍ y in closedBall x r, |f y - f x| =
        ⨍ y in closedBall x r, |(Ω : Set E).indicator f y - f x| :=
      setAverage_congr_fun isClosed_closedBall.measurableSet
        (Eventually.of_forall fun y hy ↦ by rw [indicator_of_mem (hcb hy)])
    have hne : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr.1).ne'
    calc ⨍ y in closedBall x r, |g y|
        ≤ ⨍ y in closedBall x r, (|(Ω : Set E).indicator f y - f x| + ‖c‖ * r) := by
          rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hgi (hi.add hconst)
            isClosed_closedBall.measurableSet fun y hy ↦ ?_) (inv_nonneg.2 measureReal_nonneg)
          have hyr : ‖y - x‖ ≤ r := by simpa [dist_eq_norm] using hy
          have h5 : |c (y - x)| ≤ ‖c‖ * r :=
            (c.le_opNorm _).trans (mul_le_mul_of_nonneg_left hyr (norm_nonneg _))
          simp only [hg]
          calc |(Ω : Set E).indicator f y - (f x + c (y - x))|
              = |((Ω : Set E).indicator f y - f x) - c (y - x)| := by ring_nf
            _ ≤ |(Ω : Set E).indicator f y - f x| + |c (y - x)| := abs_sub _ _
            _ ≤ _ := by linarith
      _ = _ := by
          rw [setAverage_add' hi hconst, setAverage_const hne measure_closedBall_lt_top.ne, e]
  have := tendsto_setAverage_abs_div_of_poincare_closedBall hgloc hR ε hε hP h0
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  congr 1
  refine setAverage_congr_fun isClosed_closedBall.measurableSet (Eventually.of_forall fun y hy ↦ ?_)
  have hyΩ := hRΩ (closedBall_subset_closedBall hr.2.le hy)
  simp only [hg, indicator_of_mem hyΩ]
  ring_nf

end BV
