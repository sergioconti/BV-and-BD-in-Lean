/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Approx.Mollification

/-!
# Translation and mollification estimates, dual form

For `f` of bounded variation on `Ω` (extended by zero), and a test function `ψ` with `|ψ| ≤ 1`,
we show the dual forms of the `L¹` translation estimate and of the mollification estimate.
Combined with the `L¹` duality for test functions, this gives `‖f ⋆ ρ - f‖_{L¹(Ω')} ≤ r V(f, Ω)`.

## Main declarations

* `abs_integral_mul_sub_translate_le`:
  `|∫ f (ψ(· - t) - ψ)| ≤ ‖t‖ V(f, Ω)`.
* `abs_integral_mollifyFun_sub_mul_le`:
  `|∫ (f ⋆ ρ - f) ψ| ≤ ρ.rOut V(f, Ω)`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Function Filter Topology LineDeriv
open scoped Distributions ENNReal Convolution Pointwise

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] {Ω Ω' : Opens E}

open TestFunction

namespace BV

omit [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Translating a test function whose support stays inside `Ω` gives a test function on `Ω`. -/
theorem _root_.TestFunction.exists_translate (ψ : 𝓓(Ω', ℝ)) (v : E)
    (h : ∀ x ∈ tsupport ψ, x + v ∈ Ω) : ∃ φ : 𝓓(Ω, ℝ), ⇑φ = fun x ↦ ψ (x - v) := by
  have hcont : Continuous fun x : E ↦ x - v := continuous_sub_right v
  have hts : tsupport (fun x ↦ ψ (x - v)) ⊆ (fun x ↦ x - v) ⁻¹' tsupport ψ :=
    closure_minimal (fun x hx ↦ subset_closure hx) (isClosed_tsupport ψ |>.preimage hcont)
  refine ⟨⟨fun x ↦ ψ (x - v), ψ.contDiff.comp (contDiff_id.sub contDiff_const),
    ψ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight v), fun x hx ↦ ?_⟩, rfl⟩
  have := h _ (hts hx)
  simpa using this

omit [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem _root_.TestFunction.hasDerivAt_translate (ψ : 𝓓(Ω', ℝ)) (t x : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ψ (x - s • t)) (-(fderiv ℝ ψ (x - s • t) t)) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x - s • t) (-t) s := by
    simpa using ((hasDerivAt_id s).smul_const t).const_sub x
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ (x - s • t)) (x - s • t) :=
    ((ψ.contDiff.differentiable (by simp)) _).hasFDerivAt
  have := h2.comp_hasDerivAt s h1
  rw [ContinuousLinearMap.map_neg] at this
  exact this

omit [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem _root_.TestFunction.fderiv_translate (ψ : 𝓓(Ω', ℝ)) (v x : E) :
    fderiv ℝ (fun y ↦ ψ (y - v)) x = fderiv ℝ ψ (x - v) := by
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ (x - v)) (x - v) :=
    ((ψ.contDiff.differentiable (by simp)) _).hasFDerivAt
  have := h2.comp x ((hasFDerivAt_id x).sub_const v)
  change fderiv ℝ (ψ ∘ fun y ↦ y - v) x = _
  simpa using this.fderiv

variable [(volume : Measure E).IsAddHaarMeasure]

/-- **Dual form of the translation estimate**: for `ψ` a test function with `|ψ| ≤ 1`,
`|∫ f (ψ(· - t) - ψ)| ≤ ‖t‖ V(f, Ω)`, provided the segments `[x, x + t]` stay in `Ω` for
`x ∈ tsupport ψ`. Here `f` is extended by zero outside `Ω`. -/
theorem abs_integral_mul_sub_translate_le_of_segment {f : E → ℝ} (hf : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) (ψ : 𝓓(Ω', ℝ)) (hψ : ∀ x, |ψ x| ≤ 1) (t : E)
    (ht : ∀ x ∈ tsupport ψ, ∀ s ∈ Icc (0 : ℝ) 1, x + s • t ∈ Ω) :
    |∫ x, (Ω : Set E).indicator f x * (ψ (x - t) - ψ x)| ≤ ‖t‖ * (variation Ω f).toReal := by
  set f₀ := (Ω : Set E).indicator f with hf₀
  have hf1 : Integrable f₀ := (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf
  set D : E → ℝ → ℝ := fun x s ↦ -(fderiv ℝ ψ (x - s • t) t) with hD
  have hfd : Continuous (fderiv ℝ ψ) := ψ.contDiff.continuous_fderiv (by simp)
  have hDc : Continuous (uncurry D) := by
    have : Continuous fun p : E × ℝ ↦ fderiv ℝ ψ (p.1 - p.2 • t) :=
      hfd.comp (continuous_fst.sub (continuous_snd.smul continuous_const))
    exact (this.clm_apply continuous_const).neg
  obtain ⟨C, hC⟩ := (ψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hfd
  have hDb : ∀ p : E × ℝ, ‖uncurry D p‖ ≤ C * ‖t‖ := fun p ↦ by
    simp only [uncurry, hD, norm_neg]
    exact ((fderiv ℝ ψ (p.1 - p.2 • t)).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg t))
  have hFTC : ∀ x, ψ (x - t) - ψ x = ∫ s in Ioc (0 : ℝ) 1, D x s := fun x ↦ by
    have hcont : Continuous fun s : ℝ ↦ D x s := hDc.uncurry_left x
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ ψ (x - s • t))
      (f' := fun s ↦ D x s) (a := 0) (b := 1)
      (fun s _ ↦ TestFunction.hasDerivAt_translate ψ t x s) (hcont.intervalIntegrable 0 1)
    rw [← intervalIntegral.integral_of_le zero_le_one, this]
    simp
  have hint : Integrable (uncurry fun x s ↦ f₀ x * D x s)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have h := hf1.mul_prod (integrable_const (1 : ℝ) :
      Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)))
    have h2 := h.mul_bdd hDc.aestronglyMeasurable (Eventually.of_forall hDb)
    exact h2.congr (Eventually.of_forall fun p ↦ by simp [uncurry])
  have key : ∀ s ∈ Ioc (0 : ℝ) 1,
      |∫ x, f₀ x * D x s| ≤ ‖t‖ * (variation Ω f).toReal := by
    intro s hs
    have hs0 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1.le]; exact hs.2
    obtain ⟨φ, hφ⟩ := TestFunction.exists_translate (Ω := Ω) ψ (s • t) fun x hx ↦
      ht x hx s ⟨hs.1.le, hs.2⟩
    have h1 : ∀ x, f₀ x * D x s = -(f x * (∂_{t} φ) x) := fun x ↦ by
      by_cases hx : x ∈ (Ω : Set E)
      · rw [hf₀, indicator_of_mem hx, TestFunction.lineDerivOp_apply', hφ,
          TestFunction.fderiv_translate]
        simp [hD]
      · have h0 : (∂_{t} φ) x = 0 := (∂_{t} φ).zero_on_compl hx
        rw [h0, hf₀, indicator_of_notMem hx]
        simp
    simp only [h1, integral_neg, abs_neg]
    have := abs_integral_mul_lineDeriv_le hV φ t zero_le_one fun x ↦ by
      rw [hφ]; exact hψ _
    simpa using this
  calc |∫ x, f₀ x * (ψ (x - t) - ψ x)|
      = |∫ x, ∫ s in Ioc (0 : ℝ) 1, f₀ x * D x s| := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only
        rw [hFTC, integral_const_mul]
    _ = |∫ s in Ioc (0 : ℝ) 1, ∫ x, f₀ x * D x s| := by rw [integral_integral_swap hint]
    _ ≤ ‖t‖ * (variation Ω f).toReal * (volume.restrict (Ioc (0 : ℝ) 1)).real univ := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le_const ?_
        exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact key s hs)
    _ = ‖t‖ * (variation Ω f).toReal := by simp [Measure.real]

/-- **Dual form of the translation estimate** under the ball condition
`closedBall x ‖t‖ ⊆ Ω` for `x ∈ tsupport ψ`. -/
theorem abs_integral_mul_sub_translate_le {f : E → ℝ} (hf : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) (ψ : 𝓓(Ω', ℝ)) (hψ : ∀ x, |ψ x| ≤ 1) (t : E)
    (ht : ∀ x ∈ tsupport ψ, closedBall x ‖t‖ ⊆ Ω) :
    |∫ x, (Ω : Set E).indicator f x * (ψ (x - t) - ψ x)| ≤ ‖t‖ * (variation Ω f).toReal :=
  abs_integral_mul_sub_translate_le_of_segment hf hV ψ hψ t fun x hx s hs ↦ ht x hx (by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg t) hs.2)

/-- **Dual form of the mollification estimate**: if `closedBall x ρ.rOut ⊆ Ω` for `x ∈ Ω'`, then
`|∫ (f ⋆ ρ - f) ψ| ≤ ρ.rOut V(f, Ω)` for every test function `ψ ∈ 𝓓(Ω')` with `|ψ| ≤ 1`.
Here `f` is extended by zero outside `Ω`. -/
theorem abs_integral_mollifyFun_sub_mul_le {f : E → ℝ} (hf : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) (ρ : ContDiffBump (0 : E)) (h : ∀ x ∈ Ω', closedBall x ρ.rOut ⊆ Ω)
    (ψ : 𝓓(Ω', ℝ)) (hψ : ∀ x, |ψ x| ≤ 1) :
    |∫ x, (mollifyFun ρ volume ((Ω : Set E).indicator f) x - (Ω : Set E).indicator f x) * ψ x| ≤
      ρ.rOut * (variation Ω f).toReal := by
  set f₀ := (Ω : Set E).indicator f with hf₀
  have hf1 : Integrable f₀ := (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf
  set n : E → ℝ := ρ.normed volume with hn
  have hnint : Integrable n := ρ.integrable_normed
  have hψn : ∀ x, ‖ψ x‖ ≤ 1 := fun x ↦ by simpa using hψ x
  have hψc : Continuous ψ := ψ.continuous
  have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport ψ.hasCompactSupport
  -- the mollification of `ψ` as an integral of differences
  have hmol : ∀ x, mollifyFun ρ volume ψ x - ψ x = ∫ y, n y * (ψ (x - y) - ψ x) := fun x ↦ by
    have h1 : Integrable fun y ↦ n y * ψ (x - y) :=
      hnint.mul_bdd (hψc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ hψn _)
    have h2 : Integrable fun y ↦ n y * ψ x := hnint.mul_const _
    simp only [mul_sub]
    rw [integral_sub h1 h2, integral_mul_const, ρ.integral_normed, one_mul, mollifyFun_apply]
    simp [hn]
  -- the left-hand side as an iterated integral
  have hA : Integrable (mollifyFun ρ volume f₀) := integrable_mollifyFun volume ρ hf1
  have hlhs : ∫ x, (mollifyFun ρ volume f₀ x - f₀ x) * ψ x =
      ∫ x, f₀ x * (mollifyFun ρ volume ψ x - ψ x) := by
    have e1 : Integrable fun x ↦ mollifyFun ρ volume f₀ x * ψ x :=
      hA.mul_bdd hψc.aestronglyMeasurable (Eventually.of_forall hψn)
    have e2 : Integrable fun x ↦ f₀ x * ψ x :=
      hf1.mul_bdd hψc.aestronglyMeasurable (Eventually.of_forall hψn)
    have hψm : Continuous (mollifyFun ρ volume ψ) :=
      (mollifyFun_contDiff volume ρ ψ).continuous
    have e3 : Integrable fun x ↦ f₀ x * mollifyFun ρ volume ψ x :=
      hf1.mul_bdd hψm.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa using norm_mollifyFun_le volume ρ (r := 1) hψn x)
    simp only [sub_mul, mul_sub]
    rw [integral_sub e1 e2, integral_sub e3 e2,
      integral_mollifyFun_mul volume ρ hf1 hψc ψ.hasCompactSupport]
  rw [hlhs]
  simp only [hmol]
  have hint : Integrable (uncurry fun x y ↦ n y * (f₀ x * (ψ (x - y) - ψ x)))
      (volume.prod volume) := by
    have h1 := hf1.mul_prod hnint
    have hc : Continuous fun p : E × E ↦ ψ (p.1 - p.2) - ψ p.1 :=
      (hψc.comp (continuous_fst.sub continuous_snd)).sub (hψc.comp continuous_fst)
    have h2 := h1.mul_bdd (c := 2) hc.aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]
      calc |ψ (p.1 - p.2) - ψ p.1| ≤ |ψ (p.1 - p.2)| + |ψ p.1| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hψ _) (hψ _)
        _ = 2 := by norm_num)
    exact h2.congr (Eventually.of_forall fun p ↦ by simp [uncurry]; ring)
  calc |∫ x, f₀ x * ∫ y, n y * (ψ (x - y) - ψ x)|
      = |∫ x, ∫ y, n y * (f₀ x * (ψ (x - y) - ψ x))| := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only
        ring
    _ = |∫ y, ∫ x, n y * (f₀ x * (ψ (x - y) - ψ x))| := by rw [integral_integral_swap hint]
    _ ≤ ρ.rOut * (variation Ω f).toReal := by
        rw [← Real.norm_eq_abs]
        have hb : ∀ y, ‖∫ x, n y * (f₀ x * (ψ (x - y) - ψ x))‖ ≤
            n y * (ρ.rOut * (variation Ω f).toReal) := fun y ↦ by
          rw [integral_const_mul, norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed y)]
          by_cases hy : n y = 0
          · have hy' : ρ.normed volume y = 0 := hy
            simp [hy', hy]
          refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed y)
          have hyb : ‖y‖ < ρ.rOut := by
            have : y ∈ support n := hy
            rw [hn, ρ.support_normed_eq] at this
            simpa using this
          have := abs_integral_mul_sub_translate_le hf hV ψ hψ y fun x hx ↦
            (closedBall_subset_closedBall hyb.le).trans (h x (ψ.tsupport_subset hx))
          rw [Real.norm_eq_abs]
          refine this.trans ?_
          exact mul_le_mul_of_nonneg_right hyb.le ENNReal.toReal_nonneg
        calc ‖∫ y, ∫ x, n y * (f₀ x * (ψ (x - y) - ψ x))‖
            ≤ ∫ y, n y * (ρ.rOut * (variation Ω f).toReal) :=
              norm_integral_le_of_norm_le (hnint.mul_const _) (Eventually.of_forall hb)
          _ = ρ.rOut * (variation Ω f).toReal := by
              rw [integral_mul_const, ρ.integral_normed, one_mul]

end BV
