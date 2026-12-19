/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Weak derivatives of locally integrable functions

Let `E` be a finite-dimensional real normed space with a Haar measure `volume`, and `Ω` an open
subset of `E`. We build on Mathlib's theory of distributions `𝓓'(Ω, F)`: a locally integrable
function `f : E → F` defines the distribution `Distribution.ofFun Ω f volume ⊤`, and Mathlib
already provides the distributional line derivative `∂_{v} T`.

We say that `g` is a *weak derivative* of `f` in direction `v` on `Ω` if both are locally
integrable on `Ω` and `∂_{v} (ofFun f) = ofFun g`, i.e.
`∫ ∂_v φ • f = - ∫ φ • g` for all test functions `φ ∈ 𝓓(Ω, ℝ)`.

## Main declarations

* `HasWeakLineDeriv Ω f v g`: `g` is a weak derivative of `f` in direction `v` on `Ω`.
* `hasWeakLineDeriv_iff`: characterization by integration against test functions.
* `HasWeakLineDeriv.ae_eq`: weak derivatives are unique up to a.e. equality on `Ω`.
* `ContDiffOn.hasWeakLineDeriv`: a `C¹` function on `Ω` has its classical directional
  derivative as weak derivative.
-/

open MeasureTheory Distribution TopologicalSpace LineDeriv
open scoped Distributions

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace TestFunction


/-- Pointwise formula for the line derivative of a smooth test function. -/
theorem lineDerivOp_apply' (φ : 𝓓(Ω, F)) (v x : E) :
    (∂_{v} φ) x = fderiv ℝ φ x v := by
  rw [lineDerivOp_eq_lineDerivCLM ℝ, lineDerivCLM_eq_fderivCLM,
    fderivCLM_apply_of_le _ (by simp)]

/-- For a test function, `∂_v φ` is the line derivative `lineDeriv ℝ φ x v`. -/
theorem lineDerivOp_apply_eq_lineDeriv (φ : 𝓓(Ω, F)) (v x : E) :
    (∂_{v} φ) x = lineDeriv ℝ φ x v := by
  rw [lineDerivOp_apply', ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]

end TestFunction

namespace BV

variable [MeasureSpace E] [BorelSpace E]

variable (Ω) in
/-- `HasWeakLineDeriv Ω f v g` means that the locally integrable function `g` is the weak
(distributional) derivative of the locally integrable function `f` in direction `v` on the open
set `Ω`. -/
def HasWeakLineDeriv (f : E → F) (v : E) (g : E → F) : Prop :=
  LocallyIntegrableOn f Ω ∧ LocallyIntegrableOn g Ω ∧
    ∂_{v} (ofFun Ω f volume ⊤) = ofFun Ω g volume ⊤

namespace HasWeakLineDeriv

variable {f g g' : E → F} {v : E}

theorem locallyIntegrableOn (h : HasWeakLineDeriv Ω f v g) : LocallyIntegrableOn f Ω :=
  h.1

theorem locallyIntegrableOn_deriv (h : HasWeakLineDeriv Ω f v g) : LocallyIntegrableOn g Ω :=
  h.2.1

theorem eq_ofFun (h : HasWeakLineDeriv Ω f v g) :
    ∂_{v} (ofFun Ω f volume ⊤) = ofFun Ω g volume ⊤ :=
  h.2.2

end HasWeakLineDeriv

/-- Characterization of weak derivatives by integration against test functions:
`∫ ∂_v φ • f = - ∫ φ • g` for all `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem hasWeakLineDeriv_iff {f g : E → F} {v : E} :
    HasWeakLineDeriv Ω f v g ↔ LocallyIntegrableOn f Ω ∧ LocallyIntegrableOn g Ω ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x, (∂_{v} φ) x • f x = - ∫ x, φ x • g x := by
  refine and_congr_right fun hf ↦ and_congr_right fun hg ↦ ?_
  have key (φ : 𝓓(Ω, ℝ)) : ∂_{v} (ofFun Ω f volume ⊤) φ = - ∫ x, (∂_{v} φ) x • f x := by
    rw [lineDerivOp_apply_apply, map_neg, ofFun_apply hf]
  constructor
  · intro h φ
    have := congrArg (fun T : 𝓓'(Ω, F) ↦ T φ) h
    simp only [key, ofFun_apply hg] at this
    rw [← this, neg_neg]
  · intro h
    ext φ
    rw [key, ofFun_apply hg, h, neg_neg]

namespace HasWeakLineDeriv

variable {f f₁ f₂ g g₁ g₂ : E → F} {v : E}

/-- Weak derivatives are unique up to a.e. equality on `Ω`. -/
theorem ae_eq [FiniteDimensional ℝ E] [CompleteSpace F] (h₁ : HasWeakLineDeriv Ω f v g₁)
    (h₂ : HasWeakLineDeriv Ω f v g₂) : g₁ =ᵐ[volume.restrict Ω] g₂ :=
  ofFun_injective h₁.locallyIntegrableOn_deriv h₂.locallyIntegrableOn_deriv
    (h₁.eq_ofFun.symm.trans h₂.eq_ofFun)

theorem add (h₁ : HasWeakLineDeriv Ω f₁ v g₁) (h₂ : HasWeakLineDeriv Ω f₂ v g₂) :
    HasWeakLineDeriv Ω (f₁ + f₂) v (g₁ + g₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, ?_⟩
  rw [ofFun_add h₁.1 h₂.1, ofFun_add h₁.2.1 h₂.2.1, lineDerivOp_add, h₁.eq_ofFun, h₂.eq_ofFun]

theorem neg (h : HasWeakLineDeriv Ω f v g) : HasWeakLineDeriv Ω (-f) v (-g) :=
  ⟨h.1.neg, h.2.1.neg, by rw [ofFun_neg, ofFun_neg, lineDerivOp_neg, h.eq_ofFun]⟩

theorem const_smul (c : ℝ) (h : HasWeakLineDeriv Ω f v g) :
    HasWeakLineDeriv Ω (c • f) v (c • g) :=
  ⟨h.1.smul c, h.2.1.smul c, by rw [ofFun_smul, ofFun_smul, lineDerivOp_smul, h.eq_ofFun]⟩

theorem sub (h₁ : HasWeakLineDeriv Ω f₁ v g₁) (h₂ : HasWeakLineDeriv Ω f₂ v g₂) :
    HasWeakLineDeriv Ω (f₁ - f₂) v (g₁ - g₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Restriction to a smaller open set. -/
theorem mono {Ω' : Opens E} (hΩ : Ω' ≤ Ω) (h : HasWeakLineDeriv Ω f v g) :
    HasWeakLineDeriv Ω' f v g := by
  obtain ⟨h1, h2, h3⟩ := hasWeakLineDeriv_iff.1 h
  refine hasWeakLineDeriv_iff.2 ⟨h1.mono_set hΩ, h2.mono_set hΩ, fun φ ↦ ?_⟩
  let φ' : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩
  have h4 := h3 φ'
  simp only [TestFunction.lineDerivOp_apply'] at h4 ⊢
  exact h4

/-- Weak derivatives may be modified on null sets. -/
theorem congr_ae {f' g' : E → F} (h : HasWeakLineDeriv Ω f v g)
    (hf : f =ᵐ[volume.restrict Ω] f') (hg : g =ᵐ[volume.restrict Ω] g') :
    HasWeakLineDeriv Ω f' v g' :=
  ⟨h.1.congr hf, h.2.1.congr hg, by rw [← ofFun_congr_ae hf, ← ofFun_congr_ae hg, h.eq_ofFun]⟩

end HasWeakLineDeriv

/-- A function which is `C¹` on `Ω` has its classical directional derivative as weak
derivative on `Ω`. -/
theorem _root_.ContDiffOn.hasWeakLineDeriv [FiniteDimensional ℝ E]
    [(volume : Measure E).IsAddHaarMeasure] {f : E → F} (hf : ContDiffOn ℝ 1 f Ω) (v : E) :
    HasWeakLineDeriv Ω f v (fun x ↦ fderiv ℝ f x v) := by
  have hf_li : LocallyIntegrableOn f Ω :=
    hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hf'_cont : ContinuousOn (fun x ↦ fderiv ℝ f x v) Ω :=
    ((hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const)
  have hf'_li : LocallyIntegrableOn (fun x ↦ fderiv ℝ f x v) Ω :=
    hf'_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  refine hasWeakLineDeriv_iff.2 ⟨hf_li, hf'_li, fun φ ↦ ?_⟩
  simp only [TestFunction.lineDerivOp_apply']
  have hφ_diff : Differentiable ℝ φ :=
    φ.contDiff.differentiable (by simp)
  rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := (φ : E → ℝ)) (g := f),
    neg_neg]
  · have := (∂_{v} φ).integrable_smul hf_li
    simpa [TestFunction.lineDerivOp_apply'] using this
  · exact φ.integrable_smul hf'_li
  · exact φ.integrable_smul hf_li
  · exact fun x _ ↦ hφ_diff x
  · intro x hx
    exact (hf.differentiableOn one_ne_zero).differentiableAt
      (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))

end BV
