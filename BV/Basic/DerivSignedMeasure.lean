/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Basic.Density
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# The directional derivative of a BV function as a signed measure

For `f ∈ BV(Ω)` and `v ∈ E` we define `lineDerivMeasure Ω f v : SignedMeasure Ω`, the
distributional derivative `D_v f` as a finite signed measure on `Ω`, characterized by
$$ -∫ f \, ∂_v φ = ∫ φ \, d(D_v f) \qquad \text{for all } φ ∈ 𝓓(Ω). $$
Integration against the signed measure is expressed through its Jordan decomposition
`D_v f = (D_v f)⁺ - (D_v f)⁻`. If `f ∉ BV(Ω)`, we set `lineDerivMeasure Ω f v = 0`.

## Main declarations

* `lineDerivMeasure Ω f v`: the signed measure `D_v f`.
* `MemBV.lineDerivMeasure_eq`: any representation `∂_v f = μ - ν` by finite measures gives
  `D_v f = μ - ν` (uniqueness).
* `MemBV.lineDerivOp_ofFun_apply`: `∂_v f (φ) = ∫ φ d(D_v f)⁺ - ∫ φ d(D_v f)⁻`.
* `MemBV.lineDerivMeasure_eq_iff`: `D_v f = μ - ν` iff `∫ f ∂_v ψ = -(∫ ψ dμ - ∫ ψ dν)` for all
  test functions `ψ`.
-/

open MeasureTheory Distribution TopologicalSpace Set LineDeriv
open scoped Distributions ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] {Ω : Opens E}

namespace BV

/-- Two representations of the same functional on test functions by pairs of finite measures
give the same signed measure. -/
theorem _root_.MeasureTheory.Measure.toSignedMeasure_sub_eq_of_integral_testFunction_eq
    {μ ν μ' ν' : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ']
    [IsFiniteMeasure ν']
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, φ x ∂μ - ∫ x, φ x ∂ν = ∫ x, φ x ∂μ' - ∫ x, φ x ∂ν') :
    μ.toSignedMeasure - ν.toSignedMeasure = μ'.toSignedMeasure - ν'.toSignedMeasure := by
  have := Measure.add_eq_add_of_integral_testFunction_eq h
  rw [sub_eq_sub_iff_add_eq_add, ← Measure.toSignedMeasure_add, ← Measure.toSignedMeasure_add]
  simp_rw [this]

variable (Ω) in
/-- The distributional derivative `D_v f` of a BV function in direction `v`, as a finite signed
measure on `Ω`. It is `0` if `f ∉ BV(Ω)`. -/
def lineDerivMeasure (f : E → ℝ) (v : E) : SignedMeasure Ω := by
  classical
  exact if h : MemBV Ω f then
    have hspec := (h.exists_measures v).choose_spec.choose_spec
    have := hspec.1
    have := hspec.2.1
    (h.exists_measures v).choose.toSignedMeasure -
      (h.exists_measures v).choose_spec.choose.toSignedMeasure
  else 0

theorem lineDerivMeasure_of_not_memBV {f : E → ℝ} (hf : ¬ MemBV Ω f) (v : E) :
    lineDerivMeasure Ω f v = 0 := by
  simp [lineDerivMeasure, hf]

/-- **Uniqueness**: any representation of `∂_v f` as the difference of two finite measures
computes `D_v f`. -/
theorem MemBV.lineDerivMeasure_eq {f : E → ℝ} (hf : MemBV Ω f) (v : E) {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : 𝓓(Ω, ℝ), ∂_{v} (ofFun Ω f volume ⊤) φ = ∫ x, φ x ∂μ - ∫ x, φ x ∂ν) :
    lineDerivMeasure Ω f v = μ.toSignedMeasure - ν.toSignedMeasure := by
  have hspec := (hf.exists_measures v).choose_spec.choose_spec
  have := hspec.1
  have := hspec.2.1
  rw [lineDerivMeasure, dite_eq_left_of_eq_true (eq_true hf)]
  exact Measure.toSignedMeasure_sub_eq_of_integral_testFunction_eq fun φ ↦
    (hspec.2.2.2.2 φ).symm.trans (h φ)

/-- **Representation formula**: `∂_v f (φ) = -∫ f ∂_v φ = ∫ φ d(D_v f)⁺ - ∫ φ d(D_v f)⁻`. -/
theorem MemBV.lineDerivOp_ofFun_apply {f : E → ℝ} (hf : MemBV Ω f) (v : E) (φ : 𝓓(Ω, ℝ)) :
    ∂_{v} (ofFun Ω f volume ⊤) φ =
      ∫ x, φ x ∂(lineDerivMeasure Ω f v).toJordanDecomposition.posPart -
        ∫ x, φ x ∂(lineDerivMeasure Ω f v).toJordanDecomposition.negPart := by
  obtain ⟨μ, ν, hμ, hν, -, -, h⟩ := hf.exists_measures v
  set s := lineDerivMeasure Ω f v
  set j := s.toJordanDecomposition
  have hs : s = μ.toSignedMeasure - ν.toSignedMeasure := hf.lineDerivMeasure_eq v h
  have hj : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = s :=
    s.toSignedMeasure_toJordanDecomposition
  -- hence `μ + j⁻ = j⁺ + ν` as measures
  have hm : μ + j.negPart = j.posPart + ν := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add]
    rw [hs] at hj
    rw [← sub_eq_sub_iff_add_eq_add, hj]
  have hi (m : Measure Ω) [IsFiniteMeasure m] : Integrable (fun x : Ω ↦ φ x) m :=
    (TestFunction.toCc φ).continuous.integrable_of_hasCompactSupport
      (TestFunction.toCc φ).hasCompactSupport
  have := congrArg (fun m : Measure Ω ↦ ∫ x : Ω, φ x ∂m) hm
  rw [integral_add_measure (hi μ) (hi _), integral_add_measure (hi _) (hi ν)] at this
  rw [h φ]
  linarith

omit [FiniteDimensional ℝ E] in
/-- `∂_v f (φ) = -∫ f ∂_v φ`. -/
theorem lineDerivOp_ofFun_apply_eq {f : E → ℝ} (hf : LocallyIntegrableOn f Ω) (v : E)
    (φ : 𝓓(Ω, ℝ)) :
    ∂_{v} (ofFun Ω f volume ⊤) φ = -∫ x, f x * (∂_{v} φ) x := by
  rw [lineDerivOp_apply_apply, map_neg, ofFun_apply hf]
  simp only [smul_eq_mul, mul_comm]

/-- If `D_v f = μ - ν` for finite measures, then `∂_v f (φ) = ∫ φ dμ - ∫ φ dν`. -/
theorem MemBV.lineDerivOp_ofFun_eq_of_eq {f : E → ℝ} (hf : MemBV Ω f) (v : E)
    {μ' ν' : Measure Ω} [IsFiniteMeasure μ'] [IsFiniteMeasure ν']
    (hs : lineDerivMeasure Ω f v = μ'.toSignedMeasure - ν'.toSignedMeasure) (φ : 𝓓(Ω, ℝ)) :
    ∂_{v} (ofFun Ω f volume ⊤) φ = ∫ x, φ x ∂μ' - ∫ x, φ x ∂ν' := by
  rw [hf.lineDerivOp_ofFun_apply v]
  set s := lineDerivMeasure Ω f v
  set j := s.toJordanDecomposition
  have hj : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = s :=
    s.toSignedMeasure_toJordanDecomposition
  have hm : μ' + j.negPart = j.posPart + ν' := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add]
    rw [hs] at hj
    rw [← sub_eq_sub_iff_add_eq_add, hj]
  have hi (m : Measure Ω) [IsFiniteMeasure m] : Integrable (fun x : Ω ↦ φ x) m :=
    (TestFunction.toCc φ).continuous.integrable_of_hasCompactSupport
      (TestFunction.toCc φ).hasCompactSupport
  have := congrArg (fun m : Measure Ω ↦ ∫ x : Ω, φ x ∂m) hm
  rw [integral_add_measure (hi μ') (hi _), integral_add_measure (hi _) (hi ν')] at this
  linarith

/-- **Characterization of `D_v f`** by integration by parts: `D_v f = μ - ν` iff
`∫ f ∂_v ψ = -(∫ ψ dμ - ∫ ψ dν)` for all test functions `ψ`. -/
theorem MemBV.lineDerivMeasure_eq_iff {f : E → ℝ} (hf : MemBV Ω f) (v : E) (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    lineDerivMeasure Ω f v = μ.toSignedMeasure - ν.toSignedMeasure ↔
      ∀ ψ : 𝓓(Ω, ℝ), ∫ x, f x * lineDeriv ℝ ψ x v = -(∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν) := by
  have key (ψ : 𝓓(Ω, ℝ)) : ∂_{v} (ofFun Ω f volume ⊤) ψ = -∫ x, f x * lineDeriv ℝ ψ x v := by
    rw [lineDerivOp_ofFun_apply_eq hf.1.locallyIntegrableOn v ψ]
    simp only [TestFunction.lineDerivOp_apply_eq_lineDeriv]
  refine ⟨fun h ψ ↦ ?_, fun h ↦ hf.lineDerivMeasure_eq v fun ψ ↦ by rw [key, h, neg_neg]⟩
  rw [← hf.lineDerivOp_ofFun_eq_of_eq v h ψ, key, neg_neg]

end BV
