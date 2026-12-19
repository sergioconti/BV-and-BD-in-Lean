/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Basic.DerivSignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# The derivative of a BV function as a vector measure

We show that the directional derivatives `D_v f = lineDerivMeasure Ω f v` depend linearly on
`v`, and assemble them into a single vector measure with values in the dual space
`E →L[ℝ] ℝ`:
$$ Df(A)(v) = D_v f(A). $$
This is basis-free. Its total variation `|Df| = VectorMeasure.variation (Df)` is computed with
the dual norm on `E →L[ℝ] ℝ`. For `E` Euclidean this is the usual `|Df|`.

## Main declarations

* `lineDerivMeasure_add`, `lineDerivMeasure_smul`: linearity of `v ↦ D_v f`.
* `lineDerivMeasureₗ Ω f : E →ₗ[ℝ] SignedMeasure Ω`.
* `ContinuousLinearMap.hasSum_of_forall_hasSum_apply`: in finite dimensions, a series of linear
  forms converges if it converges pointwise.
* `derivMeasure Ω f : VectorMeasure Ω (E →L[ℝ] ℝ)`: the measure `Df`.
* `derivMeasure_apply_apply`: `Df(A)(v) = D_v f(A)`.
* `totalVariation Ω f : Measure Ω`: the total variation measure `|Df|`, a finite measure.
* `norm_derivMeasure_le`: `‖Df(A)‖ ≤ |Df|(A)`.
-/

open MeasureTheory Distribution TopologicalSpace Set LineDeriv
open scoped Distributions ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] {Ω : Opens E}

namespace BV

section Linearity

/-- Integrability of a test function against a finite measure on `Ω`. -/
theorem _root_.TestFunction.integrable_of_isFiniteMeasure (φ : 𝓓(Ω, ℝ)) (m : Measure Ω)
    [IsFiniteMeasure m] : Integrable (fun x : Ω ↦ φ x) m :=
  (TestFunction.toCc φ).continuous.integrable_of_hasCompactSupport
    (TestFunction.toCc φ).hasCompactSupport

theorem lineDerivMeasure_add (f : E → ℝ) (v w : E) :
    lineDerivMeasure Ω f (v + w) = lineDerivMeasure Ω f v + lineDerivMeasure Ω f w := by
  by_cases hf : MemBV Ω f
  · obtain ⟨μ₁, ν₁, _, _, -, -, h₁⟩ := hf.exists_measures v
    obtain ⟨μ₂, ν₂, _, _, -, -, h₂⟩ := hf.exists_measures w
    rw [hf.lineDerivMeasure_eq v h₁, hf.lineDerivMeasure_eq w h₂,
      hf.lineDerivMeasure_eq (v + w) (μ := μ₁ + μ₂) (ν := ν₁ + ν₂) fun φ ↦ ?_,
      Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    · abel
    · have hi := φ.integrable_of_isFiniteMeasure
      rw [lineDerivOp_left_add, add_apply, h₁, h₂,
        integral_add_measure (hi μ₁) (hi μ₂), integral_add_measure (hi ν₁) (hi ν₂)]
      ring
  · simp [lineDerivMeasure_of_not_memBV hf]

@[simp]
theorem lineDerivMeasure_zero (f : E → ℝ) : lineDerivMeasure Ω f 0 = 0 := by
  have := lineDerivMeasure_add (Ω := Ω) f 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem lineDerivMeasure_neg (f : E → ℝ) (v : E) :
    lineDerivMeasure Ω f (-v) = -lineDerivMeasure Ω f v := by
  have := lineDerivMeasure_add (Ω := Ω) f v (-v)
  rw [add_neg_cancel, lineDerivMeasure_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem lineDerivMeasure_smul_of_nonneg (f : E → ℝ) {c : ℝ} (hc : 0 ≤ c) (v : E) :
    lineDerivMeasure Ω f (c • v) = c • lineDerivMeasure Ω f v := by
  by_cases hf : MemBV Ω f
  · obtain ⟨μ, ν, _, _, -, -, h⟩ := hf.exists_measures v
    rw [hf.lineDerivMeasure_eq v h,
      hf.lineDerivMeasure_eq (c • v) (μ := c.toNNReal • μ) (ν := c.toNNReal • ν) fun φ ↦ ?_,
      Measure.toSignedMeasure_smul, Measure.toSignedMeasure_smul, NNReal.smul_def,
      NNReal.smul_def, Real.coe_toNNReal c hc, smul_sub]
    rw [lineDerivOp_left_smul, smul_apply, h, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal c hc,
      smul_sub]
  · simp [lineDerivMeasure_of_not_memBV hf]

theorem lineDerivMeasure_smul (f : E → ℝ) (c : ℝ) (v : E) :
    lineDerivMeasure Ω f (c • v) = c • lineDerivMeasure Ω f v := by
  rcases le_total 0 c with hc | hc
  · exact lineDerivMeasure_smul_of_nonneg f hc v
  · have := lineDerivMeasure_smul_of_nonneg (Ω := Ω) f (neg_nonneg.2 hc) v
    rw [neg_smul, lineDerivMeasure_neg] at this
    have h2 : (-c) • lineDerivMeasure Ω f v = -(c • lineDerivMeasure Ω f v) := by
      ext A hA; simp
    rw [h2, neg_inj] at this
    exact this

variable (Ω) in
/-- The directional derivative `v ↦ D_v f`, as a linear map with values in signed measures. -/
def lineDerivMeasureₗ (f : E → ℝ) : E →ₗ[ℝ] SignedMeasure Ω where
  toFun := lineDerivMeasure Ω f
  map_add' := lineDerivMeasure_add f
  map_smul' := lineDerivMeasure_smul f

@[simp]
theorem lineDerivMeasureₗ_apply (f : E → ℝ) (v : E) :
    lineDerivMeasureₗ Ω f v = lineDerivMeasure Ω f v := rfl

end Linearity

section HasSum

omit [MeasureSpace E] [BorelSpace E] in
/-- Expansion of a linear form in the dual basis of `Module.finBasis ℝ E`. -/
theorem _root_.ContinuousLinearMap.eq_sum_finBasis (T : E →L[ℝ] ℝ) :
    T = ∑ i, T (Module.finBasis ℝ E i) •
      LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i) := by
  ext v
  set b := Module.finBasis ℝ E
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, smul_eq_mul]
  calc T v = T (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
    _ = ∑ i, T (b i) * b.repr v i := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

omit [MeasureSpace E] [BorelSpace E] in
/-- The dual norm of a linear form is controlled by its values on a basis. -/
theorem _root_.ContinuousLinearMap.enorm_le_sum_finBasis (T : E →L[ℝ] ℝ) :
    ‖T‖ₑ ≤ ∑ i, ‖LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)‖ₑ *
      ‖T (Module.finBasis ℝ E i)‖ₑ := by
  conv_lhs => rw [T.eq_sum_finBasis]
  refine (eNorm_sum_le Finset.univ fun i ↦ T (Module.finBasis ℝ E i) •
    LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [eNorm_smul, mul_comm]

omit [MeasureSpace E] [BorelSpace E] in
/-- In finite dimensions, a series of continuous linear forms converges (in operator norm) as
soon as it converges at every vector. -/
theorem _root_.ContinuousLinearMap.hasSum_of_forall_hasSum_apply {ι : Type*}
    {L : ι → E →L[ℝ] ℝ} {S : E →L[ℝ] ℝ} (h : ∀ v, HasSum (fun n ↦ L n v) (S v)) :
    HasSum L S := by
  let b := Module.finBasis ℝ E
  let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap
    (b.coord i)
  let Ψ : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (c i)
  have hΨ (T : E →L[ℝ] ℝ) : Ψ (fun i ↦ T (b i)) = T := by
    ext v
    simp only [Ψ, c, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, smul_eq_mul]
    calc ∑ i, T (b i) * b.repr v i = T (∑ i, b.repr v i • b i) := by
          simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = T v := by rw [b.sum_repr]
  have := (Pi.hasSum.2 fun i ↦ h (b i)).mapL Ψ
  simpa only [hΨ] using this

end HasSum

section VectorMeasure

variable (Ω) in
/-- The value `A ↦ (v ↦ D_v f(A))` of the vector measure `Df` on a set, as a linear form. -/
def derivMeasureAux (f : E → ℝ) (A : Set Ω) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun v := lineDerivMeasure Ω f v A
      map_add' v w := by rw [lineDerivMeasure_add, add_apply]
      map_smul' c v := by rw [lineDerivMeasure_smul, smul_apply]; rfl }

variable (Ω) in
/-- **The derivative `Df` of a BV function**, as a vector measure on `Ω` with values in the
dual space `E →L[ℝ] ℝ`: `Df(A)(v) = D_v f(A)`. It is `0` if `f ∉ BV(Ω)`. -/
def derivMeasure (f : E → ℝ) : VectorMeasure Ω (E →L[ℝ] ℝ) where
  measureOf' := derivMeasureAux Ω f
  empty' := by ext v; simp [derivMeasureAux]
  not_measurable' A hA := by
    ext v
    simp [derivMeasureAux, VectorMeasure.not_measurable _ hA]
  m_iUnion' A hA hd := ContinuousLinearMap.hasSum_of_forall_hasSum_apply fun v ↦ by
    simpa [derivMeasureAux] using (lineDerivMeasure Ω f v).m_iUnion hA hd

@[simp]
theorem derivMeasure_apply_apply (f : E → ℝ) (A : Set Ω) (v : E) :
    derivMeasure Ω f A v = lineDerivMeasure Ω f v A := rfl

theorem derivMeasure_of_not_memBV {f : E → ℝ} (hf : ¬ MemBV Ω f) : derivMeasure Ω f = 0 := by
  ext A - v
  simp [lineDerivMeasure_of_not_memBV hf]

variable (Ω) in
/-- The total variation measure `|Df|` of a BV function, computed with the dual norm on
`E →L[ℝ] ℝ`. -/
def totalVariation (f : E → ℝ) : Measure Ω :=
  (derivMeasure Ω f).variation (V := E →L[ℝ] ℝ)

/-- The total variation `|Df|` is dominated by the total variations of the directional
derivatives along a basis. -/
theorem totalVariation_le (f : E → ℝ) :
    totalVariation Ω f ≤ ∑ i, ‖LinearMap.toContinuousLinearMap
      ((Module.finBasis ℝ E).coord i)‖ₑ •
        (lineDerivMeasure Ω f (Module.finBasis ℝ E i)).totalVariation := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le (V := E →L[ℝ] ℝ) fun A _ ↦ ?_
  refine (ContinuousLinearMap.enorm_le_sum_finBasis _).trans ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, derivMeasure_apply_apply]
  gcongr
  exact SignedMeasure.eNorm_le_totalVariation _ _

/-- `|Df|` is a finite measure. -/
instance (f : E → ℝ) : IsFiniteMeasure (totalVariation Ω f) := by
  have : IsFiniteMeasure (∑ i, ‖LinearMap.toContinuousLinearMap
      ((Module.finBasis ℝ E).coord i)‖ₑ •
        (lineDerivMeasure Ω f (Module.finBasis ℝ E i)).totalVariation) := by
    refine ⟨?_⟩
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine ENNReal.sum_lt_top.2 fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top eNorm_lt_top (measure_lt_top _ _)
  exact isFiniteMeasure_of_le _ (totalVariation_le f)

/-- `‖Df(A)‖ ≤ |Df|(A)`. -/
theorem norm_derivMeasure_le (f : E → ℝ) (A : Set Ω) :
    ‖derivMeasure Ω f A‖ ≤ (totalVariation Ω f).real A :=
  VectorMeasure.norm_measure_le_variation (V := E →L[ℝ] ℝ) (μ := derivMeasure Ω f)
    (measure_ne_top (totalVariation Ω f) A)

end VectorMeasure

end BV
