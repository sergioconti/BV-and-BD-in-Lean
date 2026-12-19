/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Decomposition.LebesgueDecomposition
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Polar decomposition of the derivative measure

For `f ∈ BV(Ω)`: `Df = ν |Df|` with `ν : Ω → E*` measurable and `‖ν‖ = 1` `|Df|`-a.e.
(`‖·‖` the dual norm). The density is assembled from the Radon–Nikodym derivatives of the
components `D_{e_i} f` with respect to `|Df|` (using `|D_v f| ≤ ‖v‖ |Df|`); `‖ν‖ = 1` follows
from `|Df|(A) = ∫_A ‖ν‖ d|Df|` (`Measure.variation_withDensityᵥ`-type lemma in Mathlib) and
`‖ν‖ ≤ 1` from the same inequality tested on a countable dense set of directions.

## Main declarations

* `MemBV.exists_polar`: `Df = ν |Df|` with `‖ν‖ = 1` `|Df|`-a.e.
* `polarDensity Ω f`: the density `ν`; `MemBV.polarDensity_spec`: its properties.
* `MemBV.polar_unique`: uniqueness of the polar decomposition.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem lineDerivMeasure_absolutelyContinuous (f : E → ℝ) (v : E) :
    lineDerivMeasure Ω f v ≪ᵥ (totalVariation Ω f).toENNRealVectorMeasure := by
  intro A hA
  by_cases hm : MeasurableSet A
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hm] at hA
    have h1 := norm_derivMeasure_le (Ω := Ω) f A
    have h2 : (totalVariation Ω f).real A = 0 := by simp [measureReal_def, hA]
    rw [h2] at h1
    have h3 : derivMeasure Ω f A = 0 := norm_le_zero_iff.1 h1
    rw [← derivMeasure_apply_apply, h3]; rfl
  · exact VectorMeasure.not_measurable _ hm

/-- **Polar decomposition**: `Df = ν |Df|` with `‖ν‖ = 1` `|Df|`-a.e. -/
theorem MemBV.exists_polar {f : E → ℝ} (_hf : MemBV Ω f) :
    ∃ ν : Ω → (E →L[ℝ] ℝ), Measurable ν ∧ (∀ᵐ x ∂(totalVariation Ω f), ‖ν x‖ = 1) ∧
      ∀ (v : E) {A : Set Ω}, MeasurableSet A →
        lineDerivMeasure Ω f v A = ∫ x in A, ν x v ∂(totalVariation Ω f) := by
  set μ := totalVariation Ω f with hμ
  set g : Fin (Module.finrank ℝ E) → Ω → ℝ := fun i ↦
    (lineDerivMeasure Ω f (Module.finBasis ℝ E i)).rnDeriv μ with hg
  set ν : Ω → (E →L[ℝ] ℝ) := fun x ↦ ∑ i, g i x • coordCLM i with hν
  have hgm : ∀ i, Measurable (g i) := fun i ↦ SignedMeasure.measurable_rnDeriv _ _
  have hgi : ∀ i, Integrable (g i) μ := fun i ↦ SignedMeasure.integrable_rnDeriv _ _
  have hνm : Measurable ν := by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact (hgm i).smul_const _
  have hνi : Integrable ν μ := by
    let Φ : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      ∑ i, (ContinuousLinearMap.proj i).smulRight (coordCLM i)
    have hG : Integrable (fun x : Ω ↦ fun i ↦ g i x) μ := integrable_pi_iff.2 hgi
    refine (Φ.integrable_comp hG).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Φ, hν]
  -- the basis directions
  have hbasis : ∀ (j) {A : Set Ω}, MeasurableSet A →
      lineDerivMeasure Ω f (Module.finBasis ℝ E j) A =
        ∫ x in A, ν x (Module.finBasis ℝ E j) ∂μ := by
    intro j A hA
    have h := congrArg (fun m : SignedMeasure Ω ↦ m A)
      (SignedMeasure.withDensityᵥ_rnDeriv_eq (lineDerivMeasure Ω f (Module.finBasis ℝ E j)) μ
        (lineDerivMeasure_absolutelyContinuous f _))
    rw [← h, withDensityᵥ_apply (hgi j) hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [hν, hg, Finsupp.single_apply]
  have hint : ∀ v : E, ∀ A : Set Ω, ∫ x in A, ν x v ∂μ = (∫ x in A, ν x ∂μ) v := fun v A ↦
    (ContinuousLinearMap.integral_apply hνi.integrableOn v).symm
  have hlin : ∀ (v : E) {A : Set Ω}, MeasurableSet A →
      lineDerivMeasure Ω f v A = ∫ x in A, ν x v ∂μ := by
    intro v A hA
    rw [hint]
    have hv : lineDerivMeasure Ω f v = ∑ i, (Module.finBasis ℝ E).repr v i •
        lineDerivMeasure Ω f (Module.finBasis ℝ E i) := by
      conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr v]
      have := map_sum (lineDerivMeasureₗ Ω f)
        (fun i ↦ (Module.finBasis ℝ E).repr v i • Module.finBasis ℝ E i) Finset.univ
      simpa only [map_smul, lineDerivMeasureₗ_apply] using this
    have hb : ∀ i, lineDerivMeasure Ω f (Module.finBasis ℝ E i) A =
        (∫ x in A, ν x ∂μ) (Module.finBasis ℝ E i) := fun i ↦ by rw [hbasis i hA, hint]
    rw [hv]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      hb, smul_eq_mul]
    generalize (∫ x in A, ν x ∂μ) = T
    conv_rhs => rw [← (Module.finBasis ℝ E).sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hDf : derivMeasure Ω f = μ.withDensityᵥ ν := by
    refine VectorMeasure.ext fun A hA ↦ ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [derivMeasure_apply_apply, hlin v hA, withDensityᵥ_apply hνi hA,
      ContinuousLinearMap.integral_apply hνi.integrableOn v]
  have hvar : μ = μ.withDensity (fun x ↦ ‖ν x‖ₑ) := by
    conv_lhs => rw [hμ, totalVariation, hDf, Measure.variation_withDensityᵥ hνi]
  have hae : (fun x ↦ ‖ν x‖ₑ) =ᵐ[μ] fun _ ↦ 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (μ := μ) ?_ ?_ fun A hA _ ↦ ?_
    · exact hνm.eNorm.aemeasurable
    · exact aemeasurable_const
    · rw [← withDensity_apply _ hA, ← hvar]; simp
  refine ⟨ν, hνm, ?_, hlin⟩
  filter_upwards [hae] with x hx
  simpa [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_inj, NNReal.eq_iff] using hx

variable (Ω) in
/-- The unit normal density `ν` of `Df` (junk if `f ∉ BV`). -/
def polarDensity (f : E → ℝ) : Ω → (E →L[ℝ] ℝ) :=
  open Classical in if h : MemBV Ω f then h.exists_polar.choose else 0

theorem MemBV.polarDensity_spec {f : E → ℝ} (hf : MemBV Ω f) :
    Measurable (polarDensity Ω f) ∧ (∀ᵐ x ∂(totalVariation Ω f), ‖polarDensity Ω f x‖ = 1) ∧
      ∀ (v : E) {A : Set Ω}, MeasurableSet A →
        lineDerivMeasure Ω f v A = ∫ x in A, polarDensity Ω f x v ∂(totalVariation Ω f) := by
  have h := hf.exists_polar.choose_spec
  simpa only [polarDensity, dite_eq_left hf] using h

/-! ### Uniqueness of the polar decomposition -/

/-- If `D_v u = η v μ` for all directions `v`, then `|Du| = ‖η‖ μ`. -/
theorem totalVariation_eq_withDensity {u : E → ℝ} {μ : Measure Ω} {η : Ω → (E →L[ℝ] ℝ)}
    (hη : Integrable η μ)
    (h : ∀ (v : E) {A : Set Ω}, MeasurableSet A →
      lineDerivMeasure Ω u v A = ∫ x in A, η x v ∂μ) :
    totalVariation Ω u = μ.withDensity fun x ↦ ‖η x‖ₑ := by
  have hDu : derivMeasure Ω u = μ.withDensityᵥ η := by
    refine VectorMeasure.ext fun A hA ↦ ContinuousLinearMap.ext fun v ↦ ?_
    rw [derivMeasure_apply_apply, h v hA, withDensityᵥ_apply hη hA,
      ContinuousLinearMap.integral_apply hη.integrableOn v]
  rw [totalVariation, hDu, Measure.variation_withDensityᵥ hη]

/-- **Uniqueness of the polar decomposition**: if `D_v u = q ν v μ` for all `v` with `q ≥ 0` and
`‖ν‖ = 1` `μ`-a.e., then `|Du| = q μ` and `ν` is the polar density of `Du`. -/
theorem MemBV.polar_unique {u : E → ℝ} (hu : MemBV Ω u) {μ : Measure Ω}
    {ν : Ω → (E →L[ℝ] ℝ)} (hν : Measurable ν) (hν1 : ∀ᵐ x ∂μ, ‖ν x‖ = 1) {q : Ω → ℝ≥0}
    (hq : Measurable q) (hqi : Integrable (fun x ↦ (q x : ℝ)) μ)
    (h : ∀ (v : E) {A : Set Ω}, MeasurableSet A →
      lineDerivMeasure Ω u v A = ∫ x in A, q x * ν x v ∂μ) :
    totalVariation Ω u = μ.withDensity (fun x ↦ (q x : ℝ≥0∞)) ∧
      polarDensity Ω u =ᵐ[totalVariation Ω u] ν := by
  have hηi : Integrable (fun x ↦ (q x : ℝ) • ν x) μ := by
    refine hqi.norm.mono' (hq.coe_nnreal_real.smul hν).aestronglyMeasurable ?_
    filter_upwards [hν1] with x hx
    rw [norm_smul, hx, mul_one]
  have h1 : totalVariation Ω u = μ.withDensity (fun x ↦ (q x : ℝ≥0∞)) := by
    rw [totalVariation_eq_withDensity hηi fun v A hA ↦ by simpa using h v hA]
    refine withDensity_congr_ae ?_
    filter_upwards [hν1] with x hx
    rw [← ofReal_norm, norm_smul, hx, mul_one, NNReal.norm_eq, ENNReal.ofReal_coe_nnreal]
  refine ⟨h1, ?_⟩
  have hac : totalVariation Ω u ≪ μ := h1 ▸ withDensity_absolutelyContinuous _ _
  have hb : ∀ {ξ : Ω → (E →L[ℝ] ℝ)}, Measurable ξ → (∀ᵐ x ∂(totalVariation Ω u), ‖ξ x‖ = 1) →
      Integrable ξ (totalVariation Ω u) := fun {ξ} hξ h1 ↦
    Integrable.mono' (integrable_const 1) hξ.aestronglyMeasurable (h1.mono fun x hx ↦ hx.le)
  have hi₁ := hb hu.polarDensity_spec.1 hu.polarDensity_spec.2.1
  have hi₂ := hb hν (hac.ae_le hν1)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi₁ hi₂ fun A hA _ ↦ ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.integral_apply hi₁.integrableOn v,
    ContinuousLinearMap.integral_apply hi₂.integrableOn v, ← hu.polarDensity_spec.2.2 v hA, h v hA,
    h1, setIntegral_withDensity_eq_setIntegral_smul hq _ hA]
  rfl

end BV
