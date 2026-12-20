/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Main
import BD.Main
import Showcase.Statements

/-!
# Showcase: the plain definitions agree with the library's

The definitions of `Showcase/Statements.lean` are compared with those of the libraries `BV` (for an
open set `Ω ⊆ ℝⁿ` regarded as `⟨Ω, hΩ⟩ : Opens ℝⁿ`) and `BD`.

## Main declarations

* `Showcase.isTestField_iff`, `Showcase.divergence_eq`: test fields are the library's
  `𝓓(Ω, ℝⁿ)`, and the divergence is `TestFunction.divCLM`.
* `Showcase.totalVariation_eq_variation`, `Showcase.isBV_iff`, `Showcase.perimeter_eq`.
* `Showcase.addHaarScalarFactor_volume_hausdorffMeasure`: the factor defining `μHE[d]` is
  `ω_d / 2^d`.
* `Showcase.euclideanHausdorffMeasure_eq`: Mathlib's `μHE[d]` is the normalized Hausdorff measure
  `𝓗[d] = (ω_d / 2^d) μH[d]` of the library.
* `Showcase.exists_isDerivMeasure`: for `f ∈ BV(Ω)`, `Df = ν |Df|` in the sense of
  `Showcase.IsDerivMeasure`, with `|Df|` the library's `varPush`.
* `Showcase.IsStrainMeasure.isStrain`, `Showcase.upperDensitySet_eq`, `Showcase.isJumpVec_iff`,
  `Showcase.inter_jumpSetVec_eq`, `Showcase.symProd_eq`: comparison with `BD.IsStrain`,
  `BD.densitySet`, `BD.MeanLimit`, `BD.jumpSetL1`, `BD.symProd`.
* `Showcase.euclideanHausdorffMeasure_eq_zero_iff`: null sets of `μHE[n - 1]` on `ℝⁿ`.
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal Distributions

noncomputable section

namespace Showcase

variable {n : ℕ}

/-- The test fields on `Ω` are the library's vector-valued test functions `𝓓(Ω, ℝⁿ)`. -/
theorem isTestField_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsTestField Ω φ ↔
      ∃ ψ : 𝓓((⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin n))), EuclideanSpace ℝ (Fin n)),
        ⇑ψ = φ := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨φ, h1, h2, h3⟩, rfl⟩, ?_⟩
  rintro ⟨ψ, rfl⟩
  exact ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩

/-- The divergence of a test field is the library's `divCLM`. -/
theorem divergence_eq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin n))) :
    divergence ψ = ⇑(TestFunction.divCLM ψ) := by
  classical
  ext x
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [TestFunction.divCLM_apply, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, divergence]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp [b]

/-- The total variation `V(f, Ω)` is the library's `variation`. -/
theorem totalVariation_eq_variation {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    totalVariation Ω f = BV.variation ⟨Ω, hΩ⟩ f := by
  refine le_antisymm (iSup₂_le fun φ ⟨hφ, h1⟩ ↦ ?_) (iSup₂_le fun ψ h1 ↦ ?_)
  · obtain ⟨ψ, rfl⟩ := (isTestField_iff hΩ φ).1 hφ
    rw [divergence_eq]
    exact BV.le_variation ψ h1
  · rw [← divergence_eq]
    exact le_iSup₂_of_le (f := fun φ (_ : IsTestField Ω φ ∧ ∀ x, ‖φ x‖ ≤ 1) ↦
      ENNReal.ofReal (∫ x, f x * divergence φ x)) (⇑ψ)
      ⟨(isTestField_iff hΩ _).2 ⟨ψ, rfl⟩, h1⟩ le_rfl

/-- `f ∈ BV(Ω)` in the sense of `Showcase.IsBV` iff `BV.MemBV`. -/
theorem isBV_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBV Ω f ↔ BV.MemBV ⟨Ω, hΩ⟩ f := by
  rw [IsBV, totalVariation_eq_variation hΩ]
  rfl

/-- The perimeter `P(E, Ω)` is the library's `perimeter`. -/
theorem perimeter_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    perimeter Ω E = BV.perimeter ⟨Ω, hΩ⟩ E := by
  rw [perimeter, totalVariation_eq_variation hΩ]
  rfl

/-- The factor defining `μHE[d]` is `ω_d / 2^d`. -/
theorem addHaarScalarFactor_volume_hausdorffMeasure (d : ℕ) :
    Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] =
      ENNReal.ofReal (BV.unitBallVolume d / 2 ^ d) := by
  have h1 : Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] •
      (μH[d] : Measure (EuclideanSpace ℝ (Fin d))) =
        ENNReal.ofReal (BV.unitBallVolume d / 2 ^ d) • μH[d] := by
    rw [← Measure.euclideanHausdorffMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      ← BV.Euclidean.normalizedHausdorff_eq_volume]
    rfl
  have h2 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ (ball 0 1)) h1
  simp only [smul_apply, smul_eq_mul] at h2
  exact (ENNReal.mul_left_inj (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne).1 h2

/-- Mathlib's Euclidean Hausdorff measure is the normalized Hausdorff measure of the library:
`μHE[d] = (ω_d / 2^d) μH[d]`. -/
theorem euclideanHausdorffMeasure_eq (X : Type*) [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (d : ℕ) :
    (μHE[d] : Measure X) = BV.normalizedHausdorff X d := by
  rw [Measure.euclideanHausdorffMeasure_def, ENNReal.smul_def,
    addHaarScalarFactor_volume_hausdorffMeasure]
  rfl

/-- For `f ∈ BV(Ω)`, the library's `|Df|` (pushed forward to `ℝⁿ`) represents `Df` with a unit
vector field, and has total mass `V(f, Ω)`. -/
theorem exists_isDerivMeasure (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (_hf : Measurable f) (hBV : BV.MemBV ⟨Ω, hΩ⟩ f) :
    (∃ ν, IsDerivMeasure Ω f (BV.varPush ⟨Ω, hΩ⟩ f) ν) ∧
      BV.varPush ⟨Ω, hΩ⟩ f univ = BV.variation ⟨Ω, hΩ⟩ f := by
  classical
  set μ := BV.varPush ⟨Ω, hΩ⟩ f
  set L := BV.polarExt ⟨Ω, hΩ⟩ f
  set T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  set ν₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ T (L x) with hν₀
  have hν₀m : Measurable ν₀ := T.continuous.measurable.comp hBV.measurable_polarExt
  have hν₀i : ∀ x w, inner ℝ w (ν₀ x) = L x w := fun x w ↦ by
    rw [real_inner_comm, hν₀, InnerProductSpace.toDual_symm_apply]
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  set S := {x | ‖ν₀ x‖ = 1}
  have hS : MeasurableSet S := measurableSet_eq_fun hν₀m.norm measurable_const
  set ν := S.piecewise ν₀ fun _ ↦ e with hν
  have hνm : Measurable ν := Measurable.piecewise hS hν₀m measurable_const
  have hν1 : ∀ x, ‖ν x‖ = 1 := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [hν, Set.piecewise_eq_of_mem _ _ _ hx]; exact hx
    · rw [hν, Set.piecewise_eq_of_notMem _ _ _ hx]; simp [e]
  have hae : ∀ᵐ x ∂μ, ν x = ν₀ x := by
    filter_upwards [hBV.ae_norm_polarExt] with x hx
    refine Set.piecewise_eq_of_mem _ _ _ ?_
    change ‖T (L x)‖ = 1
    rw [LinearIsometryEquiv.norm_map]; exact hx
  refine ⟨⟨ν, inferInstance, ?_, hνm, hν1, fun φ hφ ↦ ?_⟩, hBV.varPush_univ⟩
  · simp only [μ, BV.varPush]
    rw [Measure.map_apply measurable_subtype_coe hΩ.measurableSet.compl, preimage_compl]
    convert measure_empty (μ := BV.totalVariation ⟨Ω, hΩ⟩ f)
    ext x
    simp
  obtain ⟨ψ, rfl⟩ := (isTestField_iff hΩ φ).1 hφ
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  set ψi : Fin n → 𝓓((⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := fun i ↦
    TestFunction.postcompCLM (LinearMap.toContinuousLinearMap (b.coord i)) ψ
  have hψi : ∀ i z, ψi i z = b.repr (ψ z) i := fun i z ↦ rfl
  have hint : ∀ i, Integrable (fun z ↦ ψi i z * L z (b i)) μ := fun i ↦ by
    obtain ⟨C, hC⟩ := (ψi i).hasCompactSupport.exists_bound_of_continuous (ψi i).continuous
    exact (hBV.integrable_polarExt_apply (b i)).bdd_mul
      (ψi i).continuous.aestronglyMeasurable (ae_of_all _ hC)
  calc ∫ x, f x * divergence ψ x
      = ∑ i, ∫ x, f x * lineDeriv ℝ (ψi i) x (b i) := by
        rw [divergence_eq, ← integral_finsetSum _ fun i _ ↦
          BV.integrable_mul_lineDeriv hBV.1 (ψi i) (b i)]
        simp only [BV.divCLM_eq_sum b ψ, Finset.mul_sum, ψi]
    _ = -∑ i, ∫ z, ψi i z * L z (b i) ∂μ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hBV.integral_mul_lineDeriv_eq_polarExt _ _
    _ = -∫ z, inner ℝ (ψ z) (ν z) ∂μ := by
        rw [← integral_finsetSum _ fun i _ ↦ hint i]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hae] with z hz
        rw [hz, hν₀i]
        conv_rhs => rw [← b.sum_repr (ψ z), map_sum]
        simp only [hψi, map_smul, smul_eq_mul, mul_comm]

/-! ### Functions of bounded deformation -/

/-- `Eu = σ μ` in the plain sense is the library's `BD.IsStrain`. -/
theorem IsStrainMeasure.isStrain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin n)}
    (h : IsStrainMeasure Ω u μ σ) : BD.IsStrain Ω u μ σ := by
  obtain ⟨hfin, h0, hm, h1, hint⟩ := h
  exact ⟨fun K _ _ ↦ measure_lt_top μ K, h0, hm, ae_of_all _ h1,
    fun φ hφ hc hs i j ↦ hint φ ⟨hφ, hc, hs⟩ i j⟩

/-- The plain `a ⊙ b` is the library's. -/
theorem symProd_eq (a b : EuclideanSpace ℝ (Fin n)) : symProd a b = BD.symProd a b := rfl

/-- The points of positive upper density of `|Eu|` are the library's `Θ_u`. -/
theorem upperDensitySet_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin n)} (h : BD.IsStrain Ω u μ σ) :
    upperDensitySet Ω μ = BD.densitySet Ω u := by
  rw [BD.densitySet, BD.strainMeasure_eq hΩ h]
  rfl

/-- A plain jump point is a jump point in the sense of `BD.jumpSetL1`. -/
theorem isJumpVec_iff {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x ν a b : EuclideanSpace ℝ (Fin n)} :
    IsJumpVec u x ν a b ↔ ‖ν‖ = 1 ∧ a ≠ b ∧ BD.MeanLimit u (BD.halfBall x ν) a ∧
      BD.MeanLimit u (BD.halfBall x (-ν)) b := by
  have e : ∀ r, ball x r ∩ {y | inner ℝ (y - x) ν < 0} = BD.halfBall x (-ν) r := fun r ↦ by
    ext y
    simp only [BD.halfBall, mem_inter_iff, mem_ofPred_eq, inner_neg_right, neg_pos]
  simp only [IsJumpVec, e]
  rfl

/-- In `Ω`, the plain jump set is the library's `J_u`. -/
theorem inter_jumpSetVec_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    Ω ∩ jumpSetVec u = BD.jumpSetL1 Ω u := by
  ext x
  simp only [jumpSetVec, mem_inter_iff, mem_ofPred_eq, isJumpVec_iff, BD.jumpSetL1]

/-- On `ℝⁿ`, `n ≥ 1`, the null sets of `μHE[n - 1]` are those of `μH[n - 1]`. -/
theorem euclideanHausdorffMeasure_eq_zero_iff (hn : 1 ≤ n) (N : Set (EuclideanSpace ℝ (Fin n))) :
    μHE[n - 1] N = 0 ↔ μH[(n : ℝ) - 1] N = 0 := by
  rw [euclideanHausdorffMeasure_eq, BV.Euclidean.normalizedHausdorff_eq_zero_iff,
    finrank_euclideanSpace_fin, Nat.cast_sub hn, Nat.cast_one]

end Showcase
