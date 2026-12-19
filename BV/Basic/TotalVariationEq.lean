/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Basic.DerivVectorMeasure
import BV.ForMathlib.MeasureApprox

/-!
# The total variation measure has mass `V(f, Ω)`

For `f ∈ BV(Ω)` we prove `|Df|(Ω) = V(f, Ω)`, where `|Df| = totalVariation Ω f` is the variation
of the vector measure `Df` (dual norm) and `V(f, Ω) = variation Ω f` is defined by duality with
vector test fields.

## Main results

* `MemBV.totalVariation_univ_le_variation`: `|Df|(Ω) ≤ V(f, Ω)`. Approximate a Borel partition
  `(A_p)` by compacts `K_p ⊆ A_p`, separate them by disjoint open sets, and test with
  `Φ = ∑ χ_p e_p`, where `χ_p` are smooth cutoffs and `e_p` almost norm `Df(A_p)`.
* `MemBV.variation_le_totalVariation_univ`: `V(f, Ω) ≤ |Df|(Ω)`. Decompose a test field along a
  basis and compare the integrals with Riemann-type sums over a fine partition of its support.
* `MemBV.totalVariation_univ_eq_variation`: equality.
* `MemBV.totalVariation_eq_variation_of_le`: localization, `|Df|(Ω') = V(f, Ω')` for open
  `Ω' ≤ Ω` (with `MemBV.mono`).
* `MemBV.eq_totalVariation_iff`: `|Df|` is the only finite measure with these values on open sets.

## Auxiliary results

* `integral_mul_divCLM_eq_ofFun`: `∫ f div Φ` is the linear functional `ofFun f ∘ div`.
* `MemBV.integral_mul_divCLM_smul`: `∫ f div (φ v) = -(∫ φ d(D_v f)⁺ - ∫ φ d(D_v f)⁻)`.
* `totalVariation_lineDerivMeasure_le`: `|D_v f| ≤ ‖v‖ |Df|`.
-/

open MeasureTheory Distribution TopologicalSpace Set LineDeriv Function Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] {Ω : Opens E}

open TestFunction

namespace BV

section Auxiliary

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
/-- A vector almost realizing the dual norm. -/
theorem _root_.ContinuousLinearMap.exists_norm_le_one_sub_le_apply (T : E →L[ℝ] ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ e : E, ‖e‖ ≤ 1 ∧ ‖T‖ - δ ≤ T e := by
  obtain ⟨x, hx, hTx⟩ := T.exists_lt_apply_of_lt_opNorm (sub_lt_self ‖T‖ hδ)
  rcases le_total 0 (T x) with h | h
  · exact ⟨x, hx.le, by rw [Real.norm_of_nonneg h] at hTx; exact hTx.le⟩
  · refine ⟨-x, by rw [norm_neg]; exact hx.le, ?_⟩
    rw [Real.norm_of_nonpos h] at hTx
    rw [map_neg]
    exact hTx.le

/-- The value of a signed measure on a measurable set, through its Jordan decomposition. -/
theorem _root_.MeasureTheory.SignedMeasure.apply_eq_posPart_sub_negPart {X : Type*}
    [MeasurableSpace X] (s : SignedMeasure X) {A : Set X} (hA : MeasurableSet A) :
    s A = s.toJordanDecomposition.posPart.real A - s.toJordanDecomposition.negPart.real A := by
  conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, sub_apply,
    Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA]

/-- The pairing `Φ ↦ ∫ f div Φ` is the linear functional `ofFun f ∘ div`. -/
theorem integral_mul_divCLM_eq_ofFun {f : E → ℝ} (hf : LocallyIntegrableOn f Ω)
    (Φ : 𝓓(Ω, E)) :
    ∫ x, f x * divCLM Φ x = ofFun Ω f volume ⊤ (divCLM Φ) := by
  rw [ofFun_apply hf]
  simp only [smul_eq_mul, mul_comm]

/-- Testing with the field `φ v`: `∫ f div (φ v) = -(∫ φ d(D_v f)⁺ - ∫ φ d(D_v f)⁻)`. -/
theorem MemBV.integral_mul_divCLM_smul {f : E → ℝ} (hf : MemBV Ω f) (φ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ x, f x * divCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ) x =
      -(∫ x, φ x ∂(lineDerivMeasure Ω f v).toJordanDecomposition.posPart -
        ∫ x, φ x ∂(lineDerivMeasure Ω f v).toJordanDecomposition.negPart) := by
  simp only [divCLM_postcompCLM_toSpanSingleton]
  rw [← hf.lineDerivOp_ofFun_apply, lineDerivOp_ofFun_apply_eq hf.1.locallyIntegrableOn, neg_neg]

/-- `|D_v f| ≤ ‖v‖ |Df|`. -/
theorem totalVariation_lineDerivMeasure_le (f : E → ℝ) (v : E) :
    (lineDerivMeasure Ω f v).totalVariation ≤ ‖v‖ₑ • totalVariation Ω f := by
  rw [SignedMeasure.totalVariation_eq_variation]
  refine VectorMeasure.variation_le_of_forall_eNorm_le (V := ℝ) fun A _ ↦ ?_
  rw [← derivMeasure_apply_apply, smul_apply, smul_eq_mul, mul_comm]
  exact (ContinuousLinearMap.le_opENorm _ v).trans (mul_le_mul_left
    (VectorMeasure.eNorm_measure_le_variation (V := E →L[ℝ] ℝ) _ A) _)

/-- Real form of `|D_v f| ≤ ‖v‖ |Df|`, with `|D_v f| = (D_v f)⁺ + (D_v f)⁻`. -/
theorem posPart_add_negPart_real_le (f : E → ℝ) (v : E) (B : Set Ω) :
    (lineDerivMeasure Ω f v).toJordanDecomposition.posPart.real B +
      (lineDerivMeasure Ω f v).toJordanDecomposition.negPart.real B ≤
        ‖v‖ * (totalVariation Ω f).real B := by
  have h := totalVariation_lineDerivMeasure_le (Ω := Ω) f v B
  rw [SignedMeasure.totalVariation, add_apply, smul_apply, smul_eq_mul] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_mul,
    toReal_eNorm] at h'

end Auxiliary

section VariationLe

/-- The coordinate forms of `Module.finBasis ℝ E`, as continuous linear forms. -/
def finBasisCoord (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)

omit [MeasureSpace E] [BorelSpace E] in
theorem finBasisCoord_apply (i : Fin (Module.finrank ℝ E)) (w : E) :
    finBasisCoord E i w = (Module.finBasis ℝ E).repr w i := rfl

omit [MeasureSpace E] [BorelSpace E] in
theorem sum_finBasisCoord_smul (w : E) :
    ∑ i, finBasisCoord E i w • Module.finBasis ℝ E i = w := by
  simp only [finBasisCoord_apply]
  exact (Module.finBasis ℝ E).sum_repr w

omit [MeasureSpace E] [BorelSpace E] in
/-- Decomposition of a vector test field along the basis `Module.finBasis ℝ E`. -/
theorem _root_.TestFunction.eq_sum_finBasis (Φ : 𝓓(Ω, E)) :
    Φ = ∑ i, postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (Module.finBasis ℝ E i))
      (postcompCLM (finBasisCoord E i) Φ) := by
  ext x
  simp only [FunLike.coe_sum, Finset.sum_apply, postcompCLM_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  exact (sum_finBasisCoord_smul (Φ x)).symm

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
/-- The support of a test function, as a compact subset of the subtype `Ω`. -/
theorem _root_.TestFunction.isCompact_preimage_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : 𝓓(Ω, F)) : IsCompact (Subtype.val ⁻¹' tsupport Φ : Set Ω) := by
  rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by simpa using Φ.tsupport_subset)]
  exact Φ.hasCompactSupport

omit [FiniteDimensional ℝ E] in
theorem integrable_norm_testFunction (μ : Measure Ω) [IsFiniteMeasure μ] (Φ : 𝓓(Ω, E)) :
    Integrable (fun x : Ω ↦ ‖Φ x‖) μ := by
  obtain ⟨B, hB⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
  exact (integrable_const B).mono' (continuous_norm.comp
    (Φ.continuous.comp continuous_subtype_val)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa using hB x)

omit [FiniteDimensional ℝ E] in
theorem integral_norm_le_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] (Φ : 𝓓(Ω, E))
    (hΦ : ∀ x, ‖Φ x‖ ≤ 1) {O : Set Ω} (hO : MeasurableSet O)
    (hΦO : Subtype.val ⁻¹' tsupport Φ ⊆ O) : ∫ x : Ω, ‖Φ x‖ ∂μ ≤ μ.real O := by
  calc ∫ x : Ω, ‖Φ x‖ ∂μ ≤ ∫ x : Ω, O.indicator 1 x ∂μ := by
        refine integral_mono (integrable_norm_testFunction μ Φ)
          ((integrable_indicator_iff hO).2 (integrable_const 1).integrableOn) fun x ↦ ?_
        by_cases hx : x ∈ O
        · simpa [indicator_of_mem hx] using hΦ x
        · have : (x : E) ∉ tsupport Φ := fun h ↦ hx (hΦO h)
          simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport this]
    _ = μ.real O := by simp [integral_indicator hO]

/-- **Weighted estimate**: `∫ f div Φ ≤ ∫ ‖Φ‖ d|Df|` for every test field `Φ`. -/
theorem MemBV.integral_mul_divCLM_le_integral_norm {f : E → ℝ} (hf : MemBV Ω f)
    (Φ : 𝓓(Ω, E)) :
    ∫ x, f x * divCLM Φ x ≤ ∫ x : Ω, ‖Φ x‖ ∂(totalVariation Ω f) := by
  have hli : LocallyIntegrableOn f Ω := hf.1.locallyIntegrableOn
  set b := Module.finBasis ℝ E
  set c := finBasisCoord E
  set μ := totalVariation Ω f
  let φ : Fin (Module.finrank ℝ E) → 𝓓(Ω, ℝ) := fun i ↦ postcompCLM (c i) Φ
  have hφ (i) (x : E) : φ i x = c i (Φ x) := rfl
  let μp : Fin (Module.finrank ℝ E) → Measure Ω := fun i ↦
    (lineDerivMeasure Ω f (b i)).toJordanDecomposition.posPart
  let μn : Fin (Module.finrank ℝ E) → Measure Ω := fun i ↦
    (lineDerivMeasure Ω f (b i)).toJordanDecomposition.negPart
  -- step 1: decompose along the basis
  have h1 : ∫ x, f x * divCLM Φ x =
      -∑ i, (∫ x, φ i x ∂μp i - ∫ x, φ i x ∂μn i) := by
    conv_lhs => rw [Φ.eq_sum_finBasis]
    rw [integral_mul_divCLM_eq_ofFun hli, map_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_mul_divCLM_eq_ofFun hli, hf.integral_mul_divCLM_smul]
  -- step 2: approximation by Riemann-type sums
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set C₁ : ℝ := ∑ i, ‖c i‖ * ‖b i‖ * μ.real univ with hC₁_def
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun i _ ↦ by positivity
  set C : ℝ := C₁ + μ.real univ with hC_def
  have hC : 0 ≤ C := add_nonneg hC₁ measureReal_nonneg
  set ε := η / (C + 1) with hε_def
  have hε : 0 < ε := div_pos hη (by linarith)
  have hCε : C * ε ≤ η := by
    rw [hε_def, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.uniformContinuous_iff.1
    (Φ.hasCompactSupport.uniformContinuous_of_continuous Φ.continuous) ε hε
  obtain ⟨m, A, y, hAm, hAd, hKA, hAy⟩ :=
    exists_partition_small Φ.isCompact_preimage_tsupport hδ
  have hosc (i) (j) (x : Ω) (hx : x ∈ A j) : |φ i x - φ i (y j)| ≤ ‖c i‖ * ε := by
    rw [hφ, hφ, ← map_sub, ← Real.norm_eq_abs]
    refine ((c i).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    exact (hδΦ (by simpa [Subtype.dist_eq] using hAy j hx)).le
  have h0 (i) (x : Ω) (hx : x ∉ ⋃ j, A j) : φ i x = 0 := by
    have : (x : E) ∉ tsupport Φ := fun h ↦ hx (hKA h)
    rw [hφ, image_eq_zero_of_notMem_tsupport this, map_zero]
  have hp (i) := abs_integral_sub_sum_le (μ := μp i) ((φ i).integrable_of_isFiniteMeasure _) hAm
    hAd (c := fun j ↦ φ i (y j)) (mul_nonneg (norm_nonneg _) hε.le) (h0 i) (hosc i)
  have hn (i) := abs_integral_sub_sum_le (μ := μn i) ((φ i).integrable_of_isFiniteMeasure _) hAm
    hAd (c := fun j ↦ φ i (y j)) (mul_nonneg (norm_nonneg _) hε.le) (h0 i) (hosc i)
  -- the Riemann sums combine to `∑ j, Df(A j)(Φ (y j))`
  have hsum : ∑ i, (∑ j, φ i (y j) * (μp i).real (A j) - ∑ j, φ i (y j) * (μn i).real (A j)) =
      ∑ j, derivMeasure Ω f (A j) (Φ (y j)) := by
    calc _ = ∑ i, ∑ j, φ i (y j) * lineDerivMeasure Ω f (b i) (A j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [SignedMeasure.apply_eq_posPart_sub_negPart _ (hAm j)]
          ring
      _ = ∑ j, ∑ i, c i (Φ (y j)) * derivMeasure Ω f (A j) (b i) := by
          rw [Finset.sum_comm]
          rfl
      _ = ∑ j, derivMeasure Ω f (A j) (Φ (y j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_rhs => rw [← sum_finBasisCoord_smul (Φ (y j))]
          simp only [map_sum, map_smul, smul_eq_mul, c]
          rfl
  -- bound for the combined sum
  have hnormint : Integrable (fun x : Ω ↦ ‖Φ x‖) μ := integrable_norm_testFunction μ Φ
  have hRiem := abs_integral_sub_sum_le (μ := μ) hnormint hAm hAd
    (c := fun j ↦ ‖Φ (y j)‖) hε.le
    (fun x hx ↦ by
      have : (x : E) ∉ tsupport Φ := fun h ↦ hx (hKA h)
      simp [image_eq_zero_of_notMem_tsupport this])
    (fun j x hx ↦ by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← dist_eq_norm]
      exact (hδΦ (by simpa [Subtype.dist_eq] using hAy j hx)).le)
  have hbound : -∑ j, derivMeasure Ω f (A j) (Φ (y j)) ≤
      ∫ x : Ω, ‖Φ x‖ ∂μ + ε * μ.real univ := by
    calc -∑ j, derivMeasure Ω f (A j) (Φ (y j))
        ≤ ∑ j, |derivMeasure Ω f (A j) (Φ (y j))| := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun j _ ↦ neg_le_abs _
      _ ≤ ∑ j, ‖Φ (y j)‖ * μ.real (A j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← Real.norm_eq_abs]
          refine ((derivMeasure Ω f (A j)).le_opNorm _).trans ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_derivMeasure_le f (A j)) (norm_nonneg _)
      _ ≤ ∫ x : Ω, ‖Φ x‖ ∂μ + ε * μ.real univ := by
          have := (abs_le.1 hRiem).1
          linarith
  -- error estimate
  have herr : |∑ i, ((∫ x, φ i x ∂μp i - ∫ x, φ i x ∂μn i) -
      (∑ j, φ i (y j) * (μp i).real (A j) - ∑ j, φ i (y j) * (μn i).real (A j)))| ≤ C₁ * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hC₁_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpn := posPart_add_negPart_real_le (Ω := Ω) f (b i) univ
    calc _ ≤ |∫ x, φ i x ∂μp i - ∑ j, φ i (y j) * (μp i).real (A j)| +
          |∫ x, φ i x ∂μn i - ∑ j, φ i (y j) * (μn i).real (A j)| := by
          rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) from fun _ _ _ _ ↦ by
            ring]
          exact abs_sub _ _
      _ ≤ ‖c i‖ * ε * (μp i).real univ + ‖c i‖ * ε * (μn i).real univ := add_le_add (hp i) (hn i)
      _ = ‖c i‖ * ε * ((μp i).real univ + (μn i).real univ) := by ring
      _ ≤ ‖c i‖ * ε * (‖b i‖ * μ.real univ) :=
          mul_le_mul_of_nonneg_left hpn (mul_nonneg (norm_nonneg _) hε.le)
      _ = ‖c i‖ * ‖b i‖ * μ.real univ * ε := by ring
  rw [h1]
  rw [Finset.sum_sub_distrib, hsum] at herr
  have h2 := (abs_le.1 herr).1
  have hCε' : C * ε = C₁ * ε + μ.real univ * ε := by rw [hC_def]; ring
  linarith

/-- **`∫ f div Φ ≤ |Df|(Ω)`** for every test field with `‖Φ‖ ≤ 1`. -/
theorem MemBV.integral_mul_divCLM_le_totalVariation {f : E → ℝ} (hf : MemBV Ω f)
    (Φ : 𝓓(Ω, E)) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) :
    ∫ x, f x * divCLM Φ x ≤ (totalVariation Ω f).real univ :=
  (hf.integral_mul_divCLM_le_integral_norm Φ).trans <| by
    simpa using integral_norm_le_measureReal (totalVariation Ω f) Φ hΦ MeasurableSet.univ
      (subset_univ _)

/-- **`∫ f div Φ ≤ |Df|(O)`** for every test field with `‖Φ‖ ≤ 1` supported in the measurable
set `O`. -/
theorem MemBV.integral_mul_divCLM_le_totalVariation_of_subset {f : E → ℝ} (hf : MemBV Ω f)
    (Φ : 𝓓(Ω, E)) (hΦ : ∀ x, ‖Φ x‖ ≤ 1) {O : Set Ω} (hO : MeasurableSet O)
    (hΦO : Subtype.val ⁻¹' tsupport Φ ⊆ O) :
    ∫ x, f x * divCLM Φ x ≤ (totalVariation Ω f).real O :=
  (hf.integral_mul_divCLM_le_integral_norm Φ).trans
    (integral_norm_le_measureReal (totalVariation Ω f) Φ hΦ hO hΦO)

end VariationLe

section TotalVariationLe

/-- **Key estimate for `|Df|(Ω') ≤ V(f, Ω')`**: for finitely many pairwise disjoint Borel subsets
of `Ω' ⊆ Ω`, `∑ ‖Df(A j)‖ ≤ V(f, Ω')`. -/
theorem MemBV.sum_norm_derivMeasure_le_of_le {f : E → ℝ} (hf : MemBV Ω f) {Ω' : Opens E}
    (hΩ : Ω' ≤ Ω) {ι : Type*} [Fintype ι] {A : ι → Set Ω}
    (hAO : ∀ j, A j ⊆ Subtype.val ⁻¹' (Ω' : Set E)) (hAm : ∀ j, MeasurableSet (A j))
    (hAd : Pairwise (Disjoint on A)) :
    ∑ j, ‖derivMeasure Ω f (A j)‖ ≤ (variation Ω' f).toReal := by
  have hV : variation Ω' f ≠ ∞ := ((variation_mono hΩ f).trans_lt hf.2).ne
  have hOo : IsOpen (Subtype.val ⁻¹' (Ω' : Set E) : Set Ω) :=
    Ω'.isOpen.preimage continuous_subtype_val
  have hli : LocallyIntegrableOn f Ω := hf.1.locallyIntegrableOn
  set μ := totalVariation Ω f
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set k : ℝ := (Fintype.card ι : ℝ) with hk_def
  have hk : 0 ≤ k := Nat.cast_nonneg _
  set δ := η / (3 * (k + 1)) with hδ_def
  have hδ : 0 < δ := div_pos hη (by linarith)
  have hkδ : k * (3 * δ) ≤ η := by
    rw [hδ_def, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hδ' : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  -- vectors almost norming `Df(A j)`
  choose e he1 he2 using fun j ↦ (derivMeasure Ω f (A j)).exists_norm_le_one_sub_le_apply hδ
  -- inner approximation by compacts
  choose K hKA hKc hKμ using fun j ↦
    (hAm j).exists_isCompact_lt_add (μ := μ) (measure_ne_top _ _) hδ'
  have hKd : Pairwise (Disjoint on K) := fun i j h ↦ (hAd h).mono (hKA i) (hKA j)
  have hKm (j) : MeasurableSet (K j) := (hKc j).isClosed.measurableSet
  -- disjoint open neighbourhoods, and outer approximation
  obtain ⟨V, hVo, hKV, hVd⟩ := exists_pairwise_disjoint_isOpen hKc hKd
  choose W hKW hWo hWμ using fun j ↦ Set.exists_isOpen_lt_of_lt (μ := μ) (K j) _
    (ENNReal.lt_add_right (measure_ne_top μ (K j)) hδ')
  set U : ι → Set Ω := fun j ↦ V j ∩ W j ∩ Subtype.val ⁻¹' (Ω' : Set E)
  have hUo (j) : IsOpen (U j) := ((hVo j).inter (hWo j)).inter hOo
  have hKU (j) : K j ⊆ U j := subset_inter (subset_inter (hKV j) (hKW j)) ((hKA j).trans (hAO j))
  have hUd : Pairwise (Disjoint on U) := fun i j h ↦
    (hVd h).mono (inter_subset_left.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_left)
  have hAK (j) : μ.real (A j \ K j) ≤ δ := by
    have h := hKμ j
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (K j)),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,
      ← ENNReal.ofReal_toReal (measure_ne_top μ (A j)),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg] at h
    rw [measureReal_sdiff (hKA j) (hKm j)]
    simp only [measureReal_def]
    linarith
  have hUK (j) : μ.real (U j \ K j) ≤ δ := by
    have h := hWμ j
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (K j)),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,
      ← ENNReal.ofReal_toReal (measure_ne_top μ (W j)),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg] at h
    calc μ.real (U j \ K j) ≤ μ.real (W j \ K j) :=
          measureReal_mono (sdiff_subset_sdiff_left
            (inter_subset_left.trans inter_subset_right))
      _ = μ.real (W j) - μ.real (K j) := measureReal_sdiff (hKW j) (hKm j)
      _ ≤ δ := by simp only [measureReal_def]; linarith
  -- smooth cutoffs on `E`
  choose χ hχ01 hχ1 hχU using fun j ↦ exists_cutoff ((hKc j).image continuous_subtype_val)
    (Ω.isOpen.isOpenMap_subtype_val _ (hUo j)) (image_mono (hKU j)) (Subtype.coe_image_subset _ _)
  -- the test field `Φ = ∑ χ_j e_j`
  let Φ : 𝓓(Ω, E) := ∑ j, postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (e j)) (χ j)
  have hΦx (x : E) : Φ x = ∑ j, χ j x • e j := by
    simp only [Φ, FunLike.coe_sum, Finset.sum_apply, postcompCLM_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
  have hΦ1 (x : E) : ‖Φ x‖ ≤ 1 := by
    rw [hΦx]
    by_cases hx : ∃ j, x ∈ Subtype.val '' U j
    · obtain ⟨j, hj⟩ := hx
      rw [Finset.sum_eq_single j]
      · rw [norm_smul, Real.norm_of_nonneg (hχ01 j x).1]
        calc χ j x * ‖e j‖ ≤ 1 * 1 :=
              mul_le_mul (hχ01 j x).2 (he1 j) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · intro i _ hij
        have : x ∉ tsupport (χ i) := fun h ↦
          ((hUd hij).image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)).ne_of_mem
            (hχU i h) hj rfl
        rw [image_eq_zero_of_notMem_tsupport this, zero_smul]
      · simp
    · simp only [not_exists] at hx
      rw [Finset.sum_eq_zero fun j _ ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx j (hχU j h)), zero_smul]]
      simp
  -- testing the variation with `-Φ`
  have hTsub : (⋃ j, tsupport (χ j)) ⊆ (Ω' : Set E) := iUnion_subset fun j x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := hχU j hx
    exact hz.2
  have hΦsupp : tsupport ⇑(-Φ) ⊆ (Ω' : Set E) := by
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_iUnion_of_finite fun j ↦
      isClosed_tsupport _)).trans hTsub
    by_contra hxj
    refine hx ?_
    simp only [mem_iUnion, not_exists] at hxj
    rw [neg_apply, hΦx, Finset.sum_eq_zero fun j _ ↦ by
      rw [image_eq_zero_of_notMem_tsupport (hxj j), zero_smul], neg_zero]
  have htest : ∫ x, f x * divCLM (-Φ) x ≤ (variation Ω' f).toReal := by
    have := integral_mul_divCLM_le_of_tsupport_subset hV (-Φ) hΦsupp zero_le_one fun x ↦ by
      rw [neg_apply, norm_neg]; exact hΦ1 x
    rwa [one_mul] at this
  set μp : ι → Measure Ω := fun j ↦ (lineDerivMeasure Ω f (e j)).toJordanDecomposition.posPart
  set μn : ι → Measure Ω := fun j ↦ (lineDerivMeasure Ω f (e j)).toJordanDecomposition.negPart
  have hcomp : ∫ x, f x * divCLM (-Φ) x =
      ∑ j, (∫ x, χ j x ∂μp j - ∫ x, χ j x ∂μn j) := by
    rw [integral_mul_divCLM_eq_ofFun hli, map_neg, map_neg, map_sum, map_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_mul_divCLM_eq_ofFun hli, hf.integral_mul_divCLM_smul, neg_neg]
  -- estimate for each piece
  have hj (j) : ‖derivMeasure Ω f (A j)‖ ≤ (∫ x, χ j x ∂μp j - ∫ x, χ j x ∂μn j) + 3 * δ := by
    have hval : derivMeasure Ω f (A j) (e j) = (μp j).real (A j) - (μn j).real (A j) := by
      rw [derivMeasure_apply_apply, SignedMeasure.apply_eq_posPart_sub_negPart _ (hAm j)]
    have hind1 (x : Ω) : (K j).indicator 1 x ≤ χ j x := by
      by_cases hx : x ∈ K j
      · rw [indicator_of_mem hx, Pi.one_apply, hχ1 j x ⟨x, hx, rfl⟩]
      · rw [indicator_of_notMem hx]; exact (hχ01 j x).1
    have hind2 (x : Ω) : χ j x ≤ (U j).indicator 1 x := by
      by_cases hx : x ∈ U j
      · rw [indicator_of_mem hx, Pi.one_apply]; exact (hχ01 j x).2
      · rw [indicator_of_notMem hx]
        refine (image_eq_zero_of_notMem_tsupport ?_).le
        intro h
        obtain ⟨z, hz, hzx⟩ := hχU j h
        exact hx (Subtype.val_injective hzx ▸ hz)
    have hp := abs_integral_sub_measureReal_le (μ := μp j)
      ((χ j).integrable_of_isFiniteMeasure _) (hKm j) (hUo j).measurableSet (hKU j) (hKA j)
      hind1 hind2
    have hn := abs_integral_sub_measureReal_le (μ := μn j)
      ((χ j).integrable_of_isFiniteMeasure _) (hKm j) (hUo j).measurableSet (hKU j) (hKA j)
      hind1 hind2
    have hpn1 := posPart_add_negPart_real_le (Ω := Ω) f (e j) (U j \ K j)
    have hpn2 := posPart_add_negPart_real_le (Ω := Ω) f (e j) (A j \ K j)
    have hn1 : ‖e j‖ * μ.real (U j \ K j) ≤ δ :=
      (mul_le_of_le_one_left measureReal_nonneg (he1 j)).trans (hUK j)
    have hn2 : ‖e j‖ * μ.real (A j \ K j) ≤ δ :=
      (mul_le_of_le_one_left measureReal_nonneg (he1 j)).trans (hAK j)
    have h2 := he2 j
    rw [hval] at h2
    rw [abs_le] at hp hn
    linarith [hp.1, hn.2]
  calc ∑ j, ‖derivMeasure Ω f (A j)‖
      ≤ ∑ j, ((∫ x, χ j x ∂μp j - ∫ x, χ j x ∂μn j) + 3 * δ) := Finset.sum_le_sum fun j _ ↦ hj j
    _ = (∫ x, f x * divCLM (-Φ) x) + k * (3 * δ) := by
        rw [Finset.sum_add_distrib, ← hcomp, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ (variation Ω' f).toReal + η := add_le_add htest hkδ

/-- **Key estimate for `|Df|(Ω) ≤ V(f, Ω)`**: for finitely many pairwise disjoint Borel sets,
`∑ ‖Df(A j)‖ ≤ V(f, Ω)`. -/
theorem MemBV.sum_norm_derivMeasure_le {f : E → ℝ} (hf : MemBV Ω f) {ι : Type*} [Fintype ι]
    {A : ι → Set Ω} (hAm : ∀ j, MeasurableSet (A j)) (hAd : Pairwise (Disjoint on A)) :
    ∑ j, ‖derivMeasure Ω f (A j)‖ ≤ (variation Ω f).toReal :=
  hf.sum_norm_derivMeasure_le_of_le le_rfl (fun _ x _ ↦ x.2) hAm hAd

/-- **`|Df|(Ω) ≤ V(f, Ω)`.** -/
theorem MemBV.totalVariation_univ_le_variation {f : E → ℝ} (hf : MemBV Ω f) :
    totalVariation Ω f univ ≤ variation Ω f := by
  refine le_of_forall_lt fun a ha ↦ ?_
  -- instantiate the lemma before applying it to `ha`, to avoid an expensive unification of
  -- the `AddCommMonoid` instances on `E →L[ℝ] ℝ`
  have H := VectorMeasure.exists_lt_sum_of_lt_variation (V := E →L[ℝ] ℝ) (derivMeasure Ω f)
    MeasurableSet.univ (a := a)
  obtain ⟨P, -, hPd, hPm, hlt⟩ := H ha
  refine hlt.trans_le ?_
  have hsum := hf.sum_norm_derivMeasure_le (ι := P) (A := fun p ↦ p.1) (fun p ↦ hPm p.1 p.2)
    fun p q hpq ↦ hPd p.2 q.2 (Subtype.coe_ne_coe.2 hpq)
  rw [Finset.sum_coe_sort P (fun p ↦ ‖derivMeasure Ω f p‖)] at hsum
  calc ∑ p ∈ P, ‖derivMeasure Ω f p‖ₑ = ENNReal.ofReal (∑ p ∈ P, ‖derivMeasure Ω f p‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        simp only [ofReal_norm]
    _ ≤ ENNReal.ofReal (variation Ω f).toReal := ENNReal.ofReal_le_ofReal hsum
    _ = variation Ω f := ENNReal.ofReal_toReal hf.2.ne

/-- **`V(f, Ω) ≤ |Df|(Ω)`.** -/
theorem MemBV.variation_le_totalVariation_univ {f : E → ℝ} (hf : MemBV Ω f) :
    variation Ω f ≤ totalVariation Ω f univ := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  exact hf.integral_mul_divCLM_le_totalVariation Φ hΦ

/-- **The total variation measure has mass `V(f, Ω)`:** `|Df|(Ω) = V(f, Ω)`. -/
theorem MemBV.totalVariation_univ_eq_variation {f : E → ℝ} (hf : MemBV Ω f) :
    totalVariation Ω f univ = variation Ω f :=
  le_antisymm hf.totalVariation_univ_le_variation hf.variation_le_totalVariation_univ

/-- **Lower semicontinuity of `|Df|(Ω)`** under distributional convergence. -/
theorem MemBV.totalVariation_univ_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot] {f : E → ℝ}
    {fk : ι → E → ℝ} (hf : MemBV Ω f) (hfk : ∀ k, MemBV Ω (fk k))
    (h : ∀ ψ : 𝓓(Ω, ℝ), Tendsto (fun k ↦ ∫ x, fk k x * ψ x) l (𝓝 (∫ x, f x * ψ x))) :
    totalVariation Ω f univ ≤ liminf (fun k ↦ totalVariation Ω (fk k) univ) l := by
  simp only [(hfk _).totalVariation_univ_eq_variation, hf.totalVariation_univ_eq_variation]
  exact variation_le_liminf h

section Localization

variable {Ω' : Opens E}

/-- **Localized `|Df|(Ω') ≤ V(f, Ω')`.** -/
theorem MemBV.totalVariation_le_variation_of_le {f : E → ℝ} (hf : MemBV Ω f) (hΩ : Ω' ≤ Ω) :
    totalVariation Ω f (Subtype.val ⁻¹' (Ω' : Set E)) ≤ variation Ω' f := by
  have hV : variation Ω' f ≠ ∞ := ((variation_mono hΩ f).trans_lt hf.2).ne
  have hOm : MeasurableSet (Subtype.val ⁻¹' (Ω' : Set E) : Set Ω) :=
    (Ω'.isOpen.preimage continuous_subtype_val).measurableSet
  refine le_of_forall_lt fun a ha ↦ ?_
  have H := VectorMeasure.exists_lt_sum_of_lt_variation (V := E →L[ℝ] ℝ) (derivMeasure Ω f)
    hOm (a := a)
  obtain ⟨P, hPO, hPd, hPm, hlt⟩ := H ha
  refine hlt.trans_le ?_
  have hsum := hf.sum_norm_derivMeasure_le_of_le hΩ (ι := P) (A := fun p ↦ p.1)
    (fun p ↦ hPO p.1 p.2) (fun p ↦ hPm p.1 p.2)
    fun p q hpq ↦ hPd p.2 q.2 (Subtype.coe_ne_coe.2 hpq)
  rw [Finset.sum_coe_sort P (fun p ↦ ‖derivMeasure Ω f p‖)] at hsum
  calc ∑ p ∈ P, ‖derivMeasure Ω f p‖ₑ = ENNReal.ofReal (∑ p ∈ P, ‖derivMeasure Ω f p‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        simp only [ofReal_norm]
    _ ≤ ENNReal.ofReal (variation Ω' f).toReal := ENNReal.ofReal_le_ofReal hsum
    _ = variation Ω' f := ENNReal.ofReal_toReal hV

/-- **Localized `V(f, Ω') ≤ |Df|(Ω')`.** -/
theorem MemBV.variation_le_totalVariation_of_le {f : E → ℝ} (hf : MemBV Ω f) (hΩ : Ω' ≤ Ω) :
    variation Ω' f ≤ totalVariation Ω f (Subtype.val ⁻¹' (Ω' : Set E)) := by
  have hOm : MeasurableSet (Subtype.val ⁻¹' (Ω' : Set E) : Set Ω) :=
    (Ω'.isOpen.preimage continuous_subtype_val).measurableSet
  refine variation_le_iff.2 fun Φ' hΦ' ↦ ?_
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  obtain ⟨Φ, hΦ⟩ := TestFunction.exists_extension_of_le hΩ Φ'
  have h := hf.integral_mul_divCLM_le_totalVariation_of_subset Φ (fun x ↦ by rw [hΦ]; exact hΦ' x)
    hOm (fun x hx ↦ by
      have : tsupport ⇑Φ = tsupport ⇑Φ' := by rw [hΦ]
      exact Φ'.tsupport_subset (this ▸ hx))
  simpa only [divCLM_congr hΦ.symm, measureReal_def] using h

/-- **Localization: `|Df|(Ω') = V(f, Ω')`** for open `Ω' ⊆ Ω`, where `Ω'` is viewed as a Borel
subset of the subtype `Ω`. -/
theorem MemBV.totalVariation_eq_variation_of_le {f : E → ℝ} (hf : MemBV Ω f) (hΩ : Ω' ≤ Ω) :
    totalVariation Ω f (Subtype.val ⁻¹' (Ω' : Set E)) = variation Ω' f :=
  le_antisymm (hf.totalVariation_le_variation_of_le hΩ) (hf.variation_le_totalVariation_of_le hΩ)

/-- **`|Df|` is determined by the variation on open sets**: it is the only finite measure `μ` on
`Ω` with `μ(U) = V(f, U)` for all open `U ⊆ Ω`. -/
theorem MemBV.eq_totalVariation_iff {f : E → ℝ} (hf : MemBV Ω f) (μ : Measure Ω)
    [IsFiniteMeasure μ] :
    μ = totalVariation Ω f ↔
      ∀ U : Opens E, U ≤ Ω → μ (Subtype.val ⁻¹' (U : Set E)) = variation U f := by
  refine ⟨fun h U hU ↦ h ▸ hf.totalVariation_eq_variation_of_le hU, fun h ↦ ?_⟩
  refine ext_of_generate_finite {s : Set Ω | IsOpen s} BorelSpace.measurable_eq isPiSystem_isOpen
    (fun s hs ↦ ?_) ?_
  · obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
    have hU : (Subtype.val ⁻¹' t : Set Ω) =
        Subtype.val ⁻¹' (((⟨t, ht⟩ ⊓ Ω : Opens E)) : Set E) := by
      ext x; simp
    rw [hU, h _ inf_le_right, hf.totalVariation_eq_variation_of_le inf_le_right]
  · have := h Ω le_rfl
    rw [Subtype.coe_preimage_self] at this
    rw [this, hf.totalVariation_univ_eq_variation]

omit [BorelSpace E] in
/-- `f` is of bounded variation on every open subset of `Ω`. -/
theorem MemBV.mono {f : E → ℝ} (hf : MemBV Ω f) (hΩ : Ω' ≤ Ω) : MemBV Ω' f :=
  ⟨hf.1.mono_set hΩ, (variation_mono hΩ f).trans_lt hf.2⟩

end Localization

end TotalVariationLe

end BV
