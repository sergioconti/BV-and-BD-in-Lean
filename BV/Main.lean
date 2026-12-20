/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Approx.StrictApprox
import BV.Space.CompactnessBV
import BV.Inequalities.ApproxDifferentiable
import BV.Decomposition.CantorPart
import BV.Inequalities.SobolevPoincareBall
import BV.Perimeter.Coarea.Basic
import BV.Perimeter.Coarea
import BV.GMT.BesicovitchFederer
import BV.DeGiorgi.BlowUp
import BV.DeGiorgi.Rectifiability
import BV.DeGiorgi.GaussGreen
import BV.DeGiorgi.Federer
import BV.DeGiorgi.Euclidean
import BV.Fine.FedererVolpert
import BV.Slicing.Converse
import BV.Slicing.Density
import BV.Slicing.Direction
import BV.Trace.Extension
import BV.Trace.Subgraph
import BV.Chain.Decomposition
import BV.Chain.Vector
import BV.SBV

/-!
# Main results, stated on `ℝⁿ`

The library is developed for an open set `Ω` in a finite-dimensional real normed space `E`
with an additive Haar measure (inner product space from the De Giorgi part on). This file
restates the headline theorems for `E = ℝⁿ = EuclideanSpace ℝ (Fin n)` with Lebesgue measure, as a
list for libraries that use this one. There `finrank ℝ E = n`, the volume scale `κ` is `1`, and the
dimensional hypothesis `NNReal.HolderConjugate n p` used by the relative isoperimetric inequality
becomes `2 ≤ n`.

`𝓗[k]` is the normalized `k`-dimensional Hausdorff measure `(ω_k / 2^k) μH[k]`
(`BV.normalizedHausdorff`, `GMT/HausdorffNormalization.lean`); on `ℝⁿ` it coincides with Lebesgue
measure (`normalizedHausdorff_eq_volume`). The conversions between `𝓗[n - 1]` and `μH[n - 1]` are in
`DeGiorgi/Euclidean.lean`.

The proofs here are only specializations of the general statements. For a reader, the notions of the
library that appear in the statements are characterized in plain Mathlib terms in
`Showcase/Glossary.lean`.

## Main declarations

All in the namespace `BV.Euclidean`, grouped as in the file:

* Derivative measure: `totalVariation_univ_eq_variation`, `exists_polar`,
  `variation_eq_lintegral_add`, `isSBV_of_isW11`.
* Approximation and compactness: `exists_strict_approx_seq`, `exists_subseq_tendsto`,
  `ae_approxDifferentiable`.
* Inequalities: `exists_eLpNorm_sub_setAverage_ball_le` (Sobolev–Poincaré),
  `relative_isoperimetric`.
* Coarea formula: `variation_eq_lintegral_perimeter_superlevel`.
* Sets of finite perimeter: `blowup_tendsto_halfSpace`, `reducedBoundary_isCountablyRectifiable`,
  `varPush_eq_restrict`, `gaussGreen`, `federer`.
* Fine properties: `federerVolpert`, `besicovitchFederer`, `ae_isApproxJump`,
  `varPush_eq_zero_of_normalizedHausdorff_eq_zero`, `lineDerivMeasure_jump`.
* Chain rule: `comp_lipschitz`, `chainRule`, `chainRule_superposition`, `derivDensity_comp`,
  `derivCantor_comp`, `variation_derivCantor_preimage_eq_zero`, `isSBV_comp`.
* Vector-valued functions: `exists_polar_vec`, `federerVolpert_vec`, `derivMeasureVec_jump`,
  `varPushVec_restrict_jump`, `chainRule_vec`.
* Traces and extension on Lipschitz domains: `ae_hasTrace`, `exists_lintegral_trace_le`,
  `gaussGreen_trace`, `varPush_indicator`, `exists_extension`.
* The region above a Lipschitz graph: `gaussGreen_subgraph`, `exists_graphChart_map`
  (area formula in a chart).
* Slicing: `ae_memBV_slice`, `lineDerivMeasure_eq_integral_slice`, `lintegral_varPush_slice`,
  `ae_derivDensity_slice`, `memBV_of_slices`.
* `SBV`: `sbv_compactness`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology Module
open scoped Distributions ENNReal NNReal

noncomputable section

namespace BV

namespace Euclidean

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

variable {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### The derivative measure -/

/-- **`|Df|(Ω) = V(f, Ω)`**: the total variation measure of the distributional derivative has
total mass `V(f, Ω)`. -/
theorem totalVariation_univ_eq_variation (hf : MemBV Ω f) :
    totalVariation Ω f univ = variation Ω f :=
  hf.totalVariation_univ_eq_variation

/-- **Polar decomposition** `Df = ν |Df|` with `|ν| = 1` `|Df|`-a.e. -/
theorem exists_polar (hf : MemBV Ω f) :
    ∃ ν : Ω → (ℝⁿ →L[ℝ] ℝ), Measurable ν ∧ (∀ᵐ x ∂(totalVariation Ω f), ‖ν x‖ = 1) ∧
      ∀ (v : ℝⁿ) {A : Set Ω}, MeasurableSet A →
        lineDerivMeasure Ω f v A = ∫ x in A, ν x v ∂(totalVariation Ω f) :=
  hf.exists_polar

/-- **Lebesgue decomposition** `|Df|(Ω) = ∫ |∇f| + |D^s f|(Ω)`. -/
theorem variation_eq_lintegral_add (hf : MemBV Ω f) :
    variation Ω f = ∫⁻ x, ‖derivDensity Ω f x‖ₑ ∂(Opens.leb Ω) +
      (derivSing Ω f).variation (V := ℝⁿ →L[ℝ] ℝ) Set.univ :=
  hf.variation_eq_lintegral_add

/-- **`W^{1,1} ⊆ SBV`.** -/
theorem isSBV_of_isW11 (hf : IsW11 Ω f) : IsSBV Ω f := hf.isSBV

/-! ### Approximation and compactness -/

/-- **Strict approximation** by smooth functions (Anzellotti–Giaquinta). -/
theorem exists_strict_approx_seq (hf : MemBV Ω f) :
    ∃ g : ℕ → ℝⁿ → ℝ, (∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k) Ω) ∧
      (∀ k, MemBV Ω (g k)) ∧
      Tendsto (fun k ↦ ∫ x in Ω, ‖g k x - f x‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ variation Ω (g k)) atTop (𝓝 (variation Ω f)) :=
  hf.exists_strict_approx_seq

/-- **Compactness**: a bounded sequence in `BV(Ω)` has a subsequence converging in `L¹_loc`
to some `g ∈ BV(Ω)`, with `‖g‖ ≤ M`. -/
theorem exists_subseq_tendsto (u : ℕ → BVSpace Ω) {M : ℝ} (hM : ∀ k, ‖u k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : BVSpace Ω), StrictMono φ ∧ ‖g‖ ≤ M ∧ ∀ K : Set ℝⁿ, IsCompact K →
      K ⊆ Ω → Tendsto (fun k ↦ ∫ x in K, |BVSpace.toLp (u (φ k)) x - BVSpace.toLp g x|)
        atTop (𝓝 0) :=
  BVSpace.exists_subseq_tendsto u hM

/-- **Approximate differentiability** of `BV` functions a.e. -/
theorem ae_approxDifferentiable (hf : MemBV Ω f) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set ℝⁿ)),
      Tendsto (fun r : ℝ ↦ (⨍ y in closedBall x r,
        |f y - f x - derivDensityExt Ω f x (y - x)|) / r) (𝓝[>] 0) (𝓝 0) :=
  hf.ae_approxDifferentiable

/-! ### Inequalities -/

/-- **Sobolev–Poincaré inequality on balls**, `p = n/(n-1)`. -/
theorem exists_eLpNorm_sub_setAverage_ball_le (hn : 2 ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {Ω : Opens ℝⁿ} {f : ℝⁿ → ℝ}, MemBV Ω f → ∀ {x : ℝⁿ} {r : ℝ}, 0 < r →
      ball x r ⊆ Ω →
      eLpNorm ((ball x r).indicator fun y ↦ f y - ⨍ z in ball x r, f z)
          (NNReal.conjExponent n) volume ≤
        C * variation (⟨ball x r, isOpen_ball⟩ : Opens ℝⁿ) f :=
  BV.exists_eLpNorm_sub_setAverage_ball_le (holderConjugate hn)

/-- **Relative isoperimetric inequality** in balls. -/
theorem relative_isoperimetric (hn : 2 ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {A : Set ℝⁿ}, MeasurableSet A → ∀ (x : ℝⁿ) {r : ℝ}, 0 < r →
      min (volume (A ∩ ball x r)) (volume (ball x r \ A)) ^ (1 / (NNReal.conjExponent n : ℝ)) ≤
        C * perimeter (⟨ball x r, isOpen_ball⟩ : Opens ℝⁿ) A :=
  BV.relative_isoperimetric (holderConjugate hn)

/-! ### Coarea formula -/

/-- **Coarea formula** `V(f, Ω) = ∫ P({f > t}, Ω) dt`. -/
theorem variation_eq_lintegral_perimeter_superlevel (hf : Measurable f)
    (hfi : IntegrableOn f Ω) :
    variation Ω f = ∫⁻ t : ℝ, perimeter Ω {x | t < f x} :=
  BV.variation_eq_lintegral_perimeter_superlevel hf hfi

/-! ### Sets of finite perimeter (De Giorgi, Federer) -/

variable {A : Set (EuclideanSpace ℝ (Fin n))}

/-- **Blow-up**: at `x ∈ ∂*A`, the dilations `(A - x)/r` converge in `L¹_loc` to the half space
`{ν_A(x) · y > 0}`. -/
theorem blowup_tendsto_halfSpace (hn : 2 ≤ n) (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : ℝⁿ}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) (R : ℝ) :
    Tendsto (fun r : ℝ ↦ volume (symmDiff (blowupSet A x r)
        {y | 0 < reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x y} ∩ ball 0 R))
      (𝓝[>] 0) (𝓝 0) :=
  BV.blowup_tendsto_halfSpace hA hf hx (holderConjugate hn) R

/-- **De Giorgi**: the reduced boundary is countably `(n-1)`-rectifiable. -/
theorem reducedBoundary_isCountablyRectifiable (hn : 2 ≤ n) (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    IsCountablyRectifiable (reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) :=
  BV.reducedBoundary_isCountablyRectifiable hA hf (holderConjugate hn)

/-- **De Giorgi's structure theorem** `|D1_A| = 𝓗^{n-1} ⌞ ∂*A`. -/
theorem varPush_eq_restrict (hn : 2 ≤ n) (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) =
      (𝓗[n - 1] : Measure ℝⁿ).restrict (reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) := by
  rw [varPush_eq_smul_restrict hA hf (holderConjugate hn), restrict_normalizedHausdorff]

/-- **Gauss–Green formula** `∫_A ∂_v ψ = -∫_{∂*A} ψ ⟨ν_A, v⟩ d𝓗^{n-1}` (`ν_A` the inner normal). -/
theorem gaussGreen (hn : 2 ≤ n) (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) (ψ : 𝓓(Ω, ℝ)) (v : ℝⁿ) :
    ∫ y in A, lineDeriv ℝ ψ y v =
      -∫ y in reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)),
          ψ y * reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) y v ∂𝓗[n - 1] := by
  rw [BV.gaussGreen hA hf (holderConjugate hn) ψ v, setIntegral_normalizedHausdorff,
    smul_eq_mul]

/-- **Federer**: `∂*A ⊆ A^{1/2}` and `𝓗^{n-1}(A^{1/2} ∖ ∂*A) = 0`. -/
theorem federer (hn : 2 ≤ n) (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) ⊆
        {x | x ∈ (Ω : Set ℝⁿ) ∧ HasDensity (1 / 2) A x} ∧
      (𝓗[n - 1] : Measure ℝⁿ)
        ({x | x ∈ (Ω : Set ℝⁿ) ∧ HasDensity (1 / 2) A x} \
          reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) = 0 := by
  obtain ⟨h1, h2⟩ := BV.federer hA hf (holderConjugate hn)
  exact ⟨h1, normalizedHausdorff_eq_zero_iff.2 h2⟩

/-! ### Fine properties of `BV` functions -/

/-- **Federer–Vol'pert**: for `f ∈ BV(Ω)`, `S_f` is countably rectifiable up to a `𝓗^{n-1}`-null
set, and `𝓗^{n-1}(S_f ∖ J_f) = 0`. -/
theorem federerVolpert (hn : 2 ≤ n) (hf : Measurable f) (hfBV : MemBV Ω f) :
    ∃ R : Set ℝⁿ, IsCountablyRectifiable R ∧
      (𝓗[n - 1] : Measure ℝⁿ) (((Ω : Set ℝⁿ) ∩ approxDiscSet f) \ R) = 0 ∧
      (𝓗[n - 1] : Measure ℝⁿ) (((Ω : Set ℝⁿ) ∩ approxDiscSet f) \ jumpSet f) = 0 := by
  obtain ⟨R, hR, h1⟩ := hfBV.exists_rectifiable_approxDiscSet hf (holderConjugate hn)
  exact ⟨R, hR, normalizedHausdorff_eq_zero_iff.2 h1, normalizedHausdorff_eq_zero_iff.2
    (hfBV.hausdorff_approxDiscSet_diff_jumpSet hf (holderConjugate hn))⟩

/-- **Besicovitch–Federer projection theorem** (codimension one): if `A` is purely
`(n-1)`-unrectifiable with `𝓗^{n-1}(A) < ∞`, then its orthogonal projection onto `v^⊥` is
`𝓗^{n-1}`-null for almost every `v ∈ ℝⁿ`. -/
theorem besicovitchFederer (hn : 2 ≤ n) (hA : MeasurableSet A)
    (hfin : (𝓗[n - 1] : Measure ℝⁿ) A ≠ ∞) (hpu : IsPurelyUnrectifiable (n - 1) A) :
    ∀ᵐ v : ℝⁿ, (𝓗[n - 1] : Measure ℝⁿ) (projOrth v '' A) = 0 := by
  have hpu' : IsPurelyUnrectifiable (finrank ℝ ℝⁿ - 1) A := by
    rwa [finrank_euclideanSpace_fin]
  filter_upwards [ae_hausdorffMeasure_projOrth_eq_zero (holderConjugate hn) hA
    (normalizedHausdorff_ne_top_iff.1 hfin) hpu'] with v hv
  exact normalizedHausdorff_eq_zero_iff.2 hv

/-- **At `𝓗^{n-1}`-a.e. point of `S_f`**, `f` has the finite one-sided limits `f⁺ > f⁻`, with
respect to the normal `ν_f`, the polar density of `Df`. -/
theorem ae_isApproxJump (hn : 2 ≤ n) (hf : Measurable f) (hfBV : MemBV Ω f) :
    ∀ᵐ x ∂(𝓗[n - 1] : Measure ℝⁿ), x ∈ (Ω : Set ℝⁿ) → x ∈ approxDiscSet f →
      IsApproxJump f x (apLimsup f x) (apLiminf f x) (polarExt Ω f x) ∧
        apLiminf f x < apLimsup f x :=
  ae_normalizedHausdorff_iff.2 (hfBV.ae_isApproxJump hf (holderConjugate hn))

/-- **`|Df| ≪ 𝓗^{n-1}`**. -/
theorem varPush_eq_zero_of_normalizedHausdorff_eq_zero (hn : 2 ≤ n) (hf : Measurable f)
    (hfBV : MemBV Ω f) {B : Set ℝⁿ} (hH : (𝓗[n - 1] : Measure ℝⁿ) B = 0) :
    varPush Ω f B = 0 :=
  hfBV.varPush_eq_zero_of_hausdorff_eq_zero hf (holderConjugate hn)
    (normalizedHausdorff_eq_zero_iff.1 hH)

/-- **The jump part of `Df`**: `D_v f ⌞ S_f = (f⁺ - f⁻) ⟨ν_f, v⟩ 𝓗^{n-1} ⌞ S_f`. -/
theorem lineDerivMeasure_jump (hn : 2 ≤ n) (hf : Measurable f) (hfBV : MemBV Ω f) (v : ℝⁿ)
    {B : Set ℝⁿ} (hB : MeasurableSet B) (hBS : B ⊆ (Ω : Set ℝⁿ) ∩ approxDiscSet f) :
    lineDerivMeasure Ω f v (Subtype.val ⁻¹' B) =
      ∫ x in B, (apLimsup f x - apLiminf f x) * polarExt Ω f x v ∂𝓗[n - 1] := by
  rw [hfBV.lineDerivMeasure_jump hf (holderConjugate hn) v hB hBS,
    setIntegral_normalizedHausdorff, smul_eq_mul]

/-! ### The chain rule -/

/-- **Composition with a Lipschitz function**: for `φ` `K`-Lipschitz with `φ 0 = 0`,
`φ ∘ f ∈ BV(Ω)` and `|D(φ ∘ f)| ≤ K |Df|`. -/
theorem comp_lipschitz {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (h0 : φ 0 = 0)
    (hf : Measurable f) (hfBV : MemBV Ω f) :
    MemBV Ω (φ ∘ f) ∧ totalVariation Ω (φ ∘ f) ≤ (K : ℝ≥0∞) • totalVariation Ω f :=
  ⟨hfBV.comp_lipschitz hφ h0 hf, totalVariation_comp_lipschitz_le hφ h0 hf hfBV⟩

/-- **Vol'pert's chain rule**: for `f ∈ BV(Ω)` and `φ` Lipschitz,
`D(φ ∘ f) = φ'(f̃) Df ⌞ (Ω ∖ S_f) + (φ(f⁺) - φ(f⁻)) ν_f 𝓗^{n-1} ⌞ S_f`. If `|Ω| = ∞` one needs
`φ 0 = 0`, for `φ ∘ f` to be integrable. -/
theorem chainRule (hn : 2 ≤ n) (hf : Measurable f) (hfBV : MemBV Ω f) {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (h0 : φ 0 = 0 ∨ volume (Ω : Set ℝⁿ) ≠ ∞) (v : ℝⁿ) {B : Set ℝⁿ}
    (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ f) v (Subtype.val ⁻¹' B) =
      ∫ x in B ∩ ((Ω : Set ℝⁿ) \ approxDiscSet f),
          deriv φ (apLiminf f x) * polarExt Ω f x v ∂(varPush Ω f) +
        ∫ x in B ∩ ((Ω : Set ℝⁿ) ∩ approxDiscSet f),
          (φ (apLimsup f x) - φ (apLiminf f x)) * polarExt Ω f x v ∂𝓗[n - 1] := by
  rw [BV.lineDerivMeasure_comp_eq hf hfBV (holderConjugate hn) hφ h0 v hB,
    setIntegral_normalizedHausdorff, smul_eq_mul]

/-- The chain rule as an averaged superposition: `D(φ ∘ f) = φ̂ Df`, where `φ̂` is the difference
quotient of `φ` between `f⁻` and `f⁺`, and `φ'(f̃)` where the two agree. -/
theorem chainRule_superposition (hn : 2 ≤ n) (hf : Measurable f) (hfBV : MemBV Ω f)
    {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (h0 : φ 0 = 0 ∨ volume (Ω : Set ℝⁿ) ≠ ∞) (v : ℝⁿ) {B : Set ℝⁿ} (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ f) v (Subtype.val ⁻¹' B) =
      ∫ x in B, dslope φ (apLiminf f x) (apLimsup f x) * polarExt Ω f x v ∂(varPush Ω f) :=
  BV.lineDerivMeasure_comp_eq_dslope hf hfBV (holderConjugate hn) hφ h0 v hB

/-- **`∇(φ ∘ f) = φ'(f) ∇f`** a.e. -/
theorem derivDensity_comp (hn : 2 ≤ n) (hf : Measurable f) (hfBV : MemBV Ω f) {φ : ℝ → ℝ}
    {K : ℝ≥0} (hφ : LipschitzWith K φ) (h0 : φ 0 = 0 ∨ volume (Ω : Set ℝⁿ) ≠ ∞) :
    ∀ᵐ x ∂(Opens.leb Ω), derivDensity Ω (φ ∘ f) x = deriv φ (f x) • derivDensity Ω f x :=
  BV.derivDensity_comp_ae hf hfBV (holderConjugate hn) hφ h0

/-- **`D^c(φ ∘ f) = φ'(f̃) D^c f`**. -/
theorem derivCantor_comp (hn : 2 ≤ n) (hf : Measurable f) (hfBV : MemBV Ω f) {φ : ℝ → ℝ}
    {K : ℝ≥0} (hφ : LipschitzWith K φ) (h0 : φ 0 = 0 ∨ volume (Ω : Set ℝⁿ) ≠ ∞) {A : Set Ω}
    (hA : MeasurableSet A) (v : ℝⁿ) :
    derivCantor Ω (φ ∘ f) A v =
      ∫ x in A, deriv φ (apLiminf f x) * polarDensity Ω f x v
        ∂((derivCantor Ω f).variation (V := ℝⁿ →L[ℝ] ℝ)) :=
  BV.derivCantor_comp_apply_apply hf hfBV (holderConjugate hn) hφ h0 hA v

/-- **`|D^c f|({f̃ ∈ N}) = 0`** for every Lebesgue-null `N ⊆ ℝ`. -/
theorem variation_derivCantor_preimage_eq_zero (hn : 2 ≤ n) (hf : Measurable f)
    (hfBV : MemBV Ω f) {N : Set ℝ} (hN : volume N = 0) :
    (derivCantor Ω f).variation (V := ℝⁿ →L[ℝ] ℝ) {x : Ω | apLiminf f x ∈ N} = 0 :=
  hfBV.variation_derivCantor_preimage_eq_zero hf (holderConjugate hn) hN

/-- **`SBV` is stable under Lipschitz maps**. -/
theorem isSBV_comp (hn : 2 ≤ n) (hf : Measurable f) (hfS : IsSBV Ω f) {φ : ℝ → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (h0 : φ 0 = 0 ∨ volume (Ω : Set ℝⁿ) ≠ ∞) : IsSBV Ω (φ ∘ f) :=
  BV.IsSBV.comp_lipschitz hf hfS.1 (holderConjugate hn) hfS hφ h0

/-! ### Vector-valued functions -/

section Vector

variable {m k : ℕ} {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

local notation "ℝᵐ" => EuclideanSpace ℝ (Fin m)
local notation "ℝᵏ" => EuclideanSpace ℝ (Fin k)

/-- **Polar decomposition** `Du = σ |Du|` for `u ∈ BV(Ω; ℝᵐ)`, with `|σ| = 1` `|Du|`-a.e. Here
`|Du|` is the total variation with respect to the Euclidean (Frobenius) norm of matrices, and `|σ|`
is this norm. -/
theorem exists_polar_vec (hu : MemBVVec Ω u) :
    ∃ σ : Ω → ℝⁿ →L[ℝ] ℝᵐ, Measurable σ ∧ (∀ᵐ x ∂(totalVariationVec Ω u), frobNorm (σ x) = 1) ∧
      ∀ A : Set Ω, MeasurableSet A →
        derivMeasureVec Ω u A = ∫ x in A, σ x ∂(totalVariationVec Ω u) :=
  ⟨_, hu.polarDensityVec_spec.1, hu.polarDensityVec_spec.2.1,
    fun _ hA ↦ hu.polarDensityVec_spec.2.2 hA⟩

/-- **Federer–Vol'pert for `u ∈ BV(Ω; ℝᵐ)`**: `S_u` is countably rectifiable up to a
`𝓗^{n-1}`-null set, and `𝓗^{n-1}(S_u ∖ J_u) = 0`. -/
theorem federerVolpert_vec (hn : 2 ≤ n) (hum : Measurable u) (hu : MemBVVec Ω u) :
    ∃ R : Set ℝⁿ, IsCountablyRectifiable R ∧
      (𝓗[n - 1] : Measure ℝⁿ) (((Ω : Set ℝⁿ) ∩ approxDiscSetVec u) \ R) = 0 ∧
      (𝓗[n - 1] : Measure ℝⁿ) (((Ω : Set ℝⁿ) ∩ approxDiscSetVec u) \ jumpSetVec u) = 0 := by
  obtain ⟨R, hR, h⟩ := hu.exists_rectifiable_approxDiscSetVec (measurable_vcomp hum)
    (holderConjugate hn)
  refine ⟨R, hR, normalizedHausdorff_eq_zero_iff.2 h, normalizedHausdorff_eq_zero_iff.2 ?_⟩
  refine measure_mono_null (fun x hx ↦ ?_)
    (ae_iff.1 (hu.ae_mem_jumpSetVec (measurable_vcomp hum) (holderConjugate hn)))
  exact fun h ↦ hx.2 (h hx.1.1 hx.1.2)

/-- **The jump part of `Du`**: `Du ⌞ S_u = (u⁺ - u⁻) ⊗ ν_u 𝓗^{n-1} ⌞ S_u`. -/
theorem derivMeasureVec_jump (hn : 2 ≤ n) (hum : Measurable u) (hu : MemBVVec Ω u) (v : ℝⁿ)
    {B : Set ℝⁿ} (hB : MeasurableSet B) :
    derivMeasureVec Ω u (Subtype.val ⁻¹' (B ∩ ((Ω : Set ℝⁿ) ∩ approxDiscSetVec u))) v =
      ∫ x in B ∩ ((Ω : Set ℝⁿ) ∩ approxDiscSetVec u),
        jumpNormal u x v • (upperTrace u x - lowerTrace u x) ∂𝓗[n - 1] := by
  rw [hu.derivMeasureVec_jump (measurable_vcomp hum) (holderConjugate hn) v hB,
    setIntegral_normalizedHausdorff]

/-- **`|Du| ⌞ S_u = |u⁺ - u⁻| 𝓗^{n-1} ⌞ S_u`**. -/
theorem varPushVec_restrict_jump (hn : 2 ≤ n) (hum : Measurable u) (hu : MemBVVec Ω u) :
    (varPushVec Ω u).restrict ((Ω : Set ℝⁿ) ∩ approxDiscSetVec u) =
      ((𝓗[n - 1] : Measure ℝⁿ).restrict ((Ω : Set ℝⁿ) ∩ approxDiscSetVec u)).withDensity
        fun x ↦ ‖upperTrace u x - lowerTrace u x‖ₑ := by
  rw [hu.varPushVec_restrict_jump (measurable_vcomp hum) (holderConjugate hn),
    restrict_normalizedHausdorff, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul gaussGreenConst_pos'.le, ofReal_norm]

/-- **Vol'pert's chain rule for vector-valued functions**: for `u ∈ BV(Ω; ℝᵐ)`, `Du = σ |Du|`, and
`φ : ℝᵐ → ℝᵏ` of class `C¹` and Lipschitz, `φ ∘ u ∈ BV(Ω; ℝᵏ)` and
`D(φ ∘ u) = Dφ(ũ) σ |Du| ⌞ (Ω ∖ S_u) + (φ(u⁺) - φ(u⁻)) ⊗ ν_u 𝓗^{n-1} ⌞ S_u`. -/
theorem chainRule_vec (hn : 2 ≤ n) (hum : Measurable u) (hu : MemBVVec Ω u) {φ : ℝᵐ → ℝᵏ}
    {K : ℝ≥0} (hφ1 : ContDiff ℝ 1 φ) (hφ : LipschitzWith K φ)
    (h0 : φ 0 = 0 ∨ volume (Ω : Set ℝⁿ) ≠ ∞) :
    MemBVVec Ω (φ ∘ u) ∧ ∀ (v : ℝⁿ) {B : Set ℝⁿ}, MeasurableSet B →
      derivMeasureVec Ω (φ ∘ u) (Subtype.val ⁻¹' B) v =
        (∫ x in B ∩ ((Ω : Set ℝⁿ) \ approxDiscSetVec u),
          fderiv ℝ φ (vapLim u x) (polarExtVec Ω u x v) ∂(varPushVec Ω u)) +
        ∫ x in B ∩ ((Ω : Set ℝⁿ) ∩ approxDiscSetVec u),
          jumpNormal u x v • (φ (upperTrace u x) - φ (lowerTrace u x)) ∂𝓗[n - 1] := by
  refine ⟨hu.comp_lipschitz_vec (measurable_vcomp hum) hφ h0, fun v {B} hB ↦ ?_⟩
  rw [derivMeasureVec_comp_eq (measurable_vcomp hum) hu (holderConjugate hn) hφ h0 hφ1 v hB,
    setIntegral_normalizedHausdorff]

end Vector

/-! ### Traces and extension on Lipschitz domains -/

section Trace

variable (hΩ : IsLipschitzDomain Ω)
  (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))

include hΩ hb

/-- **The trace**: for `f ∈ BV(Ω)`, `Ω` a bounded Lipschitz domain, at `𝓗^{n-1}`-a.e. `x ∈ ∂Ω` the
mean of `1_Ω |f - tr f(x)|` over `B_r(x)` tends to zero as `r → 0`. -/
theorem ae_hasTrace (hn : 2 ≤ n) (hf : Measurable f) (hfBV : MemBV Ω f) :
    ∀ᵐ x ∂(𝓗[n - 1] : Measure ℝⁿ), x ∈ frontier (Ω : Set ℝⁿ) →
      Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r,
        (Ω : Set ℝⁿ).indicator (fun y ↦ |f y - traceOn Ω f x|) y) (𝓝[>] 0) (𝓝 0) := by
  have h := hΩ.ae_hasTrace hb (holderConjugate hn) hf hfBV
  rw [ae_normalizedHausdorff_iff]
  rw [ae_iff] at h ⊢
  refine measure_mono_null (fun x hx ↦ ?_) h
  rw [mem_ofPred_eq] at hx ⊢
  refine fun hc ↦ hx fun hxf ↦ (hc hxf).congr fun r ↦ ?_
  congr 1
  funext y
  by_cases hy : y ∈ (Ω : Set ℝⁿ) <;> simp [hy]

/-- **The trace operator `BV(Ω) → L¹(∂Ω)` is bounded.** -/
theorem exists_lintegral_trace_le (hn : 2 ≤ n) : ∃ C : ℝ≥0, ∀ {f : ℝⁿ → ℝ}, Measurable f →
    MemBV Ω f → ∫⁻ x in frontier (Ω : Set ℝⁿ), ‖traceOn Ω f x‖ₑ ∂𝓗[n - 1] ≤
      C * ((∫⁻ x in (Ω : Set ℝⁿ), ‖f x‖ₑ) + variation Ω f) := by
  obtain ⟨C, hC⟩ := hΩ.exists_lintegral_trace_le hb (holderConjugate hn)
  refine ⟨(gaussGreenConst ℝⁿ).toNNReal * C, fun {f} hf hfBV ↦ ?_⟩
  rw [setLIntegral_normalizedHausdorff,
    ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (hC hf hfBV) _

/-- **Gauss–Green formula for `f ∈ BV(Ω)`**, `Ω` a bounded Lipschitz domain with inner normal `ν_Ω`:
`∫_Ω f ∂_v ψ = - ∫_Ω ψ dDf·v - ∫_{∂Ω} ψ (tr f) ν_Ω·v d𝓗^{n-1}` for all `ψ ∈ C_c^∞(ℝⁿ)`. -/
theorem gaussGreen_trace (hn : 2 ≤ n) (hf : Measurable f) (hfBV : MemBV Ω f)
    (ψ : 𝓓((⊤ : Opens ℝⁿ), ℝ)) (v : ℝⁿ) :
    ∫ y in (Ω : Set ℝⁿ), f y * lineDeriv ℝ ψ y v =
      -(∫ y, ψ y * polarExt Ω f y v ∂(varPush Ω f)) -
        ∫ y in frontier (Ω : Set ℝⁿ), ψ y * (traceOn Ω f y *
          reducedNormal ⊤ ((Ω : Set ℝⁿ).indicator fun _ ↦ (1 : ℝ)) y v) ∂𝓗[n - 1] := by
  rw [hΩ.gaussGreen hb (holderConjugate hn) hf hfBV ψ v, setIntegral_normalizedHausdorff,
    smul_eq_mul]

/-- **Extension by zero**: `f 1_Ω ∈ BV(ℝⁿ)` and `|D(f 1_Ω)| = |Df| + |tr f| 𝓗^{n-1} ⌞ ∂Ω`. -/
theorem varPush_indicator (hn : 2 ≤ n) (hf : Measurable f) (hfBV : MemBV Ω f) :
    MemBV ⊤ ((Ω : Set ℝⁿ).indicator f) ∧
      varPush ⊤ ((Ω : Set ℝⁿ).indicator f) = varPush Ω f +
        ((𝓗[n - 1] : Measure ℝⁿ).restrict (frontier (Ω : Set ℝⁿ))).withDensity
          fun x ↦ ‖traceOn Ω f x‖ₑ := by
  refine ⟨hfBV.indicator_of_isLipschitzDomain hΩ hb, ?_⟩
  rw [hΩ.varPush_indicator_eq hb (holderConjugate hn) hf hfBV, restrict_normalizedHausdorff]

/-- **Bounded Lipschitz domains are `BV` extension domains**: there is a bounded linear operator
`T : BV(Ω) → BV(ℝⁿ)` with `T f = f` in `Ω` and `|D(T f)|(∂Ω) = 0`. -/
theorem exists_extension (hn : 2 ≤ n) :
    ∃ (T : (ℝⁿ → ℝ) →ₗ[ℝ] (ℝⁿ → ℝ)) (C : ℝ≥0), ∀ f : ℝⁿ → ℝ, Measurable f → MemBV Ω f →
      Measurable (T f) ∧ MemBV ⊤ (T f) ∧ (∀ y ∈ Ω, T f y = f y) ∧
        (∫⁻ x, ‖T f x‖ₑ) + variation ⊤ (T f) ≤
          C * ((∫⁻ x in (Ω : Set ℝⁿ), ‖f x‖ₑ) + variation Ω f) ∧
        varPush ⊤ (T f) (frontier (Ω : Set ℝⁿ)) = 0 := by
  obtain ⟨T, C, hT⟩ := hΩ.exists_extension hb (holderConjugate hn)
  refine ⟨T, C, fun f hf hfBV ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT f hf hfBV
  refine ⟨h1, h2, h3, ?_, h5⟩
  rw [bvNorm, bvNorm, Opens.coe_top, Measure.restrict_univ] at h4
  exact h4

end Trace

/-! ### The region above a Lipschitz graph -/

section Subgraph

variable {e : EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}

/-- **Gauss–Green formula for the region above a Lipschitz graph** `Γ = lipGraph e g`:
`∫_{h > 0} ∂_v ψ = - ∫_Γ ψ ⟨ν_Γ, v⟩ d𝓗^{n-1}` for smooth `ψ` with compact support, with
`h = graphHeight e g` and the unit normal `ν_Γ = graphNormal e g` pointing into `{h > 0}`. -/
theorem gaussGreen_subgraph (hn : 2 ≤ n) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {ψ : ℝⁿ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (v : ℝⁿ) :
    ∫ y in {x | 0 < graphHeight e g x}, lineDeriv ℝ ψ y v =
      -∫ y in lipGraph e g, ψ y * inner ℝ (graphNormal e g y) v ∂𝓗[n - 1] := by
  rw [BV.gaussGreen_subgraph (holderConjugate hn) he hg hψ hψc v, setIntegral_normalizedHausdorff,
    smul_eq_mul]

/-- **Area formula for a Lipschitz graph in a chart**: for a transversal unit vector `ξ` there is a
measure preserving homeomorphism `Ψ : ℝ^{n-1} × ℝ → ℝⁿ` moving along `ξ` in the second variable,
with `Ψ(y, t)` above the graph iff `t > 0`, such that the image of Lebesgue measure under
`y ↦ Ψ(y, 0)` is `⟨ν_Γ, ξ⟩ 𝓗^{n-1} ⌞ Γ`. -/
theorem exists_graphChart_map (hn : 2 ≤ n) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {ξ : ℝⁿ}
    (hξ : ‖ξ‖ = 1) (htr : IsTransversal e L ξ) :
    ∃ Ψ : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ≃ₜ ℝⁿ, MeasurePreserving Ψ ∧
      (∀ y t s, Ψ (y, t) + s • ξ = Ψ (y, t + s)) ∧
      (∀ q, 0 < graphHeight e g (Ψ q) ↔ 0 < q.2) ∧
      volume.map (fun y ↦ Ψ (y, 0)) = ((𝓗[n - 1] : Measure ℝⁿ).restrict (lipGraph e g)).withDensity
        fun x ↦ ENNReal.ofReal (inner ℝ (graphNormal e g x) ξ) := by
  obtain ⟨J, hJ⟩ := exists_isometry_orthogonal (v := ξ) hξ (m := n - 1) (by simp; omega)
  obtain ⟨Ψ, -, -, hmp, hadd, hsign, -⟩ := exists_graphChart he hg hξ htr J hJ
    (by simp only [finrank_euclideanSpace_fin]; omega)
  refine ⟨Ψ, hmp, hadd, fun q ↦ (hsign q).1, ?_⟩
  rw [map_graphChart (holderConjugate hn) he hg hξ htr Ψ hmp hadd fun q ↦ (hsign q).1,
    normalizedHausdorff_eq_smul, Measure.restrict_smul, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul gaussGreenConst_pos'.le]

end Subgraph

/-! ### Slicing -/

section Slicing

variable {m : ℕ} (hm : m + 1 = n) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
  (J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (hJ : ∀ y, inner ℝ (J y) v = 0)

/-- **Almost every slice `t ↦ f (J y + t v)` of `f ∈ BV(Ω)` is a `BV` function of one variable.** -/
theorem ae_memBV_slice (hf : Measurable f) (hfBV : MemBV Ω f) :
    ∀ᵐ y, MemBV (lineSlice hm hv J hJ Ω y) fun t ↦ f (J y + t • v) :=
  hfBV.ae_memBV_slice (measurePreserving_dirEquiv J hv hJ _) hf

/-- **Disintegration of the derivative**: `D_v f (B) = ∫ Df^y (B^y) dy` for Borel sets `B`, where
`f^y (t) = f (J y + t v)`. -/
theorem lineDerivMeasure_eq_integral_slice (hf : Measurable f) (hfBV : MemBV Ω f) {B : Set ℝⁿ}
    (hB : MeasurableSet B) : lineDerivMeasure Ω f v (Subtype.val ⁻¹' B) =
      ∫ y, lineDerivMeasure (lineSlice hm hv J hJ Ω y) (fun t ↦ f (J y + t • v)) 1
        (Subtype.val ⁻¹' {t | J y + t • v ∈ B}) := by
  have hΦ := measurePreserving_dirEquiv J hv hJ (by simpa using hm)
  have h := (hfBV.integral_slice_deriv hΦ hf hB).2
  rw [sliceDir_dirEquiv] at h
  rw [hfBV.lineDerivMeasure_preimage v hB, ← h]
  refine integral_congr_ae ?_
  filter_upwards [hfBV.ae_memBV_slice hΦ hf] with y hy
  exact (hy.lineDerivMeasure_preimage 1 (measurableSet_slicePreimage hB y)).symm

/-- **Disintegration of the total variation**: `∫_B |ν_f v| d|Df| = ∫ |Df^y| (B^y) dy`. -/
theorem lintegral_varPush_slice (hf : Measurable f) (hfBV : MemBV Ω f) {B : Set ℝⁿ}
    (hB : MeasurableSet B) :
    ∫⁻ y, varPush (lineSlice hm hv J hJ Ω y) (fun t ↦ f (J y + t • v)) {t | J y + t • v ∈ B} =
      ∫⁻ z in B, ‖polarExt Ω f z v‖ₑ ∂(varPush Ω f) := by
  have hΦ := measurePreserving_dirEquiv J hv hJ (by simpa using hm)
  have h := (hfBV.lintegral_sliceVar hΦ hf hB).2
  rw [sliceDir_dirEquiv] at h
  exact h

/-- **The absolutely continuous part of the slices**: `∇(f^y) (t) = ∇f (J y + t v) v`. -/
theorem ae_derivDensity_slice (hf : Measurable f) (hfBV : MemBV Ω f) :
    ∀ᵐ y, ∀ᵐ t : ℝ, derivDensityExt (lineSlice hm hv J hJ Ω y) (fun t ↦ f (J y + t • v)) t 1 =
      derivDensityExt Ω f (J y + t • v) v := by
  have h := hfBV.ae_derivDensity_slice (measurePreserving_dirEquiv J hv hJ (by simpa using hm)) hf
  rw [sliceDir_dirEquiv] at h
  exact h

end Slicing

/-- **Characterization of `BV` by slices**: `f ∈ L¹(Ω)` is in `BV(Ω)` if for each vector `v` of a
basis of unit vectors `∫ V(f^y, Ω^y) dy < ∞`, with `f^y (t) = f (J y + t v)` and `J` an isometry
onto `v^⊥`. -/
theorem memBV_of_slices {m : ℕ} (hm : m + 1 = n) {ι : Type*} [Finite ι] (b : Basis ι ℝ ℝⁿ)
    (hb : ∀ i, ‖b i‖ = 1) (J : ι → EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] ℝⁿ)
    (hJ : ∀ i y, inner ℝ (J i y) (b i) = 0) (hf : IntegrableOn f Ω)
    (h : ∀ i, ∫⁻ y, variation (lineSlice hm (hb i) (J i) (hJ i) Ω y)
      (fun t ↦ f (J i y + t • b i)) < ∞) : MemBV Ω f :=
  BV.memBV_of_slices b hf fun i ↦ ⟨lineEquiv hm (hb i) (J i) (hJ i),
    measurePreserving_dirEquiv _ _ _ _, sliceDir_dirEquiv _ _ _ _, h i⟩

/-! ### `SBV` -/

/-- **Ambrosio's compactness theorem** in `SBV`: for `|Ω| < ∞`, `q > 1`, a sequence `f k ∈ SBV(Ω)`
with `|f k| ≤ M`, `∫_Ω |∇f k|^q ≤ C₁` and `𝓗^{n-1}(S_{f k}) ≤ C₂` has a subsequence converging in
`L¹_loc(Ω)` to some `g ∈ SBV(Ω)`, `|g| ≤ M`, with `𝓗^{n-1}(S_g) ≤ liminf 𝓗^{n-1}(S_{f k})`. -/
theorem sbv_compactness (hn : 2 ≤ n) (hΩ : volume (Ω : Set ℝⁿ) ≠ ∞) {q : ℝ} (hq : 1 < q)
    {M : ℝ} {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ∞) (hC₂ : C₂ ≠ ∞) {f : ℕ → ℝⁿ → ℝ}
    (hfm : ∀ k, Measurable (f k)) (hS : ∀ k, IsSBV Ω (f k)) (hM : ∀ k x, |f k x| ≤ M)
    (hgrad : ∀ k, ∫⁻ x in (Ω : Set ℝⁿ), ‖derivDensityExt Ω (f k) x‖ₑ ^ q ≤ C₁)
    (hjump : ∀ k, (𝓗[n - 1] : Measure ℝⁿ) (Subtype.val '' approxDiscSetIn Ω (f k)) ≤ C₂) :
    ∃ (φ : ℕ → ℕ) (g : ℝⁿ → ℝ), StrictMono φ ∧ Measurable g ∧ (∀ x, |g x| ≤ M) ∧
      IsSBV Ω g ∧ (∀ K, IsCompact K → K ⊆ Ω →
        Tendsto (fun k ↦ ∫⁻ x in K, ‖f (φ k) x - g x‖ₑ) atTop (𝓝 0)) ∧
      (𝓗[n - 1] : Measure ℝⁿ) (Subtype.val '' approxDiscSetIn Ω g) ≤
        liminf (fun k ↦ (𝓗[n - 1] : Measure ℝⁿ)
          (Subtype.val '' approxDiscSetIn Ω (f (φ k)))) atTop := by
  set c := ENNReal.ofReal (gaussGreenConst ℝⁿ)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 gaussGreenConst_pos').ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hH : ∀ B : Set ℝⁿ, (𝓗[n - 1] : Measure ℝⁿ) B =
      c * μH[((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ)] B := normalizedHausdorff_apply
  have hC : C₁ + C₂ / c ≠ ∞ := ENNReal.add_ne_top.2 ⟨hC₁, ENNReal.div_ne_top hC₂ hc0⟩
  obtain ⟨φ, g, hφ, hgm, hgM, hgS, hlim, hjg⟩ := exists_subseq_tendsto_isSBV (holderConjugate hn)
    hΩ hq hC hfm hS hM (fun k ↦ (hgrad k).trans le_self_add) (fun k ↦ by
      refine le_add_left ((ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)).2 ?_)
      rw [mul_comm, ← hH]; exact hjump k)
  refine ⟨φ, g, hφ, hgm, hgM, hgS, hlim, ?_⟩
  simp only [hH]
  rw [ENNReal.liminf_const_mul_of_ne_top hct]
  exact mul_le_mul_right hjg c

end Euclidean

end BV
