/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Showcase.Bridge

/-!
# Glossary, part 1: Hausdorff measure, variation, and the derivative measure

For each notion of the library `BV` used in `BV/Main.lean` that concerns the distributional
derivative of a `BV` function, a theorem characterizing it in plain Mathlib terms (and in terms
of the definitions of `Showcase/Statements.lean` and of earlier entries). The setting is that of
`BV/Main.lean`: `ℝⁿ = EuclideanSpace ℝ (Fin n)` with Lebesgue measure and an open set
`Ω : Opens ℝⁿ`. Measures "on `Ω`" live on the subtype `Ω`; a point `x : Ω` is coerced to `↑x : ℝⁿ`.

Linear forms `ℝⁿ →L[ℝ] ℝ` carry the operator norm, which is the Euclidean norm of the dual
vector. Test functions `𝓓(Ω, F)` are Mathlib's smooth compactly supported functions with support
in `Ω`.

## Main declarations

* `normalizedHausdorff_eq`: `𝓗[k] = μHE[k] = (ω_k / 2^k) μH[k]`.
* `variation_eq`: the total variation `V(f, Ω) = sup {∫ f div φ : φ ∈ 𝓓(Ω, ℝⁿ), |φ| ≤ 1}`.
* `memBV_iff`: `f ∈ BV(Ω)` iff `f ∈ L¹(Ω)` and `V(f, Ω) < ∞`.
* `perimeter_eq`: `P(A, Ω) = V(1_A, Ω)`.
* `lineDerivMeasure_eq_iff`, `lineDerivMeasure_of_not_memBV`: the signed measure `D_v f`.
* `derivMeasure_apply`: the vector measure `Df`, `Df(A)(v) = D_v f(A)`.
* `totalVariation_eq`, `eq_totalVariation_iff`: `|Df|`, the total variation measure of
  `Df`, determined by `|Df|(U) = V(f, U)` for open `U ⊆ Ω`.
* `varPush_eq`: `|Df|` as a measure on `ℝⁿ`.
* `polarDensity_spec`, `polarDensity_unique`: the polar decomposition `Df = ν |Df|`.
* `polarExt_apply`: `ν` extended by `0` to `ℝⁿ`.
* `Opens.leb_apply`: Lebesgue measure on the subtype `Ω`.
* `derivMeasure_eq_derivDensity_add_derivSing`, `derivDensity_unique`: the Lebesgue
  decomposition `Df = ∇f L^n + D^s f`.
* `derivDensityExt_apply`: `∇f` extended by `0` to `ℝⁿ`.
* `approxDiscSetIn_eq`, `derivCantor_eq`: the Cantor part `D^c f = D^s f ⌞ (Ω ∖ S_f)`.
* `isSBV_iff`, `isW11_iff`: the classes `SBV(Ω)` and `W^{1,1}(Ω)`.
* `BVSpace.range_toLp`, `BVSpace.norm_eq`: the Banach space `BV(Ω)`.
-/

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal Distributions

noncomputable section

namespace Showcase.Glossary

open BV

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-! ### Hausdorff measure, variation, perimeter -/

/-- **`𝓗[k]`, the `k`-dimensional Hausdorff measure**, normalized so that it agrees with Lebesgue
measure on `ℝᵏ`. It is Mathlib's Euclidean Hausdorff measure `μHE[k]`, i.e. Mathlib's Hausdorff
measure `μH[k]` multiplied by `ω_k / 2^k`, where `ω_k` is the volume of the unit ball of `ℝᵏ`. -/
theorem normalizedHausdorff_eq (X : Type*) [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (k : ℕ) :
    (𝓗[k] : Measure X) = μHE[k] ∧
      (𝓗[k] : Measure X) =
        ENNReal.ofReal ((volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal / 2 ^ k) • μH[k] :=
  ⟨(Showcase.euclideanHausdorffMeasure_eq X k).symm, rfl⟩

/-- **`V(f, Ω)`, the total variation** of `f` in `Ω`:
`V(f, Ω) = sup {∫ f div φ : φ ∈ C_c^∞(Ω; ℝⁿ), |φ| ≤ 1} ∈ [0, ∞]`. It agrees with
`Showcase.totalVariation`, where test fields are described by hand. -/
theorem variation_eq (f : ℝⁿ → ℝ) :
    variation Ω f = ⨆ (φ : 𝓓(Ω, ℝⁿ)) (_ : ∀ x, ‖φ x‖ ≤ 1),
        ENNReal.ofReal (∫ x, f x * Showcase.divergence φ x) ∧
      variation Ω f = Showcase.totalVariation Ω f := by
  refine ⟨?_, (Showcase.totalVariation_eq_variation Ω.isOpen f).symm⟩
  simp only [Showcase.divergence_eq]
  rfl

/-- **`f ∈ BV(Ω)`**: `f` is integrable on `Ω` and `V(f, Ω) < ∞`. -/
theorem memBV_iff (f : ℝⁿ → ℝ) :
    (MemBV Ω f ↔ IntegrableOn f Ω ∧ variation Ω f < ∞) ∧ (MemBV Ω f ↔ Showcase.IsBV Ω f) :=
  ⟨Iff.rfl, (Showcase.isBV_iff Ω.isOpen f).symm⟩

/-- **`P(A, Ω)`, the perimeter** of `A` in `Ω`: the total variation of the indicator function,
`P(A, Ω) = V(1_A, Ω)`. -/
theorem perimeter_eq (A : Set ℝⁿ) :
    BV.perimeter Ω A = variation Ω (A.indicator fun _ ↦ 1) ∧
      BV.perimeter Ω A = Showcase.perimeter Ω A :=
  ⟨rfl, (Showcase.perimeter_eq Ω.isOpen A).symm⟩

/-! ### The derivative measure -/

/-- **`D_v f`, the distributional derivative of `f` in direction `v`**, a finite signed measure on
`Ω`. For `f ∈ BV(Ω)` it is characterized by integration by parts against test functions
`ψ ∈ C_c^∞(Ω)`: writing a finite signed measure as `μ - ν` with finite measures `μ`, `ν` (e.g. its
Jordan decomposition), `D_v f = μ - ν` iff `∫ f ∂_v ψ = -(∫ ψ dμ - ∫ ψ dν)` for all `ψ`. -/
theorem lineDerivMeasure_eq_iff (hf : MemBV Ω f) (v : ℝⁿ) (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    lineDerivMeasure Ω f v = μ.toSignedMeasure - ν.toSignedMeasure ↔
      ∀ ψ : 𝓓(Ω, ℝ), ∫ x, f x * lineDeriv ℝ ψ x v = -(∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν) :=
  hf.lineDerivMeasure_eq_iff v μ ν

/-- `D_v f` is set to `0` if `f ∉ BV(Ω)`. -/
theorem lineDerivMeasure_of_not_memBV (hf : ¬ MemBV Ω f) (v : ℝⁿ) :
    lineDerivMeasure Ω f v = 0 :=
  BV.lineDerivMeasure_of_not_memBV hf v

/-- **`Df`, the distributional derivative of `f`**, a vector measure on `Ω` with values in the
dual space `(ℝⁿ)*`: `Df(A)(v) = D_v f(A)`. -/
theorem derivMeasure_apply (f : ℝⁿ → ℝ) (A : Set Ω) (v : ℝⁿ) :
    derivMeasure Ω f A v = lineDerivMeasure Ω f v A :=
  rfl

/-- **`|Df|`, the total variation measure of `Df`**, a finite measure on `Ω`: Mathlib's variation
of the vector measure `Df`, `|Df|(A) = sup ∑ᵢ |Df(Aᵢ)|` over finite Borel partitions of `A`. -/
theorem totalVariation_eq (f : ℝⁿ → ℝ) :
    BV.totalVariation Ω f = (derivMeasure Ω f).variation :=
  rfl

/-- **`|Df|` is determined by the variation on open sets**: for `f ∈ BV(Ω)`, `|Df|` is the only
finite measure on `Ω` with `|Df|(U) = V(f, U)` for every open `U ⊆ Ω`. In particular
`|Df|(Ω) = V(f, Ω)`. -/
theorem eq_totalVariation_iff (hf : MemBV Ω f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    μ = BV.totalVariation Ω f ↔
      ∀ U : Opens ℝⁿ, U ≤ Ω → μ (Subtype.val ⁻¹' (U : Set ℝⁿ)) = variation U f :=
  hf.eq_totalVariation_iff μ

/-- **`|Df|` as a measure on `ℝⁿ`**: the pushforward of `|Df|` under the inclusion `Ω → ℝⁿ`. -/
theorem varPush_eq (f : ℝⁿ → ℝ) :
    varPush Ω f = (BV.totalVariation Ω f).map Subtype.val ∧
      ∀ B : Set ℝⁿ, MeasurableSet B → varPush Ω f B = BV.totalVariation Ω f (Subtype.val ⁻¹' B) :=
  ⟨rfl, fun _ hB ↦ Measure.map_apply measurable_subtype_coe hB⟩

/-- **`ν`, the polar density of `Df`** (`Df = ν |Df|`): for `f ∈ BV(Ω)` it is a measurable field
of linear forms with `|ν| = 1` `|Df|`-a.e. and `D_v f(A) = ∫_A ν(v) d|Df|`. -/
theorem polarDensity_spec (hf : MemBV Ω f) :
    Measurable (polarDensity Ω f) ∧ (∀ᵐ x ∂(BV.totalVariation Ω f), ‖polarDensity Ω f x‖ = 1) ∧
      ∀ (v : ℝⁿ) {A : Set Ω}, MeasurableSet A →
        lineDerivMeasure Ω f v A = ∫ x in A, polarDensity Ω f x v ∂(BV.totalVariation Ω f) :=
  hf.polarDensity_spec

/-- **Uniqueness of the polar density**: any field with the properties of `polarDensity_spec`
agrees with `ν` `|Df|`-a.e. -/
theorem polarDensity_unique (hf : MemBV Ω f) {ν : Ω → (ℝⁿ →L[ℝ] ℝ)} (hν : Measurable ν)
    (hν1 : ∀ᵐ x ∂(BV.totalVariation Ω f), ‖ν x‖ = 1)
    (h : ∀ (v : ℝⁿ) {A : Set Ω}, MeasurableSet A →
      lineDerivMeasure Ω f v A = ∫ x in A, ν x v ∂(BV.totalVariation Ω f)) :
    ν =ᵐ[BV.totalVariation Ω f] polarDensity Ω f :=
  (hf.polar_unique (q := fun _ ↦ 1) hν hν1 measurable_const (integrable_const _)
    fun v A hA ↦ by simpa using h v hA).2.symm

/-- **The polar density extended to `ℝⁿ`**: `polarExt Ω f x = ν(x)` for `x ∈ Ω` and `0`
otherwise. -/
theorem polarExt_apply (f : ℝⁿ → ℝ) (x : ℝⁿ) :
    (∀ hx : x ∈ Ω, polarExt Ω f x = polarDensity Ω f ⟨x, hx⟩) ∧
      (x ∉ Ω → polarExt Ω f x = 0) := by
  refine ⟨fun hx ↦ polarExt_coe f ⟨x, hx⟩, fun hx ↦ ?_⟩
  exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)

/-! ### Lebesgue decomposition, Cantor part, `SBV`, `W^{1,1}` -/

/-- **Lebesgue measure on the subtype `Ω`**: `L^n(A) = L^n(A ⊆ ℝⁿ)`. -/
theorem Opens.leb_apply (A : Set Ω) : Opens.leb Ω A = volume (Subtype.val '' A) :=
  (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).comap_apply volume A

/-- **The Lebesgue decomposition `Df = ∇f L^n + D^s f`**: `∇f = derivDensity Ω f` is an
`L¹(Ω)` field of linear forms (the approximate gradient), and the singular part
`D^s f = derivSing Ω f` is concentrated on a Lebesgue-null set. -/
theorem derivMeasure_eq_derivDensity_add_derivSing (f : ℝⁿ → ℝ) :
    derivMeasure Ω f = (Opens.leb Ω).withDensityᵥ (derivDensity Ω f) + derivSing Ω f ∧
      Integrable (derivDensity Ω f) (Opens.leb Ω) ∧
      ∃ N : Set Ω, MeasurableSet N ∧ Opens.leb Ω N = 0 ∧ (derivSing Ω f).variation Nᶜ = 0 :=
  ⟨derivMeasure_eq_derivAbs_add_derivSing f, integrable_derivDensity f,
    exists_null_set_derivSing f⟩

/-- **Uniqueness of the Lebesgue decomposition**: if `Df = g L^n + s` with `g ∈ L¹(Ω)` and `s`
concentrated on a Lebesgue-null set, then `g = ∇f` a.e. and `s = D^s f`. -/
theorem derivDensity_unique (f : ℝⁿ → ℝ) {g : Ω → (ℝⁿ →L[ℝ] ℝ)}
    (hg : Integrable g (Opens.leb Ω)) {s : VectorMeasure Ω (ℝⁿ →L[ℝ] ℝ)} {N : Set Ω}
    (hN : MeasurableSet N) (hN0 : Opens.leb Ω N = 0) (hs : s.variation Nᶜ = 0)
    (h : derivMeasure Ω f = (Opens.leb Ω).withDensityᵥ g + s) :
    g =ᵐ[Opens.leb Ω] derivDensity Ω f ∧ s = derivSing Ω f :=
  BV.derivDensity_unique f hg hN hN0 hs h

/-- **`∇f` extended to `ℝⁿ`**: `derivDensityExt Ω f x = ∇f(x)` for `x ∈ Ω` and `0` otherwise. -/
theorem derivDensityExt_apply (f : ℝⁿ → ℝ) (x : ℝⁿ) :
    (∀ hx : x ∈ Ω, derivDensityExt Ω f x = derivDensity Ω f ⟨x, hx⟩) ∧
      (x ∉ Ω → derivDensityExt Ω f x = 0) :=
  ⟨fun hx ↦ derivDensityExt_of_mem f hx, fun hx ↦ derivDensityExt_of_notMem f hx⟩

/-- **`S_f ∩ Ω` as a subset of the subtype `Ω`**: `approxDiscSetIn Ω f = {x : Ω | x ∈ S_f}`,
where `S_f = BV.approxDiscSet f` is the approximate discontinuity set (explained in the next
glossary file, `Showcase/Glossary/Fine.lean`). -/
theorem approxDiscSetIn_eq (f : ℝⁿ → ℝ) :
    approxDiscSetIn Ω f = {x : Ω | ↑x ∈ BV.approxDiscSet f} :=
  BV.approxDiscSetIn_eq f

/-- **`D^c f`, the Cantor part of `Df`**: the restriction of the singular part to the complement
of the approximate discontinuity set `S_f` (see `approxDiscSetIn_eq`),
`D^c f = D^s f ⌞ (Ω ∖ S_f)`. -/
theorem derivCantor_eq (f : ℝⁿ → ℝ) :
    derivCantor Ω f = (derivSing Ω f).restrict {x : Ω | ↑x ∉ BV.approxDiscSet f} := by
  rw [derivCantor, BV.approxDiscSetIn_eq]
  rfl

/-- **`SBV(Ω)`, special functions of bounded variation**: `f ∈ BV(Ω)` and `D^c f = 0`. -/
theorem isSBV_iff (f : ℝⁿ → ℝ) : IsSBV Ω f ↔ MemBV Ω f ∧ derivCantor Ω f = 0 :=
  Iff.rfl

/-- **`W^{1,1}(Ω)`**: `f ∈ L¹(Ω)` and every weak directional derivative is in `L¹(Ω)`, i.e. for
each `v` there is `g ∈ L¹(Ω)` with `∫ f ∂_v ψ = -∫ g ψ` for all `ψ ∈ C_c^∞(Ω)`. -/
theorem isW11_iff (f : ℝⁿ → ℝ) :
    IsW11 Ω f ↔ IntegrableOn f Ω ∧ ∀ v : ℝⁿ, ∃ g : ℝⁿ → ℝ, IntegrableOn g Ω ∧
      ∀ ψ : 𝓓(Ω, ℝ), ∫ x, f x * lineDeriv ℝ ψ x v = -∫ x, g x * ψ x :=
  isW11_iff_integral f

/-! ### The Banach space `BV(Ω)` -/

/-- **The space `BV(Ω)`** (`BVSpace Ω`): via the injective linear map `toLp`, it is the subspace
of `L¹(Ω)` of the classes `g` with `V(g, Ω) < ∞` (computed on any representative). -/
theorem BVSpace.range_toLp :
    Function.Injective (BVSpace.toLp (Ω := Ω)) ∧
      Set.range (BVSpace.toLp (Ω := Ω)) =
        {g : Lp ℝ 1 (volume.restrict (Ω : Set ℝⁿ)) | variation Ω g < ∞} := by
  refine ⟨BVSpace.toLp_injective, Set.ext fun g ↦ ⟨?_, fun hg ↦ ⟨BVSpace.mk g hg, by simp⟩⟩⟩
  rintro ⟨u, rfl⟩
  exact BVSpace.varLp_toLp_lt_top u

/-- **The norm of `BV(Ω)`**: `‖u‖ = ‖u‖_{L¹(Ω)} + V(u, Ω)`. With this norm `BV(Ω)` is a Banach
space. -/
theorem BVSpace.norm_eq (u : BVSpace Ω) :
    ‖u‖ = (∫ x in Ω, |BVSpace.toLp u x|) + (variation Ω (BVSpace.toLp u)).toReal ∧
      CompleteSpace (BVSpace Ω) := by
  refine ⟨?_, inferInstance⟩
  rw [BVSpace.norm_def, L1.norm_eq_integral_norm]
  rfl

end Showcase.Glossary
