/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# Showcase: main theorems of the libraries `BV` and `BD`, stated in plain Mathlib

This file imports **only Mathlib**. It contains short, self-contained definitions (total
variation, perimeter, points of density `1/2`, approximate discontinuity and jump points; for `BD`,
the symmetrized gradient as a measure, jump points of vector fields and points of positive
`(n-1)`-density of a measure) and the statements of some of the main results of the libraries `BV`
and `BD` as propositions (`def ...Statement : Prop`). The proofs are in `Showcase/Proofs.lean`,
which derives them from the theorems of the libraries and prints the axioms used.

The statements are a selection of representative results that illustrate the scope of the
libraries; they are not a complete list (see `BV/Main.lean`, `BD/Main.lean` and the documentation
for that). They use only Mathlib and the definitions below, so they can be read without knowing
the libraries.

* `DerivMeasureStatement`: the derivative of a `BV` function is a measure, `Df = ν μ` with
  `|ν| = 1` and `μ(Ω) = V(f, Ω)`.
* `CoareaStatement`: the coarea formula `V(f, Ω) = ∫ P({f > t}, Ω) dt`.
* `DeGiorgiFedererStatement`: for a set `E` of finite perimeter, `P(E, Ω) = 𝓗^{n-1}(Ω ∩ E^{1/2})`,
  and the Gauss–Green formula `∫_E div φ = ∫_{Ω ∩ E^{1/2}} φ · ν_E d𝓗^{n-1}`
  (De Giorgi's structure theorem and Federer's theorem).
* `FedererVolpertStatement`: for `f ∈ BV(Ω)`, the approximate discontinuity set `S_f` is
  countably `(n-1)`-rectifiable, `𝓗^{n-1}`-almost all of its points are jump points, and the
  derivative restricted to `S_f` is `|f⁺ - f⁻| 𝓗^{n-1}`.
* `BesicovitchFedererStatement`: a purely `(n-1)`-unrectifiable set of finite `𝓗^{n-1}` measure
  has `𝓗^{n-1}`-null orthogonal projection onto `v^⊥` for almost every `v`.
* `RelativeIsoperimetricStatement`: the relative isoperimetric inequality in balls.
* `BDJumpSetStatement`: for `u ∈ BD(Ω)`, the set `Θ_u` of points of positive upper
  `(n-1)`-density of `|Eu|` is countably `(n-1)`-rectifiable, `𝓗^{n-1}`-almost all of its points are
  jump points, `|Eu|` vanishes on `𝓗^{n-1}`-null sets, and `Eu = (u⁺ - u⁻) ⊙ ν_u 𝓗^{n-1}` on `Θ_u`.

Conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, with Lebesgue measure `volume`.
* `𝓗^{n-1}` is Mathlib's Euclidean Hausdorff measure `μHE[n - 1]`: the Hausdorff measure
  `μH[n - 1]` scaled so that `μHE[d]` agrees with Lebesgue measure on `d`-dimensional spaces.
* Test fields are smooth (`C^∞`) vector fields `φ : ℝⁿ → ℝⁿ` with compact support in `Ω`.
* Matrices are elements of `EuclideanSpace ℝ (Fin n × Fin n)`, with the Frobenius norm.
* Averages `⨍⁻` are averages of nonnegative functions with values in `[0, ∞]`, so they need no
  integrability hypothesis.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance of
the author.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace Showcase

variable {n : ℕ}

/-- The divergence `div φ = ∑ᵢ ∂ᵢ φᵢ` of a vector field `φ : ℝⁿ → ℝⁿ`. -/
def divergence (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, fderiv ℝ φ x (EuclideanSpace.single i 1) i

/-- `φ` is a test field on `Ω`: smooth, with compact support contained in `Ω`. -/
def IsTestField (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- The total variation `V(f, Ω) = sup {∫ f div φ : φ test field on Ω, |φ| ≤ 1} ∈ [0, ∞]`. -/
def totalVariation (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ℝ≥0∞ :=
  ⨆ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (_ : IsTestField Ω φ ∧ ∀ x, ‖φ x‖ ≤ 1), ENNReal.ofReal (∫ x, f x * divergence φ x)

/-- `f ∈ BV(Ω)`: `f` is integrable on `Ω` and `V(f, Ω) < ∞`. -/
def IsBV (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IntegrableOn f Ω ∧ totalVariation Ω f < ∞

/-- The perimeter `P(E, Ω) = V(1_E, Ω)` of `E` in `Ω`. -/
def perimeter (Ω E : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  totalVariation Ω (E.indicator fun _ ↦ 1)

/-- The points of density `1/2` of `E`: `|E ∩ B_r(x)| / |B_r(x)| → 1/2` as `r → 0`. -/
def densityHalf (E : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Tendsto (fun r ↦ volume (E ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 (1 / 2))}

/-- The approximate discontinuity set `S_f`: the points `x` without an approximate limit, i.e.
there is no `z` with `⨍_{B_r(x)} |f - z| → 0` as `r → 0`. -/
def approxDiscSet (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ¬ ∃ z : ℝ,
    Tendsto (fun r ↦ ⨍⁻ y in closedBall x r, ‖f y - z‖ₑ) (𝓝[>] 0) (𝓝 0)}

/-- `x` is a jump point of `f` with unit normal `ν` and one-sided limits `a ≠ b`:
`⨍_{B_r⁺(x)} |f - a| → 0` and `⨍_{B_r⁻(x)} |f - b| → 0` on the half balls
`B_r^±(x) = {y ∈ B_r(x) : ± ⟪y - x, ν⟫ > 0}`. -/
def IsJump (f : EuclideanSpace ℝ (Fin n) → ℝ) (x ν : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    Prop :=
  ‖ν‖ = 1 ∧ a ≠ b ∧
    Tendsto (fun r ↦ ⨍⁻ y in closedBall x r ∩ {y | 0 < inner ℝ (y - x) ν}, ‖f y - a‖ₑ)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r ↦ ⨍⁻ y in closedBall x r ∩ {y | inner ℝ (y - x) ν < 0}, ‖f y - b‖ₑ)
      (𝓝[>] 0) (𝓝 0)

/-- The jump set `J_f`. -/
def jumpSet (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ ν a b, IsJump f x ν a b}

/-- `Df = ν μ` on `Ω`: `μ` is a finite measure on `ℝⁿ` vanishing outside `Ω`, `ν` is a Borel
unit vector field, and `∫ f div φ = -∫ φ · ν dμ` for every test field `φ` on `Ω`. -/
def IsDerivMeasure (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsFiniteMeasure μ ∧ μ Ωᶜ = 0 ∧ Measurable ν ∧ (∀ x, ‖ν x‖ = 1) ∧
    ∀ φ, IsTestField Ω φ → ∫ x, f x * divergence φ x = -∫ x, inner ℝ (φ x) (ν x) ∂μ

/-- **The derivative of a `BV` function is a measure.** If `f ∈ BV(Ω)`, then `Df = ν μ` with
`|ν| = 1` and `μ(ℝⁿ) = V(f, Ω)`, so `μ = |Df|`. Conversely, if `Df = ν μ` for a finite measure `μ`
and a field `ν` with `|ν| ≤ 1`, then `V(f, Ω) ≤ μ(ℝⁿ)`. -/
def DerivMeasureStatement : Prop :=
  ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    1 ≤ n → IsOpen Ω → Measurable f →
      (IsBV Ω f → ∃ μ ν, IsDerivMeasure Ω f μ ν ∧ μ Set.univ = totalVariation Ω f) ∧
      (∀ (μ : Measure (EuclideanSpace ℝ (Fin n)))
          (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsFiniteMeasure μ → (∀ x, ‖ν x‖ ≤ 1) →
        (∀ φ, IsTestField Ω φ → ∫ x, f x * divergence φ x = -∫ x, inner ℝ (φ x) (ν x) ∂μ) →
        totalVariation Ω f ≤ μ Set.univ)

/-- **Coarea formula**: `V(f, Ω) = ∫_ℝ P({f > t}, Ω) dt` for every `f ∈ L¹(Ω)`. -/
def CoareaStatement : Prop :=
  ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen Ω → Measurable f → IntegrableOn f Ω →
      totalVariation Ω f = ∫⁻ t, perimeter Ω {x | t < f x}

/-- **De Giorgi's structure theorem, Federer's theorem, Gauss–Green formula.** Let `E` have
finite perimeter in `Ω` and `|E ∩ Ω| < ∞`. Then the perimeter is the `(n-1)`-dimensional
Hausdorff measure of the points of density `1/2`, `P(E, Ω) = 𝓗^{n-1}(Ω ∩ E^{1/2})`, and there is a
Borel unit vector field `ν_E` (the outer normal) with
`∫_E div φ = ∫_{Ω ∩ E^{1/2}} φ · ν_E d𝓗^{n-1}` for every test field `φ` on `Ω`. -/
def DeGiorgiFedererStatement : Prop :=
  ∀ (n : ℕ) (Ω E : Set (EuclideanSpace ℝ (Fin n))), 2 ≤ n → IsOpen Ω → MeasurableSet E →
    volume (E ∩ Ω) < ∞ → perimeter Ω E < ∞ →
      perimeter Ω E = μHE[n - 1] (Ω ∩ densityHalf E) ∧
      ∃ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), Measurable ν ∧ (∀ x, ‖ν x‖ = 1) ∧
        ∀ φ, IsTestField Ω φ →
          ∫ x in E, divergence φ x = ∫ x in Ω ∩ densityHalf E, inner ℝ (φ x) (ν x) ∂μHE[n - 1]

/-- **Federer–Vol'pert theorem and the jump part of `Df`.** Let `f ∈ BV(Ω)`. Then
* `Ω ∩ S_f` is countably `(n-1)`-rectifiable: up to an `𝓗^{n-1}`-null set it is covered by
  countably many Lipschitz images of `ℝ^{n-1}`;
* `𝓗^{n-1}`-almost every point of `Ω ∩ S_f` is a jump point;
* `Df = ν μ` as in `DerivMeasureStatement` with `μ = θ 𝓗^{n-1}` on `Ω ∩ S_f`, where `θ(x) = |a - b|`
  at every jump point `x` with one-sided limits `a`, `b`. -/
def FedererVolpertStatement : Prop :=
  ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    2 ≤ n → IsOpen Ω → Measurable f → IsBV Ω f →
      (∃ F : ℕ → EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n),
        (∀ i, ∃ L, LipschitzWith L (F i)) ∧
          μHE[n - 1] ((Ω ∩ approxDiscSet f) \ ⋃ i, Set.range (F i)) = 0) ∧
      μHE[n - 1] ((Ω ∩ approxDiscSet f) \ jumpSet f) = 0 ∧
      ∃ μ ν, IsDerivMeasure Ω f μ ν ∧
        ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, Measurable θ ∧
          (∀ x ∈ Ω ∩ jumpSet f, ∀ ν' a b, IsJump f x ν' a b → θ x = ENNReal.ofReal |a - b|) ∧
          ∀ B, MeasurableSet B → B ⊆ Ω ∩ approxDiscSet f → μ B = ∫⁻ x in B, θ x ∂μHE[n - 1]

/-- **Besicovitch–Federer projection theorem** (codimension one). Let `A ⊆ ℝⁿ` be measurable with
`𝓗^{n-1}(A) < ∞` and purely `(n-1)`-unrectifiable: `𝓗^{n-1}(A ∩ F(ℝ^{n-1})) = 0` for every Lipschitz
map `F : ℝ^{n-1} → ℝⁿ`. Then for almost every `v ∈ ℝⁿ` the orthogonal projection of `A` onto `v^⊥`
is `𝓗^{n-1}`-null. -/
def BesicovitchFedererStatement : Prop :=
  ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))), 2 ≤ n → MeasurableSet A →
    μHE[n - 1] A < ∞ →
    (∀ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)) (L : NNReal),
      LipschitzWith L F → μHE[n - 1] (A ∩ Set.range F) = 0) →
    ∀ᵐ v : EuclideanSpace ℝ (Fin n),
      μHE[n - 1] ((fun x ↦ x - (inner ℝ v x / ‖v‖ ^ 2) • v) '' A) = 0

/-- **Relative isoperimetric inequality** in balls: for `n ≥ 2` there is `C` such that
`min (|E ∩ B|, |B \ E|)^{(n-1)/n} ≤ C P(E, B)` for every ball `B` and every measurable `E`. -/
def RelativeIsoperimetricStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (E : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      MeasurableSet E → 0 < r →
        min (volume (E ∩ ball x r)) (volume (ball x r \ E)) ^ (((n : ℝ) - 1) / n) ≤
          C * perimeter (ball x r) E

/-! ### Functions of bounded deformation -/

/-- `φ` is a test function on `Ω`: smooth, with compact support contained in `Ω`. -/
def IsTestFunction (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- The symmetrized tensor product `a ⊙ b = (a ⊗ b + b ⊗ a)/2`, with entries
`(aᵢ bⱼ + aⱼ bᵢ)/2`. Matrices are elements of `EuclideanSpace ℝ (Fin n × Fin n)`, so their norm is
the Frobenius norm. -/
def symProd (a b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun p ↦ (a p.1 * b p.2 + a p.2 * b p.1) / 2

/-- `Eu = σ μ` on `Ω`: the symmetrized distributional gradient `Eu = (Du + Duᵀ)/2` of
`u : ℝⁿ → ℝⁿ` is the matrix-valued measure `σ μ`, where `μ` is a finite measure on `ℝⁿ` vanishing
outside `Ω` and `σ` is a Borel field of matrices of Frobenius norm `1`:
`∫ (uᵢ ∂ⱼφ + uⱼ ∂ᵢφ)/2 = -∫ φ σᵢⱼ dμ` for every test function `φ` on `Ω` and all `i, j`. So `μ` is
the total variation `|Eu|`, and `u ∈ BD(Ω)` if moreover `u ∈ L¹(Ω)`. -/
def IsStrainMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin n)) : Prop :=
  IsFiniteMeasure μ ∧ μ Ωᶜ = 0 ∧ Measurable σ ∧ (∀ x, ‖σ x‖ = 1) ∧
    ∀ φ, IsTestFunction Ω φ → ∀ i j : Fin n,
      ∫ x, (u x i * fderiv ℝ φ x (EuclideanSpace.single j 1) +
          u x j * fderiv ℝ φ x (EuclideanSpace.single i 1)) / 2 =
        -∫ x, φ x * σ x (i, j) ∂μ

/-- `x` is a jump point of `u : ℝⁿ → ℝⁿ` with unit normal `ν` and one-sided limits `a ≠ b`:
`r^{-n} ∫_{B_r⁺(x)} |u - a| → 0` and `r^{-n} ∫_{B_r⁻(x)} |u - b| → 0` on the half balls
`B_r^±(x) = {y ∈ B_r(x) : ± ⟪y - x, ν⟫ > 0}`. -/
def IsJumpVec (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x ν a b : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖ν‖ = 1 ∧ a ≠ b ∧
    Tendsto (fun r : ℝ ↦ (∫⁻ y in ball x r ∩ {y | 0 < inner ℝ (y - x) ν}, ‖u y - a‖ₑ) /
      ENNReal.ofReal (r ^ n)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ ↦ (∫⁻ y in ball x r ∩ {y | inner ℝ (y - x) ν < 0}, ‖u y - b‖ₑ) /
      ENNReal.ofReal (r ^ n)) (𝓝[>] 0) (𝓝 0)

/-- The jump set `J_u` of `u : ℝⁿ → ℝⁿ`. -/
def jumpSetVec (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ ν a b, IsJumpVec u x ν a b}

/-- The points of `Ω` where the measure `μ` has positive upper `(n-1)`-dimensional density,
`limsup_{r → 0} μ(B_r(x)) / r^{n-1} > 0`. For `μ = |Eu|` this is the set `Θ_u` of Kohn. -/
def upperDensitySet (Ω : Set (EuclideanSpace ℝ (Fin n))) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | 0 < limsup (fun r : ℝ ↦ μ (ball x r) / ENNReal.ofReal (r ^ (n - 1))) (𝓝[>] 0)}

/-- **The jump set and the jump part of `Eu` for `u ∈ BD(Ω)`** (Kohn; Ambrosio, Coscia and
Dal Maso). Let `n ≥ 2`, `u ∈ L¹(Ω; ℝⁿ)` with `Eu = σ μ` as in `IsStrainMeasure`, and let `Θ_u` be
the set of points of positive upper `(n-1)`-density of `μ = |Eu|`. Then
1. `J_u ⊆ Θ_u`, and `𝓗^{n-1}`-almost every point of `Θ_u` is a jump point;
2. `Θ_u` is countably `(n-1)`-rectifiable: up to an `𝓗^{n-1}`-null set it is covered by countably
   many Lipschitz images of `ℝ^{n-1}`;
3. `|Eu|` vanishes on `𝓗^{n-1}`-null sets;
4. on `Θ_u`, `Eu = θ 𝓗^{n-1}`, where `θ(x) = (a - b) ⊙ ν` at every jump point `x` with one-sided
   limits `a`, `b` and normal `ν`: for every Borel set `B ⊆ Θ_u`, `|Eu|(B) = ∫_B |θ| d𝓗^{n-1}` and
   `Eu(B) = ∫_B σ dμ = ∫_B θ d𝓗^{n-1}`. -/
def BDJumpSetStatement : Prop :=
  ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin n)),
    -- hypotheses: `n ≥ 2`, `u ∈ L¹(Ω)` and `Eu = σ μ` (so `u ∈ BD(Ω)`, `μ = |Eu|`)
    2 ≤ n → IsOpen Ω → IntegrableOn u Ω → IsStrainMeasure Ω u μ σ →
      -- conclusion: (1) ∧ (2) ∧ (3) ∧ (4), with `Θ_u = upperDensitySet Ω μ`
      -- (1) `J_u ⊆ Θ_u` and `𝓗^{n-1}(Θ_u \ J_u) = 0`
      (Ω ∩ jumpSetVec u ⊆ upperDensitySet Ω μ ∧
        μHE[n - 1] (upperDensitySet Ω μ \ jumpSetVec u) = 0) ∧
      -- (2) `Θ_u` is countably `(n-1)`-rectifiable
      (∃ F : ℕ → EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n),
        (∀ i, ∃ L, LipschitzWith L (F i)) ∧
          μHE[n - 1] (upperDensitySet Ω μ \ ⋃ i, Set.range (F i)) = 0) ∧
      -- (3) `|Eu|` vanishes on `𝓗^{n-1}`-null sets
      (∀ N, μHE[n - 1] N = 0 → μ N = 0) ∧
      -- (4) the jump part: `Eu = θ 𝓗^{n-1}` on `Θ_u`, `θ = (a - b) ⊙ ν` at jump points
      ∃ θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n × Fin n),
        (∀ x ∈ Ω, ∀ ν a b, IsJumpVec u x ν a b → θ x = symProd (a - b) ν) ∧
        ∀ B, MeasurableSet B → B ⊆ upperDensitySet Ω μ →
          μ B = ∫⁻ x in B, ‖θ x‖ₑ ∂μHE[n - 1] ∧
            ∫ x in B, σ x ∂μ = ∫ x in B, θ x ∂μHE[n - 1]

end Showcase
