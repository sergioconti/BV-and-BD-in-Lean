/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# Showcase: main theorems of the library `BV`, stated in plain Mathlib

This file imports **only Mathlib**. It contains short, self-contained definitions (total
variation, perimeter, points of density `1/2`, approximate discontinuity and jump points) and the
statements of some of the main results of the library `BV` as propositions
(`def ...Statement : Prop`). The proofs are in `Showcase/Proofs.lean`, which derives them from the
theorems of the library and prints the axioms used.

The statements are a selection of representative results that illustrate the scope of the
library; they are not a complete list (see `BV/Main.lean` and the documentation for that). They
use only Mathlib and the definitions below, so they can be read without knowing the library.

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

Conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, with Lebesgue measure `volume`.
* `𝓗^{n-1}` is Mathlib's Euclidean Hausdorff measure `μHE[n - 1]`: the Hausdorff measure
  `μH[n - 1]` scaled so that `μHE[d]` agrees with Lebesgue measure on `d`-dimensional spaces.
* Test fields are smooth (`C^∞`) vector fields `φ : ℝⁿ → ℝⁿ` with compact support in `Ω`.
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

end Showcase
