/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# Functions of bounded deformation: definitions

This file contains only definitions: the symmetric gradient measure `Eu`, the spaces `BD(Ω)` and
`BD_loc(Ω)`, and the quantities used for the fine properties of `BD` functions (mean
oscillation, discontinuity and jump sets, the set of points of positive upper density of
`|Eu|`). Proofs that they behave as they should are in `BD/Basic/Basic.lean`.

The setting differs from that of `BV/`: here we work in coordinates on `EuclideanSpace ℝ (Fin n)`,
measure matrices in the Frobenius norm, and `Eu` is a measure on `ℝⁿ` that vanishes outside `Ω`.
`BV.approxDiscSet` and `BV.jumpSet` use limits in mean. They correspond to `discontinuitySet` and
`jumpSetL1`. The suffix `Meas` marks the sets defined with limits in measure.

Conventions:
* `E n` is `ℝⁿ` with the Euclidean norm, so `ball x r` is the Euclidean ball.
* `Mat n` is the space of real `n × n` matrices with the Frobenius norm. The entry `(i, j)` of
  `M` is `M (i, j)`.
* Integrals of nonnegative functions and all measures take values in `ℝ≥0∞ = [0, ∞]`, where `∞` is
  written `⊤`. `‖v‖ₑ` is the norm of `v` as an element of `[0, ∞]`.
* `⨍⁻ y in A, f y` is the average of `f` over `A` with respect to Lebesgue measure.
* `μH[d]` is Mathlib's Hausdorff measure: covers by arbitrary sets, cost `diam ^ d`, no
  normalizing constant.

## Main declarations

* `IsStrain Ω u m σ`, `strainMeasure Ω u`: the symmetric gradient `Eu = σ m` and its total
  variation `|Eu|`.
* `InBD Ω u`, `InBDloc Ω u`: the spaces `BD(Ω)` and `BD_loc(Ω)`.
* `meanOsc`, `discontinuitySet`: the mean oscillation `ω_u(x)` and the set `{ω_u > 0}`.
* `jumpSetMeas`, `jumpSetL1`: the jump set with limits in measure and with limits in `L¹`.
* `densitySet`: the set `Θ_u` of points of positive upper `(n-1)`-density of `|Eu|`.
* `strainPolar`, `strainDensity`: the densities `dEu/d|Eu|` and `e(u) = dEu/dx`.
* `strainSing`, `strainJump`, `strainCantor`: the singular part `|E^s u|`, the jump part
  `|E^j u| = |Eu| ⌞ J_u` and the Cantor part `|E^c u| = |E^s u| ⌞ (Ω ∖ J_u)`.
* `IsSBD Ω u`, `IsSBDp p Ω u`: the spaces `SBD(Ω)` and `SBD^p(Ω)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace BD

/-- `ℝⁿ` with the Euclidean norm. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Real `n × n` matrices with the Frobenius norm. -/
abbrev Mat (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

variable {n : ℕ}

/-! ## The symmetric gradient -/

/-- The partial derivative `∂ⱼ φ (x)` of a scalar function. -/
def pderiv (j : Fin n) (φ : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- The symmetric gradient `(Dv + Dvᵀ)/2` of a differentiable field, with entries
`(∂ⱼvᵢ + ∂ᵢvⱼ)/2`. -/
def symGrad (v : E n → E n) (x : E n) : Mat n :=
  WithLp.toLp 2 fun p => (pderiv p.2 (fun y => v y p.1) x + pderiv p.1 (fun y => v y p.2) x) / 2

/-- `IsStrain Ω u m σ`: in the open set `Ω` the distributional symmetric gradient of `u` is the
matrix-valued measure `σ m`, where `m ≥ 0` is finite on compact subsets of `Ω` and `|σ| = 1`
`m`-almost everywhere. So `m` is the total variation `|Eu|`, and `σ` is the density `dEu/d|Eu|`.

Outside `Ω` we ask `m = 0`, so that `m` is determined by `u`; see `IsStrain.measure_unique`. -/
structure IsStrain (Ω : Set (E n)) (u : E n → E n) (m : Measure (E n)) (σ : E n → Mat n) :
    Prop where
  /-- `m` is finite on compact subsets of `Ω`. -/
  finite_on_compacts : ∀ K ⊆ Ω, IsCompact K → m K < ⊤
  /-- `m` does not charge the complement of `Ω`. -/
  null_compl : m Ωᶜ = 0
  /-- the density is measurable -/
  measurable : Measurable σ
  /-- the density has Frobenius norm one -/
  norm_eq_one : ∀ᵐ x ∂m, ‖σ x‖ = 1
  /-- `∫ (uᵢ ∂ⱼφ + uⱼ ∂ᵢφ)/2 dx = - ∫ φ σᵢⱼ dm` for all `φ ∈ C_c^∞(Ω)` and all `i, j`. -/
  integral_eq : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i j : Fin n,
      ∫ x, (u x i * pderiv j φ x + u x j * pderiv i φ x) / 2 = - ∫ x, φ x * σ x (i, j) ∂m

open Classical in
/-- The total variation `|Eu|` of the symmetric gradient of `u` in `Ω`, as a measure on `ℝⁿ`
that vanishes outside `Ω`. If the symmetric gradient is not a measure, the value is `0`; this case
is never used. -/
def strainMeasure (Ω : Set (E n)) (u : E n → E n) : Measure (E n) :=
  if h : ∃ m σ, IsStrain Ω u m σ then h.choose else 0

/-- `u ∈ BD_loc(Ω)`: `u ∈ L¹_loc(Ω; ℝⁿ)` and `Eu` is a locally finite measure in `Ω`. -/
def InBDloc (Ω : Set (E n)) (u : E n → E n) : Prop :=
  LocallyIntegrableOn u Ω ∧ ∃ m σ, IsStrain Ω u m σ

/-- `u ∈ BD(Ω)`: `u ∈ L¹(Ω; ℝⁿ)` and `Eu` is a finite measure in `Ω`. -/
def InBD (Ω : Set (E n)) (u : E n → E n) : Prop :=
  IntegrableOn u Ω ∧ (∃ m σ, IsStrain Ω u m σ) ∧ strainMeasure Ω u univ < ⊤

/-- Infinitesimal rigid motions `ρ(x) = Ax + b` with `Aᵀ = -A`. -/
def IsRigid (ρ : E n → E n) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : E n), A.transpose = -A ∧
    ∀ x i, ρ x i = ∑ j, A i j * x j + b i

/-! ## Convergence in mean, approximate limits and jump points -/

/-- `ω_u(x) = inf_a limsup_{r ↓ 0} ⨍_{B_r(x)} |u - a|`. -/
def meanOsc (u : E n → E n) (x : E n) : ℝ≥0∞ :=
  ⨅ a : E n, limsup (fun r : ℝ => ⨍⁻ y in ball x r, ‖u y - a‖ₑ) (𝓝[>] 0)

/-- `D_λ(u) = {x ∈ Ω : ω_u(x) > λ}`. -/
def defectSet (Ω : Set (E n)) (u : E n → E n) (l : ℝ≥0∞) : Set (E n) :=
  {x ∈ Ω | l < meanOsc u x}

/-- `D(u) = {x ∈ Ω : ω_u(x) > 0}`, the points where `u` has no limit in mean. This is the set
`S_u` of Ambrosio, Coscia and Dal Maso. -/
def discontinuitySet (Ω : Set (E n)) (u : E n → E n) : Set (E n) := defectSet Ω u 0

/-- The half ball `{y ∈ B_r(x) : (y - x)·ν > 0}`. -/
def halfBall (x ν : E n) (r : ℝ) : Set (E n) := {y ∈ ball x r | 0 < ⟪y - x, ν⟫}

/-- `u → a` in measure on the sets `A r` at scale `r`, as `r ↓ 0`: for every `ε > 0`,
`r^{-n} |{y ∈ A r : |u(y) - a| ≥ ε}| → 0`. -/
def ApproxLimit (u : E n → E n) (A : ℝ → Set (E n)) (a : E n) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ => volume {y ∈ A r | ε ≤ ‖u y - a‖} / ENNReal.ofReal (r ^ n)) (𝓝[>] 0) (𝓝 0)

/-- `u → a` in `L¹` on the sets `A r` at scale `r`, as `r ↓ 0`: `r^{-n} ∫_{A r} |u - a| → 0`. -/
def MeanLimit (u : E n → E n) (A : ℝ → Set (E n)) (a : E n) : Prop :=
  Tendsto (fun r : ℝ => (∫⁻ y in A r, ‖u y - a‖ₑ) / ENNReal.ofReal (r ^ n)) (𝓝[>] 0) (𝓝 0)

/-- The approximate discontinuity set with limits in measure: the points of `Ω` where `u` has no
approximate limit. -/
def approxDiscSetMeas (Ω : Set (E n)) (u : E n → E n) : Set (E n) :=
  {x ∈ Ω | ¬ ∃ a, ApproxLimit u (ball x) a}

/-- The jump set with limits in measure: there are a direction `ν` and two different one-sided
approximate limits (in measure) on the two half balls. -/
def jumpSetMeas (Ω : Set (E n)) (u : E n → E n) : Set (E n) :=
  {x ∈ Ω | ∃ ν a b : E n, ‖ν‖ = 1 ∧ a ≠ b ∧
    ApproxLimit u (halfBall x ν) a ∧ ApproxLimit u (halfBall x (-ν)) b}

/-- `J_u` of Ambrosio, Coscia and Dal Maso: as `jumpSetMeas`, with limits in `L¹`. It is
contained in `jumpSetMeas`; see `jumpSetL1_subset`. -/
def jumpSetL1 (Ω : Set (E n)) (u : E n → E n) : Set (E n) :=
  {x ∈ Ω | ∃ ν a b : E n, ‖ν‖ = 1 ∧ a ≠ b ∧
    MeanLimit u (halfBall x ν) a ∧ MeanLimit u (halfBall x (-ν)) b}

/-- `Θ_u = {x ∈ Ω : limsup_{r ↓ 0} |Eu|(B_r(x)) / r^{n-1} > 0}`, Kohn's set of points of positive
upper density; it is denoted by `H_u` in [ACD, (1.2)]. -/
def densitySet (Ω : Set (E n)) (u : E n → E n) : Set (E n) :=
  {x ∈ Ω | 0 < limsup (fun r : ℝ => strainMeasure Ω u (ball x r) / ENNReal.ofReal (r ^ (n - 1)))
    (𝓝[>] 0)}

/-! ## The decomposition of `Eu` and special fields of bounded deformation -/

open Classical in
/-- The density `σ = dEu/d|Eu|` of the symmetric gradient with respect to its total variation, for
`u ∈ BD_loc(Ω)` (`0` if `Eu` is not a measure). It is unique `|Eu|`-almost everywhere. -/
def strainPolar (Ω : Set (E n)) (u : E n → E n) : E n → Mat n :=
  if h : ∃ σ, IsStrain Ω u (strainMeasure Ω u) σ then h.choose else 0

/-- The approximate symmetric gradient `e(u)`: the density of the absolutely continuous part of
`Eu` with respect to Lebesgue measure, `e(u) = σ d|Eu|/dx`. -/
def strainDensity (Ω : Set (E n)) (u : E n → E n) (x : E n) : Mat n :=
  ((strainMeasure Ω u).rnDeriv volume x).toReal • strainPolar Ω u x

/-- The total variation `|E^s u|` of the singular part of `Eu` with respect to Lebesgue measure. -/
def strainSing (Ω : Set (E n)) (u : E n → E n) : Measure (E n) :=
  (strainMeasure Ω u).singularPart volume

/-- The total variation `|E^j u| = |Eu| ⌞ J_u` of the jump part of `Eu`. -/
def strainJump (Ω : Set (E n)) (u : E n → E n) : Measure (E n) :=
  (strainMeasure Ω u).restrict (jumpSetL1 Ω u)

/-- The total variation `|E^c u| = |E^s u| ⌞ (Ω ∖ J_u)` of the Cantor part of `Eu`. -/
def strainCantor (Ω : Set (E n)) (u : E n → E n) : Measure (E n) :=
  (strainSing Ω u).restrict (jumpSetL1 Ω u)ᶜ

/-- `u ∈ SBD(Ω)`: `u ∈ BD(Ω)` and the Cantor part of `Eu` vanishes, so that
`Eu = e(u) dx + Eu ⌞ J_u`. -/
def IsSBD (Ω : Set (E n)) (u : E n → E n) : Prop :=
  InBD Ω u ∧ strainCantor Ω u = 0

/-- `u ∈ SBD^p(Ω)`: `u ∈ SBD(Ω)`, `e(u) ∈ L^p(Ω)` and `ℋ^{n-1}(J_u) < ∞`. -/
def IsSBDp (p : ℝ≥0∞) (Ω : Set (E n)) (u : E n → E n) : Prop :=
  IsSBD Ω u ∧ MemLp (strainDensity Ω u) p (volume.restrict Ω) ∧
    μH[(n : ℝ) - 1] (jumpSetL1 Ω u) < ⊤

end BD
