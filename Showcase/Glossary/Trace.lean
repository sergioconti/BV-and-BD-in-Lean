/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Main

/-!
# Glossary: Lipschitz domains, traces, slices

The notions used by the sections "Traces and extension on Lipschitz domains", "The region above a
Lipschitz graph" and "Slicing" of `BV/Main.lean`, characterized in plain Mathlib terms on
`ℝⁿ = EuclideanSpace ℝ (Fin n)`. Notions explained in the earlier glossary files (`MemBV`,
`variation`, `varPush`, `polarExt`, `lineDerivMeasure`, `derivDensityExt`, `𝓗[k]`, `projOrth`,
`reducedBoundary`, `reducedNormal`, ...) are used by name.

## Main declarations

* `Showcase.Glossary.isLipschitzDomain_iff_graphFun`: `IsLipschitzDomain Ω`, the definition
  unfolded (`Ω = {h > 0}` near each boundary point, `h` Lipschitz with `h (y + t e) = h y + t`).
* `Showcase.Glossary.isLipschitzDomain_iff`: the textbook form (`Ω` lies above the graph of a
  Lipschitz function on a hyperplane, locally near each boundary point).
* `Showcase.Glossary.traceOn_spec`: `traceOn Ω f x` is a value `a` with
  `⨍_{B_r(x)} 1_Ω |f - a| → 0` if there is one, and `0` otherwise.
* `Showcase.Glossary.traceOn_eq_of_tendsto`: on the boundary of a Lipschitz domain such an `a` is
  unique, hence equal to `traceOn Ω f x`.
* `Showcase.Glossary.hausdorff_frontier`: `𝓗^{n-1}(∂Ω) < ∞` and `∂Ω` is the reduced boundary of
  `Ω` up to an `𝓗^{n-1}`-null set, for a bounded Lipschitz domain.
* `Showcase.Glossary.ae_innerNormal`: `reducedNormal ⊤ 1_Ω` is the inner unit normal of `Ω`,
  `𝓗^{n-1}`-a.e. on `∂Ω`.
* `Showcase.Glossary.graphHeight_eq`, `Showcase.Glossary.lipGraph_eq`: the height
  `⟨e, x⟩ - g (P_e x)` above the graph `Γ = lipGraph e g` of `g` over `e^⊥`, and `Γ` itself.
* `Showcase.Glossary.inner_graphNormal`: `graphNormal e g x` is the gradient of the height,
  normalized: `⟨ν_Γ(x), v⟩ = Dh(x) v / ‖Dh(x)‖`.
* `Showcase.Glossary.isTransversal_iff`: `IsTransversal e L ξ` means `L ‖P_e ξ‖ < ⟨e, ξ⟩`.
* `Showcase.Glossary.mem_lineSlice`, `Showcase.Glossary.coe_lineSlice`: the slice
  `lineSlice hm hv J hJ Ω y = {t | J y + t v ∈ Ω}`.
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace Showcase.Glossary

open BV BV.Euclidean

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-! ### Lipschitz domains -/

/-- **Lipschitz domain**, the library's definition unfolded: near each boundary point `x` (in an
open set `U ∋ x`), `Ω = {h > 0}` for a Lipschitz function `h : ℝⁿ → ℝ` that grows with unit speed
along a vector `e`, `h (y + t e) = h y + t`. In coordinates with `e = eₙ` one has
`h (y', yₙ) = yₙ - g (y')`, so `{h > 0}` is the region above the graph of `g`; the textbook form is
`isLipschitzDomain_iff`. -/
theorem isLipschitzDomain_iff_graphFun : IsLipschitzDomain Ω ↔ ∀ x ∈ frontier (Ω : Set ℝⁿ),
    ∃ (U : Opens ℝⁿ) (h : ℝⁿ → ℝ) (e : ℝⁿ) (K : ℝ≥0), x ∈ U ∧ LipschitzWith K h ∧
      (∀ (y : ℝⁿ) (t : ℝ), h (y + t • e) = h y + t) ∧ ∀ y ∈ U, y ∈ Ω ↔ 0 < h y :=
  Iff.rfl

/-- **Lipschitz domain**, textbook form: for each boundary point `x` there are a ball `B_r(x)`, a
unit vector `ν` and a Lipschitz function `g` on the hyperplane `ν^⊥` such that
`Ω ∩ B_r(x) = {y ∈ B_r(x) | g (P y) < ⟪y, ν⟫}`, with `P` the orthogonal projection onto `ν^⊥`.
In coordinates with `ν = eₙ`: `Ω ∩ B_r(x) = {y ∈ B_r(x) | yₙ > g (y₁, …, yₙ₋₁)}`. Neither
boundedness nor connectedness is part of the definition; `Ω = ∅` and `Ω = ℝⁿ` qualify. -/
theorem isLipschitzDomain_iff : IsLipschitzDomain Ω ↔ ∀ x ∈ frontier (Ω : Set ℝⁿ),
    ∃ r > 0, ∃ ν : ℝⁿ, ‖ν‖ = 1 ∧ ∃ (g : (ℝ ∙ ν)ᗮ → ℝ) (K : ℝ≥0), LipschitzWith K g ∧
      ∀ y ∈ ball x r, y ∈ Ω ↔ g ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto y) < inner ℝ y ν :=
  isLipschitzDomain_iff_ball

/-! ### The trace -/

/-- **The trace `tr f (x)`** of `f` at `x` from inside `Ω`: if there is a value `a` with
`⨍_{B_r(x)} 1_Ω |f - a| → 0` as `r → 0⁺`, then `traceOn Ω f x` is such a value (it is chosen); if
there is none, `traceOn Ω f x = 0`. By `traceOn_eq_of_tendsto` the value is unique at boundary
points of a Lipschitz domain; by `ae_hasTrace` in `BV/Main.lean` it exists at `𝓗^{n-1}`-a.e.
boundary point of a bounded Lipschitz domain, for `f ∈ BV(Ω)`. -/
theorem traceOn_spec (f : ℝⁿ → ℝ) (x : ℝⁿ) :
    ((∃ a : ℝ, Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r,
        (Ω : Set ℝⁿ).indicator (fun y ↦ |f y - a|) y) (𝓝[>] 0) (𝓝 0)) →
      Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r,
        (Ω : Set ℝⁿ).indicator (fun y ↦ |f y - traceOn Ω f x|) y) (𝓝[>] 0) (𝓝 0)) ∧
    ((¬ ∃ a : ℝ, Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r,
        (Ω : Set ℝⁿ).indicator (fun y ↦ |f y - a|) y) (𝓝[>] 0) (𝓝 0)) →
      traceOn Ω f x = 0) := by
  simp only [← hasTrace_iff_setAverage]
  exact ⟨hasTrace_traceOn, fun h ↦ by rw [traceOn, dite_eq_right h]⟩

/-- **Uniqueness of the trace**: at a boundary point `x` of a Lipschitz domain, for `f` integrable
on `Ω`, a value `a` with `⨍_{B_r(x)} 1_Ω |f - a| → 0` is unique, hence it is `traceOn Ω f x`. -/
theorem traceOn_eq_of_tendsto (hn : 0 < n) (hΩ : IsLipschitzDomain Ω) {f : ℝⁿ → ℝ}
    (hf : IntegrableOn f Ω) {x : ℝⁿ} (hx : x ∈ frontier (Ω : Set ℝⁿ)) {a : ℝ}
    (ha : Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r,
      (Ω : Set ℝⁿ).indicator (fun y ↦ |f y - a|) y) (𝓝[>] 0) (𝓝 0)) :
    traceOn Ω f x = a := by
  have : Nontrivial ℝⁿ := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  exact hΩ.traceOn_eq hf hx (hasTrace_iff_setAverage.2 ha)

/-! ### The boundary and the inner normal -/

/-- **The boundary of a bounded Lipschitz domain** has finite `𝓗^{n-1}`-measure, and it agrees
with the reduced boundary `∂*Ω` of `Ω` (that of `1_Ω` in `ℝⁿ`) up to an `𝓗^{n-1}`-null set. -/
theorem hausdorff_frontier (hn : 2 ≤ n) (hΩ : IsLipschitzDomain Ω)
    (hb : Bornology.IsBounded (Ω : Set ℝⁿ)) :
    (𝓗[n - 1] : Measure ℝⁿ) (frontier (Ω : Set ℝⁿ)) < ∞ ∧
      (𝓗[n - 1] : Measure ℝⁿ) (frontier (Ω : Set ℝⁿ) \
        reducedBoundary ⊤ ((Ω : Set ℝⁿ).indicator fun _ ↦ (1 : ℝ))) = 0 :=
  ⟨lt_top_iff_ne_top.2 (normalizedHausdorff_ne_top_iff.2
      (hΩ.hausdorff_frontier_lt_top hb (holderConjugate hn)).ne),
    normalizedHausdorff_eq_zero_iff.2
      (hΩ.hausdorff_frontier_diff_reducedBoundary hb (holderConjugate hn))⟩

/-- **The inner unit normal** `ν_Ω = reducedNormal ⊤ 1_Ω` of a bounded Lipschitz domain (a covector
`ℝⁿ →L[ℝ] ℝ`, applied to `v` in `BV/Main.lean`): at `𝓗^{n-1}`-a.e. `x ∈ ∂Ω`, `‖ν_Ω(x)‖ = 1`, and
`Ω` has density `1` in the half balls `B_r(x) ∩ {ν_Ω(x)(y - x) > 0}` and density `0` in the
opposite half balls `B_r(x) ∩ {ν_Ω(x)(y - x) < 0}` as `r → 0⁺`, so `ν_Ω(x)` points into `Ω`.
(A unit covector with these density properties is unique, by an elementary argument on the
half balls; this is not formalized here.) -/
theorem ae_innerNormal (hn : 2 ≤ n) (hΩ : IsLipschitzDomain Ω)
    (hb : Bornology.IsBounded (Ω : Set ℝⁿ)) :
    ∀ᵐ x ∂(𝓗[n - 1] : Measure ℝⁿ), x ∈ frontier (Ω : Set ℝⁿ) →
      ‖reducedNormal ⊤ ((Ω : Set ℝⁿ).indicator fun _ ↦ (1 : ℝ)) x‖ = 1 ∧
      Tendsto (fun r : ℝ ↦ (volume ((Ω : Set ℝⁿ) ∩ closedBall x r ∩
        {y | 0 < reducedNormal ⊤ ((Ω : Set ℝⁿ).indicator fun _ ↦ (1 : ℝ)) x (y - x)})).toReal /
        (volume (closedBall x r ∩
          {y | 0 < reducedNormal ⊤ ((Ω : Set ℝⁿ).indicator fun _ ↦ (1 : ℝ)) x (y - x)})).toReal)
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r : ℝ ↦ (volume ((Ω : Set ℝⁿ) ∩ closedBall x r ∩
        {y | reducedNormal ⊤ ((Ω : Set ℝⁿ).indicator fun _ ↦ (1 : ℝ)) x (y - x) < 0})).toReal /
        (volume (closedBall x r ∩
          {y | reducedNormal ⊤ ((Ω : Set ℝⁿ).indicator fun _ ↦ (1 : ℝ)) x (y - x) < 0})).toReal)
        (𝓝[>] 0) (𝓝 0) := by
  have h := hΩ.ae_tendsto_halfBall_density hb (holderConjugate hn)
  rw [← ae_normalizedHausdorff_iff] at h
  simpa only [halfBall, neg_apply, neg_pos, ← inter_assoc] using h

/-! ### Lipschitz graphs -/

section Graph

variable (e : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ)

/-- **Height above a Lipschitz graph** (`BV.graphHeight e g`): `h(x) = ⟨e, x⟩ - g (P_e x)`, with
`P_e = projOrth e` the orthogonal projection onto `e^⊥`. -/
theorem graphHeight_eq (x : ℝⁿ) : graphHeight e g x = inner ℝ e x - g (projOrth e x) :=
  rfl

/-- **Lipschitz graph** (`BV.lipGraph e g`): for `‖e‖ = 1`, the graph `{y + g(y) e : y ∈ e^⊥}` of
`g` over the hyperplane `e^⊥`, written as `{h = 0}`. -/
theorem lipGraph_eq : lipGraph e g = {x : ℝⁿ | inner ℝ e x = g (projOrth e x)} := by
  ext x
  exact sub_eq_zero

/-- **Normal of a Lipschitz graph** (`BV.graphNormal e g`): the normalized gradient of the height
`h = graphHeight e g`, `⟨ν_Γ(x), v⟩ = Dh(x) v / ‖Dh(x)‖`. It is a unit vector pointing into
`{h > 0}` wherever `h` is differentiable (`norm_graphNormal`), in particular at `𝓗^{n-1}`-a.e. point
of the graph, and `0` elsewhere. -/
theorem inner_graphNormal (x v : ℝⁿ) :
    inner ℝ (graphNormal e g x) v =
      fderiv ℝ (graphHeight e g) x v / ‖fderiv ℝ (graphHeight e g) x‖ := by
  rw [graphNormal, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
    LinearIsometryEquiv.norm_map, div_eq_inv_mul]

/-- **Transversal direction** (`BV.IsTransversal e L ξ`): `L ‖P_e ξ‖ < ⟨e, ξ⟩`; then every line
in direction `ξ` meets the graph of an `L`-Lipschitz `g` exactly once. -/
theorem isTransversal_iff (L : ℝ≥0) (ξ : ℝⁿ) :
    IsTransversal e L ξ ↔ (L : ℝ) * ‖projOrth e ξ‖ < inner ℝ e ξ :=
  Iff.rfl

end Graph

/-! ### Slices -/

section Slicing

variable {m : ℕ} (hm : m + 1 = n) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
  (J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (hJ : ∀ y, inner ℝ (J y) v = 0)

/-- **The slice of `Ω` on the line through `J y` in direction `v`**: for a unit vector `v` and a
linear isometry `J : ℝ^{n-1} → ℝⁿ` onto `v^⊥`, `lineSlice hm hv J hJ Ω y` is the open set
`Ω^y = {t ∈ ℝ | J y + t v ∈ Ω}`; the slices of `f` are `f^y(t) = f (J y + t v)` on `Ω^y`. -/
theorem mem_lineSlice {y : EuclideanSpace ℝ (Fin m)} {t : ℝ} :
    t ∈ lineSlice hm hv J hJ Ω y ↔ J y + t • v ∈ Ω :=
  Iff.rfl

/-- The slice `Ω^y` as a set: `{t | J y + t v ∈ Ω}`. -/
theorem coe_lineSlice (y : EuclideanSpace ℝ (Fin m)) :
    (lineSlice hm hv J hJ Ω y : Set ℝ) = {t | J y + t • v ∈ Ω} :=
  rfl

end Slicing

end Showcase.Glossary
