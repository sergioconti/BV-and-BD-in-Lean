/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Main

/-!
# Glossary: vector-valued `BV` functions

The notions of the library used for `u : ℝⁿ → ℝᵐ` in the `Vector` section of `BV/Main.lean`,
characterized in plain Mathlib terms and through the scalar notions of the earlier glossary files
(`lineDerivMeasure`, `MemBV`, `IsApproxJump`, ...). Throughout, `ℝᵐ = EuclideanSpace ℝ (Fin m)`,
and `u x i` is the `i`-th coordinate of `u x`.

The library defines the components of `u` in the orthonormal basis `stdOrthonormalBasis ℝ ℝᵐ`, a
basis chosen by Mathlib which need not be the coordinate basis. All notions below are nevertheless
independent of this choice, as the characterizations show (with the exception of the values of
`vapLim u` on `S_u`, which play no role).

## Main declarations

* `frobNorm_eq_sqrt`, `norm_le_frobNorm_le`: the Frobenius norm `|T|_F = (∑ T_ij²)^{1/2}` of a
  linear map, compared with the operator norm `‖T‖`.
* `vcomp_apply`: the components of `u` in the chosen orthonormal basis.
* `memBVVec_iff_coord`: `u ∈ BV(Ω; ℝᵐ)` iff all coordinates are in `BV(Ω)`.
* `derivMeasureVec_apply_coord`: `Du(A) v` has the coordinates `D_v u^i (A)`.
* `totalVariationVec_isLeast`: `|Du|` is the least measure dominating `|Du(A)|_F`.
* `varPushVec_eq`: `|Du|` as a measure on `ℝⁿ`.
* `polarExtVec_spec`, `polarExtVec_unique`: the polar decomposition `Du = σ |Du|`, `|σ|_F = 1`.
* `mem_approxDiscSetVec_iff`: the approximate discontinuity set `S_u`.
* `mem_jumpSetVec_iff`: the jump set `J_u`.
* `jumpTriple_spec`, `jumpTriple_unique`: the jump triple `(u⁺, u⁻, ν_u)`.
* `vapLim_spec`: the approximate limit `ũ(x)` at points of `Ω \ S_u`.
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology Module BV
open scoped ENNReal

noncomputable section

namespace Showcase.Glossary

variable {n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
local notation "ℝᵐ" => EuclideanSpace ℝ (Fin m)

/-- **The Frobenius norm** `|T|_F = (∑_{i,j} T_ij²)^{1/2}` of a linear map `T : ℝⁿ → ℝᵐ`, the
Euclidean norm of its matrix `T_ij = (T e_j)_i`. (Mathlib's `‖T‖` is the operator norm.) -/
theorem frobNorm_eq_sqrt (T : ℝⁿ →L[ℝ] ℝᵐ) :
    frobNorm T = √(∑ j : Fin n, ∑ i : Fin m, T (EuclideanSpace.single j 1) i ^ 2) := by
  rw [← frobNorm_sq_eq_matrix, Real.sqrt_sq (frobNorm_nonneg T)]

/-- The operator norm and the Frobenius norm are equivalent: `‖T‖ ≤ |T|_F ≤ √(min n m) ‖T‖`. -/
theorem norm_le_frobNorm_le (T : ℝⁿ →L[ℝ] ℝᵐ) :
    ‖T‖ ≤ frobNorm T ∧ frobNorm T ≤ √(min n m : ℕ) * ‖T‖ := by
  refine ⟨norm_le_frobNorm T, ?_⟩
  simpa using frobNorm_le_sqrt_min_mul_norm T

/-- **The components** `u^i = ⟪b_i, u⟫` of `u` in the orthonormal basis `b = stdOrthonormalBasis`
of `ℝᵐ` chosen by Mathlib. They are used in the definitions of the library; the statements of
`BV/Main.lean` do not depend on the choice of `b`. -/
theorem vcomp_apply (i : Fin (finrank ℝ ℝᵐ)) (x : ℝⁿ) :
    vcomp u i x = inner ℝ (stdOrthonormalBasis ℝ ℝᵐ i) (u x) := rfl

/-- **`u ∈ BV(Ω; ℝᵐ)`**: by definition all components `vcomp u i` are in `BV(Ω)`; equivalently,
all coordinates `u^i = u · i` are in `BV(Ω)` (or all `ℓ ∘ u`, `ℓ` linear: `memBVVec_iff_clm`). -/
theorem memBVVec_iff_coord : MemBVVec Ω u ↔ ∀ i : Fin m, MemBV Ω (fun x ↦ u x i) :=
  BV.memBVVec_iff_coord

/-- **The derivative `Du`** of `u ∈ BV(Ω; ℝᵐ)`, a vector measure on `Ω` with values in the linear
maps `ℝⁿ →L[ℝ] ℝᵐ` (matrices): `Du(A) v` is the vector with coordinates `D_v u^i (A)`, the
directional derivative measures of the coordinates. This determines `Du`. -/
theorem derivMeasureVec_apply_coord (hu : MemBVVec Ω u) (A : Set Ω) (v : ℝⁿ) (i : Fin m) :
    derivMeasureVec Ω u A v i = lineDerivMeasure Ω (fun x ↦ u x i) v A :=
  hu.derivMeasureVec_apply_coord A v i

/-- **The total variation measure `|Du|`** on `Ω`, with respect to the Frobenius norm: the least
measure `μ` with `|Du(A)|_F ≤ μ(A)` for all measurable `A`. Equivalently,
`|Du|(A) = sup ∑_k |Du(A_k)|_F` over the finite measurable partitions of `A`. -/
theorem totalVariationVec_isLeast :
    IsLeast {μ : Measure Ω | ∀ A, MeasurableSet A →
      ENNReal.ofReal (frobNorm (derivMeasureVec Ω u A)) ≤ μ A} (totalVariationVec Ω u) :=
  BV.isLeast_totalVariationVec u

/-- **`|Du|` as a measure on `ℝⁿ`**: the image of `totalVariationVec Ω u` under the inclusion
`Ω → ℝⁿ`; it vanishes outside `Ω`. -/
theorem varPushVec_eq : varPushVec Ω u = (totalVariationVec Ω u).map Subtype.val := rfl

/-- **The polar density `σ`** of `Du` (extended by `0` to `ℝⁿ`): `Du = σ |Du|`, with
`|σ|_F = 1` `|Du|`-a.e. (`Du(B ∩ Ω) v = ∫_B σ(x) v d|Du|`). It is unique up to `|Du|`-null sets
(`polarExtVec_unique`). -/
theorem polarExtVec_spec (hu : MemBVVec Ω u) :
    Measurable (polarExtVec Ω u) ∧
      (∀ᵐ x ∂(varPushVec Ω u), frobNorm (polarExtVec Ω u x) = 1) ∧
      (∀ x ∉ (Ω : Set ℝⁿ), polarExtVec Ω u x = 0) ∧
      ∀ (v : ℝⁿ) {B : Set ℝⁿ}, MeasurableSet B →
        derivMeasureVec Ω u (Subtype.val ⁻¹' B) v =
          ∫ x in B, polarExtVec Ω u x v ∂(varPushVec Ω u) :=
  hu.polarExtVec_spec

/-- Uniqueness of the polar density: any integrable `σ'` with `Du = σ' |Du|` is `σ` up to a
`|Du|`-null set. -/
theorem polarExtVec_unique (hu : MemBVVec Ω u) {σ' : ℝⁿ → ℝⁿ →L[ℝ] ℝᵐ}
    (hσ' : Integrable σ' (varPushVec Ω u))
    (h : ∀ (v : ℝⁿ) {B : Set ℝⁿ}, MeasurableSet B →
      derivMeasureVec Ω u (Subtype.val ⁻¹' B) v = ∫ x in B, σ' x v ∂(varPushVec Ω u)) :
    σ' =ᵐ[varPushVec Ω u] polarExtVec Ω u :=
  hu.polarExtVec_unique hσ' h

/-- **The approximate discontinuity set `S_u`**: the points `x` where `u` has no approximate
limit, i.e. there is no `z ∈ ℝᵐ` with `⨍_{B_r(x)} |u - z| → 0` as `r → 0`. -/
theorem mem_approxDiscSetVec_iff {x : ℝⁿ} :
    x ∈ approxDiscSetVec u ↔
      ¬ ∃ z : ℝᵐ, Tendsto (fun r ↦ ⨍ y in closedBall x r, ‖u y - z‖) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- **The jump set `J_u`**: the approximate jump points of `u`, those `x` with one-sided
approximate limits `a ≠ b` on the two sides of a hyperplane with unit normal `ν` (`IsApproxJump`,
as in the scalar case, now with values in `ℝᵐ`). -/
theorem mem_jumpSetVec_iff {x : ℝⁿ} :
    x ∈ jumpSetVec u ↔ ∃ (a b : ℝᵐ) (ν : ℝⁿ →L[ℝ] ℝ), IsApproxJump u x a b ν :=
  Iff.rfl

/-- **The jump triple `(u⁺, u⁻, ν_u)`** `= (upperTrace u x, lowerTrace u x, jumpNormal u x)`: at
`x ∈ J_u` a choice of one-sided limits and normal (unique up to exchanging the sides,
`jumpTriple_unique`); all three are `0` outside `J_u`. -/
theorem jumpTriple_spec {x : ℝⁿ} :
    (x ∈ jumpSetVec u →
        IsApproxJump u x (upperTrace u x) (lowerTrace u x) (jumpNormal u x)) ∧
      (x ∉ jumpSetVec u → upperTrace u x = 0 ∧ lowerTrace u x = 0 ∧ jumpNormal u x = 0) :=
  ⟨isApproxJump_of_mem, jumpTriple_eq_zero_of_notMem⟩

/-- The jump triple is unique up to `(u⁺, u⁻, ν_u) ↦ (u⁻, u⁺, -ν_u)`: any triple `(a, b, ν)`
describing a jump of `u` at `x ∈ Ω` is one of the two. -/
theorem jumpTriple_unique (hu : IntegrableOn u Ω) {x : ℝⁿ} (hx : x ∈ (Ω : Set ℝⁿ)) {a b : ℝᵐ}
    {ν : ℝⁿ →L[ℝ] ℝ} (h : IsApproxJump u x a b ν) :
    (a = upperTrace u x ∧ b = lowerTrace u x ∧ ν = jumpNormal u x) ∨
      (a = lowerTrace u x ∧ b = upperTrace u x ∧ ν = -jumpNormal u x) :=
  h.eq_jumpTriple (integrableNear_of_mem hu hx)

/-- **The approximate limit `ũ(x)`** `= vapLim u x`: for `u ∈ BV(Ω; ℝᵐ)` and `x ∈ Ω \ S_u` it is
the unique `z` with `⨍_{B_r(x)} |u - z| → 0`. `vapLim u` is measurable; its values on `S_u` (some
componentwise lower approximate limits) do not matter. -/
theorem vapLim_spec (hn : 0 < n) (hum : Measurable u) (hu : MemBVVec Ω u) :
    Measurable (vapLim u) ∧ ∀ x ∈ (Ω : Set ℝⁿ) \ approxDiscSetVec u, ∀ z : ℝᵐ,
      Tendsto (fun r ↦ ⨍ y in closedBall x r, ‖u y - z‖) (𝓝[>] 0) (𝓝 0) ↔ z = vapLim u x := by
  have : Nontrivial ℝⁿ := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  refine ⟨measurable_vapLim (measurable_vcomp hum), fun x hx z ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact HasApproxLimitVec.unique (integrableNear_of_mem hu.integrableOn hx.1) h
      (hasApproxLimitVec_vapLim (measurable_vcomp hum) hu hx.1 hx.2)
  · rintro rfl
    exact hasApproxLimitVec_vapLim (measurable_vcomp hum) hu hx.1 hx.2

end Showcase.Glossary
