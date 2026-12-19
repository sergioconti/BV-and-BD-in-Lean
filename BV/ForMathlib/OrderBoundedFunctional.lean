/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Jordan decomposition of order-bounded linear functionals

Let `M` be a real vector lattice (a lattice-ordered real vector space), and `Λ : M →ₗ[ℝ] ℝ`
a linear functional which is *order bounded*: for every `φ ≥ 0`, `Λ` is bounded above on the
order interval `[0, φ]`. Then `Λ` is the difference of two positive linear functionals. The
positive part is given on the positive cone by
$$ Λ^+(φ) = \sup \{ Λ ψ : 0 ≤ ψ ≤ φ \}, $$
which is additive by the Riesz decomposition property, and extended to `M` by
`Λ⁺ f = Λ⁺ f⁺ - Λ⁺ f⁻`.

The main application is `M = C_c(X, ℝ)`, where combined with the Riesz–Markov–Kakutani theorem
for positive functionals this represents order-bounded functionals by signed measures.

## Main declarations

* `LinearMap.IsOrderBounded Λ`: `Λ` is bounded above on all order intervals `[0, φ]`.
* `LinearMap.supIcc Λ φ = sSup (Λ '' [0, φ])`.
* `LinearMap.posPart Λ hΛ : M →ₚ[ℝ] ℝ`: the positive part `Λ⁺`.
* `LinearMap.negPart Λ hΛ : M →ₚ[ℝ] ℝ`: the negative part `Λ⁻ = Λ⁺ - Λ`.
* `LinearMap.posPart_sub_negPart`: `Λ = Λ⁺ - Λ⁻`.
* `LinearMap.negPart_apply_of_nonneg`: `Λ⁻ φ = sup { -Λ ψ : 0 ≤ ψ ≤ φ }` for `φ ≥ 0`.
* `LinearMap.posPart_le`: `Λ⁺` is the least positive functional dominating `Λ`.
-/

open Set

noncomputable section

namespace LinearMap


variable {M : Type*} [AddCommGroup M] [Lattice M] [Module ℝ M]
  (Λ : M →ₗ[ℝ] ℝ)

/-- A linear functional is *order bounded* if it is bounded above on every order interval
`[0, φ]` with `φ ≥ 0`. (By linearity this is equivalent to boundedness on all order
intervals.) -/
def IsOrderBounded : Prop :=
  ∀ φ : M, 0 ≤ φ → BddAbove (Λ '' Icc 0 φ)

/-- `supIcc Λ φ` is the supremum of `Λ` on the order interval `[0, φ]`. -/
def supIcc (φ : M) : ℝ :=
  sSup (Λ '' Icc 0 φ)

variable {Λ}

/-- A convenient criterion for order boundedness: domination by a quantity which is monotone
on the positive cone (such as `C * ‖·‖` for a lattice norm). -/
theorem isOrderBounded_of_le {N : M → ℝ} (hN : ∀ ψ φ, 0 ≤ ψ → ψ ≤ φ → N ψ ≤ N φ)
    (h : ∀ ψ, 0 ≤ ψ → Λ ψ ≤ N ψ) : IsOrderBounded Λ := by
  intro φ _
  refine ⟨N φ, ?_⟩
  rintro _ ⟨ψ, ⟨hψ₀, hψ⟩, rfl⟩
  exact (h ψ hψ₀).trans (hN ψ φ hψ₀ hψ)

theorem le_supIcc (hΛ : IsOrderBounded Λ) {φ ψ : M} (h₀ : 0 ≤ ψ) (h : ψ ≤ φ) :
    Λ ψ ≤ supIcc Λ φ :=
  le_csSup (hΛ φ (h₀.trans h)) ⟨ψ, ⟨h₀, h⟩, rfl⟩

theorem supIcc_le {φ : M} (hφ : 0 ≤ φ) {c : ℝ} (h : ∀ ψ, 0 ≤ ψ → ψ ≤ φ → Λ ψ ≤ c) :
    supIcc Λ φ ≤ c :=
  csSup_le ((nonempty_Icc.2 hφ).image _) (by rintro _ ⟨ψ, ⟨h₀, h₁⟩, rfl⟩; exact h ψ h₀ h₁)

theorem supIcc_nonneg (hΛ : IsOrderBounded Λ) {φ : M} (hφ : 0 ≤ φ) : 0 ≤ supIcc Λ φ := by
  simpa using le_supIcc hΛ le_rfl hφ

theorem le_supIcc_self (hΛ : IsOrderBounded Λ) {φ : M} (hφ : 0 ≤ φ) : Λ φ ≤ supIcc Λ φ :=
  le_supIcc hΛ hφ le_rfl

@[simp]
theorem supIcc_zero : supIcc Λ 0 = 0 := by
  simp [supIcc]

variable [IsOrderedAddMonoid M]

omit [Module ℝ M] in
/-- **Riesz decomposition**: if `0 ≤ ψ ≤ φ₁ + φ₂`, then `ψ - ψ ⊓ φ₁ ≤ φ₂`, so that
`ψ = ψ ⊓ φ₁ + (ψ - ψ ⊓ φ₁)` splits `ψ` into pieces below `φ₁` and `φ₂`. -/
theorem sub_inf_le_of_le_add {ψ φ₁ φ₂ : M} (hφ₂ : 0 ≤ φ₂) (h : ψ ≤ φ₁ + φ₂) :
    ψ - ψ ⊓ φ₁ ≤ φ₂ := by
  rw [sub_le_comm]
  exact le_inf (sub_le_self _ hφ₂) (sub_le_iff_le_add.2 h)

/-- `supIcc Λ` is additive on the positive cone. -/
theorem supIcc_add (hΛ : IsOrderBounded Λ) {φ₁ φ₂ : M} (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂) :
    supIcc Λ (φ₁ + φ₂) = supIcc Λ φ₁ + supIcc Λ φ₂ := by
  apply le_antisymm
  · refine supIcc_le (add_nonneg hφ₁ hφ₂) fun ψ h₀ h ↦ ?_
    calc Λ ψ = Λ (ψ ⊓ φ₁) + Λ (ψ - ψ ⊓ φ₁) := by rw [← map_add, add_sub_cancel]
      _ ≤ supIcc Λ φ₁ + supIcc Λ φ₂ :=
        add_le_add (le_supIcc hΛ (le_inf h₀ hφ₁) inf_le_right)
          (le_supIcc hΛ (sub_nonneg.2 inf_le_left) (sub_inf_le_of_le_add hφ₂ h))
  · have key : ∀ ψ₁, 0 ≤ ψ₁ → ψ₁ ≤ φ₁ → Λ ψ₁ + supIcc Λ φ₂ ≤ supIcc Λ (φ₁ + φ₂) := by
      intro ψ₁ h₀ h
      rw [← le_sub_iff_add_le']
      refine supIcc_le hφ₂ fun ψ₂ h₀' h' ↦ ?_
      rw [le_sub_iff_add_le', ← map_add]
      exact le_supIcc hΛ (add_nonneg h₀ h₀') (add_le_add h h')
    rw [← le_sub_iff_add_le]
    exact supIcc_le hφ₁ fun ψ h₀ h ↦ le_sub_iff_add_le.2 (key ψ h₀ h)

omit [IsOrderedAddMonoid M] in
/-- `supIcc Λ` is positively homogeneous on the positive cone. -/
theorem supIcc_smul [PosSMulMono ℝ M] (hΛ : IsOrderBounded Λ) {c : ℝ} (hc : 0 ≤ c) {φ : M}
    (hφ : 0 ≤ φ) : supIcc Λ (c • φ) = c * supIcc Λ φ := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  apply le_antisymm
  · refine supIcc_le (smul_nonneg hc.le hφ) fun ψ h₀ h ↦ ?_
    have h' : c⁻¹ • ψ ≤ φ := by
      simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using
        smul_le_smul_of_nonneg_left h (inv_nonneg.2 hc.le)
    calc Λ ψ = c * Λ (c⁻¹ • ψ) := by
          rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      _ ≤ c * supIcc Λ φ :=
        mul_le_mul_of_nonneg_left (le_supIcc hΛ (smul_nonneg (inv_nonneg.2 hc.le) h₀) h') hc.le
  · rw [← le_div_iff₀' hc]
    refine supIcc_le hφ fun ψ h₀ h ↦ (le_div_iff₀' hc).2 ?_
    rw [← smul_eq_mul, ← map_smul]
    exact le_supIcc hΛ (smul_nonneg hc.le h₀) (smul_le_smul_of_nonneg_left h hc.le)

/-- The underlying function of the positive part `Λ⁺`. -/
def posPartFun (Λ : M →ₗ[ℝ] ℝ) (f : M) : ℝ :=
  supIcc Λ f⁺ - supIcc Λ f⁻

/-- `Λ⁺ (a - b) = supIcc a - supIcc b` for any decomposition with `a, b ≥ 0`. -/
theorem posPartFun_eq_of_eq_sub (hΛ : IsOrderBounded Λ) {f a b : M} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : f = a - b) : posPartFun Λ f = supIcc Λ a - supIcc Λ b := by
  have h' : f⁺ + b = a + f⁻ := by
    rw [← sub_eq_sub_iff_add_eq_add, posPart_sub_negPart, h]
  have := congrArg (supIcc Λ) h'
  rw [supIcc_add hΛ (posPart_nonneg f) hb, supIcc_add hΛ ha (negPart_nonneg f)] at this
  rw [posPartFun]
  linarith

variable [PosSMulMono ℝ M]

variable (Λ) in
/-- The positive part `Λ⁺` of an order-bounded linear functional, given on the positive cone
by `Λ⁺ φ = sup { Λ ψ : 0 ≤ ψ ≤ φ }`. -/
def posPart (hΛ : IsOrderBounded Λ) : M →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := posPartFun Λ
      map_add' f g := by
        rw [posPartFun_eq_of_eq_sub hΛ (add_nonneg (posPart_nonneg f) (posPart_nonneg g))
            (add_nonneg (negPart_nonneg f) (negPart_nonneg g)),
          supIcc_add hΛ (posPart_nonneg f) (posPart_nonneg g),
          supIcc_add hΛ (negPart_nonneg f) (negPart_nonneg g), posPartFun, posPartFun]
        · ring
        · nth_rw 1 [← posPart_sub_negPart f, ← posPart_sub_negPart g]
          abel
      map_smul' c f := by
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · rw [posPartFun_eq_of_eq_sub hΛ (smul_nonneg hc (posPart_nonneg f))
              (smul_nonneg hc (negPart_nonneg f)),
            supIcc_smul hΛ hc (posPart_nonneg f), supIcc_smul hΛ hc (negPart_nonneg f),
            posPartFun]
          · ring
          · rw [← smul_sub, posPart_sub_negPart]
        · have hc' : 0 ≤ -c := neg_nonneg.2 hc
          rw [posPartFun_eq_of_eq_sub hΛ (smul_nonneg hc' (negPart_nonneg f))
              (smul_nonneg hc' (posPart_nonneg f)),
            supIcc_smul hΛ hc' (posPart_nonneg f), supIcc_smul hΛ hc' (negPart_nonneg f),
            posPartFun]
          · ring
          · rw [← smul_sub, neg_smul, ← smul_neg, neg_sub, posPart_sub_negPart] }
    (fun f hf ↦ by
      change 0 ≤ posPartFun Λ f
      rw [posPartFun_eq_of_eq_sub hΛ hf le_rfl (sub_zero f).symm, supIcc_zero, sub_zero]
      exact supIcc_nonneg hΛ hf)

theorem posPart_apply (hΛ : IsOrderBounded Λ) (f : M) :
    posPart Λ hΛ f = supIcc Λ f⁺ - supIcc Λ f⁻ :=
  rfl

theorem posPart_apply_of_nonneg (hΛ : IsOrderBounded Λ) {φ : M} (hφ : 0 ≤ φ) :
    posPart Λ hΛ φ = supIcc Λ φ := by
  change posPartFun Λ φ = _
  rw [posPartFun_eq_of_eq_sub hΛ hφ le_rfl (sub_zero φ).symm, supIcc_zero,
    sub_zero]

/-- `Λ⁺` dominates `Λ` on the positive cone. -/
theorem le_posPart (hΛ : IsOrderBounded Λ) {φ : M} (hφ : 0 ≤ φ) : Λ φ ≤ posPart Λ hΛ φ := by
  rw [posPart_apply_of_nonneg hΛ hφ]
  exact le_supIcc_self hΛ hφ

/-- `Λ⁺` is the least positive functional dominating `Λ` on the positive cone. -/
theorem posPart_le (hΛ : IsOrderBounded Λ) (μ : M →ₚ[ℝ] ℝ) (hμ : ∀ φ, 0 ≤ φ → Λ φ ≤ μ φ)
    {φ : M} (hφ : 0 ≤ φ) : posPart Λ hΛ φ ≤ μ φ := by
  rw [posPart_apply_of_nonneg hΛ hφ]
  exact supIcc_le hφ fun ψ h₀ h ↦ (hμ ψ h₀).trans (μ.monotone' h)

variable (Λ) in
/-- The negative part `Λ⁻ = Λ⁺ - Λ` of an order-bounded linear functional. -/
def negPart (hΛ : IsOrderBounded Λ) : M →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ ((posPart Λ hΛ).toLinearMap - Λ)
    (fun _ hφ ↦ sub_nonneg.2 (le_posPart hΛ hφ))

theorem negPart_apply (hΛ : IsOrderBounded Λ) (f : M) :
    negPart Λ hΛ f = posPart Λ hΛ f - Λ f :=
  rfl

omit [PosSMulMono ℝ M] in
/-- If `Λ` is order bounded, so is `-Λ`. -/
theorem IsOrderBounded.neg (hΛ : IsOrderBounded Λ) : IsOrderBounded (-Λ) := by
  intro φ hφ
  refine ⟨supIcc Λ φ - Λ φ, ?_⟩
  rintro _ ⟨ψ, ⟨h₀, h⟩, rfl⟩
  have := le_supIcc hΛ (sub_nonneg.2 h) (sub_le_self φ h₀)
  rw [map_sub] at this
  simp only [LinearMap.neg_apply]
  linarith

omit [PosSMulMono ℝ M] in
/-- On the positive cone, `supIcc Λ φ - Λ φ = supIcc (-Λ) φ`. -/
theorem supIcc_sub_eq_supIcc_neg (hΛ : IsOrderBounded Λ) {φ : M} (hφ : 0 ≤ φ) :
    supIcc Λ φ - Λ φ = supIcc (-Λ) φ := by
  apply le_antisymm
  · rw [sub_le_iff_le_add]
    refine supIcc_le hφ fun ψ h₀ h ↦ ?_
    have := le_supIcc hΛ.neg (sub_nonneg.2 h) (sub_le_self φ h₀)
    simp only [LinearMap.neg_apply, map_sub] at this
    linarith
  · refine supIcc_le hφ fun ψ h₀ h ↦ ?_
    have := le_supIcc hΛ (sub_nonneg.2 h) (sub_le_self φ h₀)
    simp only [LinearMap.neg_apply, map_sub] at this ⊢
    linarith

/-- On the positive cone, `Λ⁻ φ = sup { -Λ ψ : 0 ≤ ψ ≤ φ }`. -/
theorem negPart_apply_of_nonneg (hΛ : IsOrderBounded Λ) {φ : M} (hφ : 0 ≤ φ) :
    negPart Λ hΛ φ = supIcc (-Λ) φ := by
  rw [negPart_apply, posPart_apply_of_nonneg hΛ hφ, supIcc_sub_eq_supIcc_neg hΛ hφ]

/-- **Jordan decomposition**: `Λ = Λ⁺ - Λ⁻`. -/
theorem posPart_sub_negPart (hΛ : IsOrderBounded Λ) (f : M) :
    posPart Λ hΛ f - negPart Λ hΛ f = Λ f := by
  rw [negPart_apply]
  ring

end LinearMap

