/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Hahn–Banach extension through a linear map

A variant of `exists_extension_of_le_sublinear`: if `T : V →ₗ[ℝ] W`, `L : V →ₗ[ℝ] ℝ` and
`N : W → ℝ` is sublinear with `L v ≤ N (T v)` for all `v`, then there is `Λ : W →ₗ[ℝ] ℝ`
with `Λ ∘ T = L` and `Λ ≤ N`. The map `T` need not be injective: the bound forces `L` to vanish
on `ker T`.

This is how we extend functionals defined on smooth test functions to all compactly supported
continuous functions.

## Main declarations

* `LinearMap.exists_extension_of_le_sublinear_comp`: the extension above.
-/

namespace LinearMap


variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Hahn–Banach**, extension through a linear map `T : V →ₗ[ℝ] W`. -/
theorem exists_extension_of_le_sublinear_comp (T : V →ₗ[ℝ] W) (L : V →ₗ[ℝ] ℝ) (N : W → ℝ)
    (N_hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (N_add : ∀ x y, N (x + y) ≤ N x + N y) (hL : ∀ v, L v ≤ N (T v)) :
    ∃ Λ : W →ₗ[ℝ] ℝ, Λ ∘ₗ T = L ∧ ∀ w, Λ w ≤ N w := by
  have N_0 : N 0 = 0 := by grind [N_hom 2 (by norm_num) 0, smul_zero]
  have hker : ker T ≤ ker L := by
    intro v hv
    rw [mem_ker] at hv ⊢
    have h₁ := hL v
    have h₂ := hL (-v)
    rw [map_neg, map_neg, hv, neg_zero, N_0] at h₂
    rw [hv, N_0] at h₁
    linarith
  let f : W →ₗ.[ℝ] ℝ :=
    ⟨range T, (ker T).liftQ L hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap⟩
  have hf : ∀ v, f ⟨T v, mem_range_self T v⟩ = L v := by
    intro v
    have : (⟨T v, mem_range_self T v⟩ : range T) =
        T.quotKerEquivRange (Submodule.Quotient.mk v) := by
      ext; simp
    change (ker T).liftQ L hker (T.quotKerEquivRange.symm _) = L v
    rw [this, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  obtain ⟨Λ, hΛf, hΛN⟩ := exists_extension_of_le_sublinear f N N_hom N_add (by
    rintro ⟨_, v, rfl⟩
    rw [hf]
    exact hL v)
  refine ⟨Λ, ?_, hΛN⟩
  ext v
  rw [comp_apply, ← hf v]
  exact hΛf ⟨T v, mem_range_self T v⟩

end LinearMap

