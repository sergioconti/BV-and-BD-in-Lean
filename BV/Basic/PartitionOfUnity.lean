/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Basic.Density

/-!
# A locally finite smooth partition of unity of an open set

For `Ω : Opens E` we construct test functions `ζ n ∈ 𝓓(Ω, ℝ)`, `n ∈ ℕ`, with `ζ n ≥ 0`,
`∑_{n < N} ζ n ≤ 1`, and such that every compact `K ⊆ Ω` has an open neighbourhood `U` and an
index `N` with `ζ n = 0` on `U` for `n ≥ N` and `∑_{n<N} ζ n = 1` on `U`. The construction is
the telescoping one: `ζ n = ψ n ∏_{i<n} (1 - ψ i)` for cutoffs `ψ n` adapted to a compact
exhaustion.

## Main declarations

* `exists_partitionOfUnity_nat`: the partition of unity.
* `TestFunction.smulSmooth`: the product of a test function with a smooth scalar function.
-/

open MeasureTheory TopologicalSpace Set Function Filter
open scoped Distributions ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open TestFunction

namespace BV

omit [FiniteDimensional ℝ E] in
/-- Multiplication of a test function by a smooth scalar function. -/
def _root_.TestFunction.smulSmooth (g : E → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (φ : 𝓓(Ω, F)) : 𝓓(Ω, F) :=
  ⟨fun x ↦ g x • φ x, hg.smul φ.contDiff,
    φ.hasCompactSupport.mono' ((support_smul_subset_right g (⇑φ)).trans subset_closure),
    (closure_mono (support_smul_subset_right g (⇑φ))).trans φ.tsupport_subset⟩

omit [FiniteDimensional ℝ E] in
theorem _root_.TestFunction.smulSmooth_apply (g : E → ℝ) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (φ : 𝓓(Ω, F)) (x : E) : smulSmooth g hg φ x = g x • φ x := rfl

theorem exists_partitionOfUnity_nat (Ω : Opens E) :
    ∃ ζ : ℕ → 𝓓(Ω, ℝ), (∀ n x, 0 ≤ ζ n x) ∧ (∀ N x, ∑ n ∈ Finset.range N, ζ n x ≤ 1) ∧
      ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ (U : Set E) (N : ℕ), IsOpen U ∧ K ⊆ U ∧
        (∀ n, N ≤ n → ∀ x ∈ U, ζ n x = 0) ∧ ∀ x ∈ U, ∑ n ∈ Finset.range N, ζ n x = 1 := by
  obtain ⟨X⟩ : Nonempty (CompactExhaustion Ω) := inferInstance
  have hKc (n) : IsCompact (Subtype.val '' X n : Set E) :=
    (X.isCompact n).image continuous_subtype_val
  have hUo (n) : IsOpen (Subtype.val '' interior (X (n + 1)) : Set E) :=
    Ω.isOpen.isOpenMap_subtype_val _ isOpen_interior
  choose ψ hψ01 hψ1 hψU using fun n ↦ exists_cutoff (Ω := Ω) (hKc n) (hUo n)
    (image_mono (X.subset_interior_succ n)) (Subtype.coe_image_subset _ _)
  set P : ℕ → E → ℝ := fun N x ↦ ∏ i ∈ Finset.range N, (1 - ψ i x) with hP
  have hPs (N) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (P N) :=
    contDiff_prod fun i _ ↦ contDiff_const.sub (ψ i).contDiff
  have hP0 (N) (x) : 0 ≤ P N x := Finset.prod_nonneg fun i _ ↦ sub_nonneg.2 (hψ01 i x).2
  let ζ : ℕ → 𝓓(Ω, ℝ) := fun n ↦ smulSmooth (P n) (hPs n) (ψ n)
  have hζ (n) (x) : ζ n x = P n x * ψ n x := rfl
  have hsum (N) (x) : ∑ n ∈ Finset.range N, ζ n x = 1 - P N x := by
    induction N with
    | zero => simp [hP]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hζ]
      simp only [hP, Finset.prod_range_succ]
      ring
  refine ⟨ζ, fun n x ↦ by rw [hζ]; exact mul_nonneg (hP0 n x) (hψ01 n x).1,
    fun N x ↦ by rw [hsum]; linarith [hP0 N x], fun K hK hKΩ ↦ ?_⟩
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set Ω) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by simpa using hKΩ)]
    exact hK
  obtain ⟨m, hm⟩ := X.exists_superset_of_isCompact hK'
  have hone (x : E) (hx : x ∈ Subtype.val '' interior (X (m + 1))) : ψ (m + 1) x = 1 := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact hψ1 (m + 1) _ ⟨y, interior_subset hy, rfl⟩
  have hPz (n) (hn : m + 1 < n) (x : E) (hx : x ∈ Subtype.val '' interior (X (m + 1))) :
      P n x = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.2 hn) (by rw [hone x hx, sub_self])
  refine ⟨Subtype.val '' interior (X (m + 1)), m + 2, hUo m, fun x hx ↦ ?_, fun n hn x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact ⟨⟨x, hKΩ hx⟩, X.subset_interior_succ m (hm hx), rfl⟩
  · rw [hζ, hPz n (by omega) x hx, zero_mul]
  · rw [hsum, hPz (m + 2) (by omega) x hx, sub_zero]

end BV
