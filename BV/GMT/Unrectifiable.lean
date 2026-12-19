/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.Rectifiable
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Purely unrectifiable sets

A set `A` is purely `(n-1)`-unrectifiable if it meets every countably rectifiable set (in the graph
form of `GMT/Rectifiable.lean`) in a set of `ℋ^{n-1}` measure zero. Every set of finite `ℋ^{n-1}`
measure splits into a countably rectifiable part and a purely unrectifiable part.

## Main declarations

* `IsCountablyRectifiable.iUnion`, `IsCountablyRectifiable.exists_measurableSet_superset`.
* `IsPurelyUnrectifiable`; `isPurelyUnrectifiable_iff_lipschitz`: tested on Lipschitz images of
  `ℝ^{n-1}`.
* `exists_isCountablyRectifiable_isPurelyUnrectifiable_diff`: the decomposition.
* `exists_isSigmaCompact_subset`: a measurable set of finite Hausdorff measure is, up to a null set,
  σ-compact.
-/

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BV

omit [FiniteDimensional ℝ E] in
/-- Countable unions of countably rectifiable sets are countably rectifiable. -/
theorem IsCountablyRectifiable.iUnion {S : ℕ → Set E} (h : ∀ i, IsCountablyRectifiable (S i)) :
    IsCountablyRectifiable (⋃ i, S i) := by
  choose V F L h1 h2 h3 using h
  refine ⟨fun k ↦ V k.unpair.1 k.unpair.2, fun k ↦ F k.unpair.1 k.unpair.2,
    fun k ↦ L k.unpair.1 k.unpair.2, fun k ↦ h1 _ _, fun k ↦ h2 _ _, ?_⟩
  refine iUnion_subset fun i x hx ↦ ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h3 i hx)
  have key : ∀ p : ℕ × ℕ, p = (i, j) → x ∈ range (F p.1 p.2) := by
    rintro p rfl; exact hj
  exact mem_iUnion.2 ⟨Nat.pair i j, key _ (Nat.unpair_pair i j)⟩

omit [FiniteDimensional ℝ E] in
theorem IsCountablyRectifiable.union {S T : Set E} (hS : IsCountablyRectifiable S)
    (hT : IsCountablyRectifiable T) : IsCountablyRectifiable (S ∪ T) := by
  have := IsCountablyRectifiable.iUnion (S := fun i ↦ if i = 0 then S else T)
    fun i ↦ by split_ifs <;> assumption
  refine this.mono fun x hx ↦ ?_
  rcases hx with hx | hx
  · exact mem_iUnion.2 ⟨0, by simpa using hx⟩
  · exact mem_iUnion.2 ⟨1, by simpa using hx⟩

/-- The empty set is countably rectifiable (in positive dimension). -/
theorem isCountablyRectifiable_empty (hn : 0 < finrank ℝ E) :
    IsCountablyRectifiable (∅ : Set E) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 hn
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hν : innerSL ℝ v ≠ 0 := fun h ↦ hv (by
    simpa using congrArg (fun f : E →L[ℝ] ℝ ↦ f v) h)
  exact ⟨fun _ ↦ LinearMap.ker ((innerSL ℝ v : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ), fun _ _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ finrank_ker_add_one _ hν, fun _ ↦ LipschitzWith.const 0, empty_subset _⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- A countably rectifiable set is contained in a measurable (even σ-compact) countably
rectifiable set. -/
theorem IsCountablyRectifiable.exists_measurableSet_superset {S : Set E}
    (h : IsCountablyRectifiable S) :
    ∃ T, S ⊆ T ∧ IsCountablyRectifiable T ∧ MeasurableSet T := by
  obtain ⟨V, F, L, h1, h2, h3⟩ := h
  refine ⟨⋃ i, range (F i), h3, ⟨V, F, L, h1, h2, subset_rfl⟩, MeasurableSet.iUnion fun i ↦ ?_⟩
  obtain ⟨K, hK, hKr⟩ := isSigmaCompact_range (h2 i).continuous
  rw [← hKr]
  exact MeasurableSet.iUnion fun j ↦ (hK j).isClosed.measurableSet

/-- `A` is purely `m`-unrectifiable: `ℋ^m(A ∩ S) = 0` for every countably rectifiable `S`. Used with
`m + 1 = finrank ℝ E`. -/
def IsPurelyUnrectifiable (m : ℕ) (A : Set E) : Prop :=
  ∀ S, IsCountablyRectifiable S → μH[(m : ℝ)] (A ∩ S) = 0

omit [FiniteDimensional ℝ E] in
theorem IsPurelyUnrectifiable.mono {m : ℕ} {A B : Set E} (h : IsPurelyUnrectifiable m B)
    (hAB : A ⊆ B) : IsPurelyUnrectifiable m A := fun S hS ↦
  measure_mono_null (inter_subset_inter_left _ hAB) (h S hS)

/-- **Decomposition into a rectifiable and a purely unrectifiable part.** -/
theorem exists_isCountablyRectifiable_isPurelyUnrectifiable_diff (hn : 0 < finrank ℝ E) (m : ℕ)
    {A : Set E} (hA : μH[(m : ℝ)] A ≠ ∞) :
    ∃ T, IsCountablyRectifiable T ∧ MeasurableSet T ∧ IsPurelyUnrectifiable m (A \ T) := by
  set P : Set E → Prop := fun T ↦ IsCountablyRectifiable T ∧ MeasurableSet T with hP
  set s : Set ℝ≥0∞ := (fun T ↦ μH[(m : ℝ)] (A ∩ T)) '' {T | P T} with hs
  have hne : s.Nonempty :=
    ⟨_, ∅, ⟨isCountablyRectifiable_empty hn, MeasurableSet.empty⟩, rfl⟩
  obtain ⟨x, -, hxlim, hxs⟩ := exists_seq_tendsto_sSup hne (OrderTop.bddAbove s)
  choose T hT hTx using hxs
  set T₀ := ⋃ k, T k with hT₀
  have hT₀P : P T₀ := ⟨IsCountablyRectifiable.iUnion fun k ↦ (hT k).1,
    MeasurableSet.iUnion fun k ↦ (hT k).2⟩
  have hle : μH[(m : ℝ)] (A ∩ T₀) ≤ sSup s := le_sSup ⟨T₀, hT₀P, rfl⟩
  have hge : sSup s ≤ μH[(m : ℝ)] (A ∩ T₀) := by
    refine le_of_tendsto' hxlim fun k ↦ ?_
    rw [← hTx k]
    exact measure_mono (inter_subset_inter_right _ (subset_iUnion T k))
  refine ⟨T₀, hT₀P.1, hT₀P.2, fun S hS ↦ ?_⟩
  obtain ⟨S', hSS', hS'r, hS'm⟩ := hS.exists_measurableSet_superset
  have hU : P (T₀ ∪ S') := ⟨hT₀P.1.union hS'r, hT₀P.2.union hS'm⟩
  have h1 : μH[(m : ℝ)] (A ∩ (T₀ ∪ S')) ≤ sSup s := le_sSup ⟨_, hU, rfl⟩
  rw [← measure_inter_add_sdiff (A ∩ (T₀ ∪ S')) hT₀P.2] at h1
  have e1 : A ∩ (T₀ ∪ S') ∩ T₀ = A ∩ T₀ := by
    ext; simp only [mem_inter_iff, mem_union]; tauto
  have e2 : (A ∩ (T₀ ∪ S')) \ T₀ = (A \ T₀) ∩ S' := by
    ext; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
  rw [e1, e2] at h1
  have hfin : μH[(m : ℝ)] (A ∩ T₀) ≠ ∞ := ne_top_of_le_ne_top hA (measure_mono inter_subset_left)
  have h2 : μH[(m : ℝ)] (A \ T₀ ∩ S') = 0 := by
    have := le_antisymm hle hge
    rw [← this] at h1
    exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hfin (by rwa [add_zero]))
  exact measure_mono_null (inter_subset_inter_right _ hSS') h2

/-- A measurable set of finite Hausdorff measure contains a σ-compact set of full measure. -/
theorem exists_isSigmaCompact_subset {d : ℝ} {A : Set E} (hA : MeasurableSet A)
    (hfin : μH[d] A ≠ ∞) : ∃ K ⊆ A, IsSigmaCompact K ∧ μH[d] (A \ K) = 0 := by
  set μ := (μH[d] : Measure E).restrict A with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hk : ∀ k : ℕ, ∃ K ⊆ A, IsCompact K ∧ μ (A \ K) < ((k : ℝ≥0∞) + 1)⁻¹ := fun k ↦
    hA.exists_isCompact_sdiff_lt (measure_ne_top μ A) (by simp)
  choose K hKA hKc hKμ using hk
  refine ⟨⋃ k, K k, iUnion_subset hKA, ⟨K, hKc, rfl⟩, ?_⟩
  have h1 : ∀ k : ℕ, μ (A \ ⋃ k, K k) ≤ ((k : ℝ≥0∞) + 1)⁻¹ := fun k ↦
    (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K k))).trans (hKμ k).le
  have h2 : μ (A \ ⋃ k, K k) = 0 := by
    have hl : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    exact le_antisymm (ge_of_tendsto' hl h1) bot_le
  rwa [hμ, Measure.restrict_apply' hA, inter_eq_left.2 sdiff_subset] at h2

/-- **Pure unrectifiability with Lipschitz maps on `ℝ^{n-1}`**: for `n = k + 1`, `A` is purely
`(n-1)`-unrectifiable iff `μH[n-1](A ∩ F(ℝᵏ)) = 0` for every Lipschitz `F : ℝᵏ → E`. -/
theorem isPurelyUnrectifiable_iff_lipschitz {k : ℕ} (hk : finrank ℝ E = k + 1) {A : Set E} :
    IsPurelyUnrectifiable k A ↔
      ∀ (F : EuclideanSpace ℝ (Fin k) → E) (L : ℝ≥0), LipschitzWith L F →
        μH[(k : ℝ)] (A ∩ range F) = 0 := by
  constructor
  · intro h F L hF
    refine h _ ((isCountablyRectifiable_iff_lipschitz hk).2 ⟨fun _ ↦ F, fun _ ↦ ⟨L, hF⟩, ?_⟩)
    exact subset_iUnion (fun _ : ℕ ↦ range F) 0
  · intro h S hS
    obtain ⟨F, hF, hSF⟩ := (isCountablyRectifiable_iff_lipschitz hk).1 hS
    refine measure_mono_null (inter_subset_inter_right _ hSF) ?_
    rw [inter_iUnion]
    exact measure_iUnion_null fun i ↦ h (F i) _ (hF i).choose_spec

end BV
