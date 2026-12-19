/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Fine.Combinatorics
import BV.Fine.Normals
import BV.DeGiorgi.Rectifiability

/-!
# The Federer–Vol'pert theorem for bounded scalar BV functions

Let `f ∈ BV(Ω)` be bounded, `Ω` bounded. Then the approximate discontinuity set `S_f` is, up to a
`μH[n-1]`-null set, contained in a countably rectifiable set, and `μH[n-1](S_f ∖ J_f) = 0`, where
`J_f` is the set of approximate jump points.

## Main declarations

* `federerVolpert_bounded`: the theorem for bounded `Ω`.
* `federerVolpert_bounded'`: the same for arbitrary open `Ω`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem isCountablyRectifiable_iUnion {ι : Type*} [Countable ι] [Nonempty ι] (S : ι → Set E)
    (h : ∀ i, IsCountablyRectifiable (S i)) : IsCountablyRectifiable (⋃ i, S i) := by
  choose V F L hV hF hS using h
  refine isCountablyRectifiable_of_countable (ι := ι × ℕ) (fun a ↦ V a.1 a.2) (fun a ↦ F a.1 a.2)
    (fun a ↦ L a.1 a.2) (fun a ↦ hV a.1 a.2) (fun a ↦ hF a.1 a.2) ?_
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hS i hi)
  exact mem_iUnion.2 ⟨(i, k), hk⟩

theorem hasDensity_iff_ratioD [Nontrivial E] {t : ℝ} {A : Set E} {x : E} :
    HasDensity t A x ↔ Tendsto (ratioD (fun r ↦ closedBall x r) A) (𝓝[>] 0) (𝓝 t) := by
  unfold HasDensity
  rw [show ratioD (fun r ↦ closedBall x r) A = volRatio A x from
    funext (volRatio_eq_closedBall A x)]

/-- **Federer–Vol'pert** for bounded scalar `BV` functions on bounded open sets. -/
theorem federerVolpert_bounded (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfi : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ R : Set E, IsCountablyRectifiable R ∧
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] ({x | x ∈ (Ω : Set E) ∧ x ∈ approxDiscSet f} \ R) = 0 ∧
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
        ({x | x ∈ (Ω : Set E) ∧ x ∈ approxDiscSet f} \ jumpSet f) = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨T, hTc, hTd, hTBV⟩ := exists_countable_dense_good_levels hΩ hf hfi hV
  have hTne : T.Nonempty := hTd.nonempty
  have hmeas : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  set ind : ℝ → E → ℝ := fun t ↦ {y : E | t < f y}.indicator fun _ ↦ (1 : ℝ) with hind
  set N : Set E := ⋃ t ∈ T, ({x | x ∈ (Ω : Set E) ∧ ¬ HasDensity 0 {y | t < f y} x ∧
      ¬ HasDensity 1 {y | t < f y} x} \ reducedBoundary Ω (ind t)) with hN
  have hNnull : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] N = 0 :=
    (measure_biUnion_null_iff hTc).2 fun t ht ↦
      hausdorff_null_essentialBoundary_sdiff (hmeas t) (hTBV t ht) hp
  set R : Set E := ⋃ t ∈ T, reducedBoundary Ω (ind t) with hR
  have hRrect : IsCountablyRectifiable R := by
    have : Countable T := hTc.to_subtype
    have : Nonempty T := hTne.to_subtype
    have : R = ⋃ t : T, reducedBoundary Ω (ind t) := by
      ext y; simp [hR]
    rw [this]
    exact isCountablyRectifiable_iUnion _ fun t ↦
      reducedBoundary_isCountablyRectifiable (hmeas t) (hTBV t t.2) hp
  have key : ∀ x ∈ (Ω : Set E), x ∉ N → x ∈ approxDiscSet f → x ∈ R ∧ x ∈ jumpSet f := by
    intro x hxΩ hxN hxS
    have := pointwise_dichotomy (x := x) hf hM hTd (fun t ↦ reducedBoundary Ω (ind t))
      (fun t ↦ reducedNormal Ω (ind t) x) ?_ ?_ ?_ ?_ ?_ ?_ hxS
    · obtain ⟨⟨t, ht, hxt⟩, hj⟩ := this
      exact ⟨mem_biUnion ht hxt, hj⟩
    · intro t ht
      by_cases hxt : x ∈ reducedBoundary Ω (ind t)
      · exact Or.inl hxt
      · right
        by_contra hcon
        push Not at hcon
        exact hxN (mem_biUnion ht ⟨⟨hxΩ, fun h0 ↦ hcon.2 (hasDensity_iff_ratioD.1 h0),
          fun h1 ↦ hcon.1 (hasDensity_iff_ratioD.1 h1)⟩, hxt⟩)
    · intro t ht hxt
      exact hasDensity_iff_ratioD.1 (hasDensity_half_of_mem_reducedBoundary (hmeas t)
        (hTBV t ht) hxt hp)
    · intro s hs t ht hst hxs hxt
      exact reducedNormal_eq_of_subset (hmeas t) (hmeas s) (hTBV t ht) (hTBV s hs)
        (fun y hy ↦ lt_trans hst hy) hxt hxs hp |>.symm
    · intro t ht hxt h0
      have := norm_reducedNormal hxt
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    · intro t ht hxt
      exact tendsto_halfBall_density_one (hmeas t) (hTBV t ht) hxt hp
    · intro t ht hxt
      exact tendsto_halfBall_density_zero (hmeas t) (hTBV t ht) hxt hp
  refine ⟨R, hRrect, measure_mono_null (fun x hx ↦ ?_) hNnull,
    measure_mono_null (fun x hx ↦ ?_) hNnull⟩
  · by_contra hxN
    exact hx.2 (key x hx.1.1 hxN hx.1.2).1
  · by_contra hxN
    exact hx.2 (key x hx.1.1 hxN hx.1.2).2

/-- **Federer–Vol'pert** for bounded scalar `BV` functions on arbitrary open sets (exhaustion by the
bounded open sets `Ω ∩ B_k`). -/
theorem federerVolpert_bounded' {f : E → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfi : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ R : Set E, IsCountablyRectifiable R ∧
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] ({x | x ∈ (Ω : Set E) ∧ x ∈ approxDiscSet f} \ R) = 0 ∧
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
        ({x | x ∈ (Ω : Set E) ∧ x ∈ approxDiscSet f} \ jumpSet f) = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set Ωk : ℕ → Opens E := fun k ↦ Ω ⊓ ⟨ball (0 : E) k, isOpen_ball⟩ with hΩk
  have hle : ∀ k, Ωk k ≤ Ω := fun k ↦ inf_le_left
  have hbdd : ∀ k, Bornology.IsBounded ((Ωk k : Opens E) : Set E) := fun k ↦
    (Metric.isBounded_ball (x := (0 : E)) (r := k)).subset (fun y hy ↦ hy.2)
  have hk := fun k ↦ federerVolpert_bounded (Ω := Ωk k) (hbdd k) hf hM
    (hfi.mono_set (fun y hy ↦ (hle k) hy)) (ne_top_of_le_ne_top hV (variation_mono (hle k) f)) hp
  choose R hR hR1 hR2 using hk
  have : Nonempty ℕ := ⟨0⟩
  refine ⟨⋃ k, R k, isCountablyRectifiable_iUnion R hR, ?_, ?_⟩
  · have hcov : {x | x ∈ (Ω : Set E) ∧ x ∈ approxDiscSet f} \ ⋃ k, R k ⊆
        ⋃ k, ({x | x ∈ ((Ωk k : Opens E) : Set E) ∧ x ∈ approxDiscSet f} \ R k) := by
      intro x ⟨⟨hxΩ, hxS⟩, hxR⟩
      obtain ⟨k, hk'⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨k, ⟨⟨hxΩ, by simpa using hk'⟩, hxS⟩, fun h ↦ hxR (mem_iUnion.2 ⟨k, h⟩)⟩
    exact measure_mono_null hcov (measure_iUnion_null hR1)
  · have hcov : {x | x ∈ (Ω : Set E) ∧ x ∈ approxDiscSet f} \ jumpSet f ⊆
        ⋃ k, ({x | x ∈ ((Ωk k : Opens E) : Set E) ∧ x ∈ approxDiscSet f} \ jumpSet f) := by
      intro x ⟨⟨hxΩ, hxS⟩, hxJ⟩
      obtain ⟨k, hk'⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨k, ⟨⟨hxΩ, by simpa using hk'⟩, hxS⟩, hxJ⟩
    exact measure_mono_null hcov (measure_iUnion_null hR2)

end BV
