/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.BesicovitchFederer.Hyperplane

/-!
# Points of infinite upper cone density project to a null set

Let `m + 1 = finrank ℝ E`, `v ≠ 0` and `ℋ^m(A) < ∞`. The set of points `a ∈ A` at which
`limsup_{s → 0+} sup_{0<r<δ} (r s)^{-m} ℋ^m(A ∩ cone a r v s) = ∞` has a projection onto `v^⊥` of
`ℋ^m`-measure zero (Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Lemma 18.3, with
`V = ℝ v`).

The proof covers the projection by the balls `ball (projOrth v a) (r s)`, which contain the
projections of heavy cones `cone a r v s`, and uses the 5r-covering estimate in `v^⊥`: the cones of
a disjoint subfamily are disjoint, so their `ℋ^m(A ∩ ·)` add up to at most `ℋ^m(A)`.

## Main declarations

* `exists_cone_of_upperConeDensity_eq_top`: at a point of infinite upper cone density there are
  arbitrarily heavy cones.
* `hausdorffMeasure_projOrth_le_of_upperConeDensity_eq_top`: the estimate
  `ℋ^m(Q_v A_{2,δ}) ≤ 2^m 5^m ℋ^m(A) / M`.
* `hausdorffMeasure_projOrth_upperConeDensity_eq_top`: Mattila 18.3.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace BV

variable {m : ℕ} {v : E} {A : Set E} {δ : ℝ}

omit [FiniteDimensional ℝ E] in
/-- At a point of infinite upper cone density there are cones `cone a r v s`, `0 < r < δ`,
`0 < s < 1`, with `ℋ^m(A ∩ cone a r v s) > M (r s)^m`. -/
theorem exists_cone_of_upperConeDensity_eq_top {a : E} (ha : upperConeDensity m A a v δ = ⊤)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    ∃ r s : ℝ, 0 < r ∧ r < δ ∧ 0 < s ∧ s < 1 ∧
      ENNReal.ofReal (r * s) ^ m * M < μH[(m : ℝ)] (A ∩ cone a r v s) := by
  have h1 : M < upperConeDensity m A a v δ := ha ▸ hM.lt_top
  have h2 := frequently_lt_of_lt_limsup (by isBoundedDefault) h1
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨s, hMs, hs⟩ := (h2.and_eventually h3).exists
  obtain ⟨r, hMr⟩ := lt_iSup_iff.1 hMs
  obtain ⟨hr, hMr⟩ := lt_iSup_iff.1 hMr
  refine ⟨r, s, hr.1, hr.2, hs.1, hs.2, ?_⟩
  have hY0 : ENNReal.ofReal (r * s) ^ m ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.2 (mul_pos hr.1 hs.1)).ne'
  have hYt : ENNReal.ofReal (r * s) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl hY0) (Or.inl hYt)).1 hMr

/-- The quantitative estimate behind Mattila 18.3: for every `0 < M < ∞`, the projection onto
`v^⊥` of the points of infinite upper cone density has `ℋ^m`-measure at most
`2^m 5^m ℋ^m(A) / M`. -/
theorem hausdorffMeasure_projOrth_le_of_upperConeDensity_eq_top (hm : m + 1 = finrank ℝ E)
    (hv : v ≠ 0) {M : ℝ≥0∞} (hM0 : M ≠ 0) (hM : M ≠ ⊤) :
    μH[(m : ℝ)] (projOrth v '' {a ∈ A | upperConeDensity m A a v δ = ⊤}) ≤
      2 ^ m * 5 ^ m * (μH[(m : ℝ)] A / M) := by
  set S₀ := {a ∈ A | upperConeDensity m A a v δ = ⊤}
  have key : ∀ a ∈ S₀, ∃ r s : ℝ, 0 < r ∧ r < δ ∧ 0 < s ∧ s < 1 ∧
      ENNReal.ofReal (r * s) ^ m * M < μH[(m : ℝ)] (A ∩ cone a r v s) := fun a ha ↦
    exists_cone_of_upperConeDensity_eq_top ha.2 hM
  choose! r s hr0 hrδ hs0 hs1 hrs using key
  obtain ⟨u, hu, huc, hud, hle⟩ := exists_countable_disjoint_hausdorffMeasure_le hm hv
    (S := projOrth v '' S₀) (image_subset_iff.2 fun a _ ↦ projOrth_mem v a) S₀ (projOrth v)
    (fun a ↦ r a * s a) (fun a ha ↦ mul_pos (hr0 a ha) (hs0 a ha)) (R := δ)
    (fun a ha ↦ by nlinarith [hr0 a ha, hrδ a ha, hs0 a ha, hs1 a ha])
    (by
      rintro _ ⟨a, ha, rfl⟩
      exact mem_iUnion₂.2 ⟨a, ha, mem_ball_self (mul_pos (hr0 a ha) (hs0 a ha))⟩)
  have hdisj : u.PairwiseDisjoint fun a ↦ cone a (r a) v (s a) := fun i hi j hj hij ↦ by
    have h : Disjoint (ball (projOrth v i) (r i * s i)) (ball (projOrth v j) (r j * s j)) :=
      hud hi hj hij
    exact (h.preimage (projOrth v)).mono
      (fun x hx ↦ projOrth_mem_ball_of_mem_cone (hs0 i (hu hi)).le hx)
      (fun x hx ↦ projOrth_mem_ball_of_mem_cone (hs0 j (hu hj)).le hx)
  have hsum : ∑' i : u, μH[(m : ℝ)] (A ∩ cone i (r i) v (s i)) ≤ μH[(m : ℝ)] A := by
    calc ∑' i : u, μH[(m : ℝ)] (A ∩ cone i (r i) v (s i))
        = ∑' i : u, (μH[(m : ℝ)].restrict A) (cone i (r i) v (s i)) := by
          refine tsum_congr fun i ↦ ?_
          rw [Measure.restrict_apply (isOpen_cone _ _ _ _).measurableSet, inter_comm]
      _ = (μH[(m : ℝ)].restrict A) (⋃ i ∈ u, cone i (r i) v (s i)) :=
          (measure_biUnion huc hdisj fun i _ ↦ (isOpen_cone _ _ _ _).measurableSet).symm
      _ ≤ (μH[(m : ℝ)].restrict A) univ := measure_mono (subset_univ _)
      _ = μH[(m : ℝ)] A := by rw [Measure.restrict_apply_univ]
  calc _ ≤ 2 ^ m * 5 ^ m * ∑' i : u, ENNReal.ofReal (r i * s i) ^ m := hle
    _ ≤ 2 ^ m * 5 ^ m * ∑' i : u, μH[(m : ℝ)] (A ∩ cone i (r i) v (s i)) / M := by
        gcongr with i
        rw [ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hM)]
        exact (hrs i (hu i.2)).le
    _ = 2 ^ m * 5 ^ m * ((∑' i : u, μH[(m : ℝ)] (A ∩ cone i (r i) v (s i))) / M) := by
        simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ _ := by gcongr

/-- **Mattila 18.3** (codimension one). If `ℋ^m(A) < ∞`, the set `A_{2,δ}` of points `a ∈ A` with
`limsup_{s → 0+} sup_{0<r<δ} (r s)^{-m} ℋ^m(A ∩ cone a r v s) = ∞` projects onto `v^⊥` to a set of
`ℋ^m`-measure zero. Neither measurability of `A` nor `δ > 0` is needed. -/
theorem hausdorffMeasure_projOrth_upperConeDensity_eq_top {m : ℕ} (hm : m + 1 = finrank ℝ E)
    {v : E} (hv : v ≠ 0) {A : Set E} (hfin : μH[(m : ℝ)] A ≠ ⊤) {δ : ℝ} :
    μH[(m : ℝ)] (projOrth v '' {a ∈ A | upperConeDensity m A a v δ = ⊤}) = 0 := by
  set K : ℝ≥0∞ := 2 ^ m * 5 ^ m * μH[(m : ℝ)] A
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top
    ENNReal.ofNat_ne_top) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) hfin
  have ht : Tendsto (fun n : ℕ ↦ K * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hK)
  refine le_bot_iff.1 (ge_of_tendsto ht ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc _ ≤ 2 ^ m * 5 ^ m * (μH[(m : ℝ)] A / n) :=
        hausdorffMeasure_projOrth_le_of_upperConeDensity_eq_top hm hv
          (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n)
    _ = K * (n : ℝ≥0∞)⁻¹ := by simp only [K, div_eq_mul_inv, mul_assoc]

end BV
