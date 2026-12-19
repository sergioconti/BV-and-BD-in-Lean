/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.BesicovitchFederer.Hyperplane
import BV.GMT.GraphRectifiable

/-!
# Purely unrectifiable sets are scattered

Let `m + 1 = finrank ℝ E` and `v ≠ 0`. A purely `m`-unrectifiable set `A` (it suffices: with
respect to Lipschitz graphs, `IsPurelyGraphUnrectifiable`) whose intersections with the cones
`cone x r v s`, `x ∈ A`, have small `ℋ^m` measure has small `ℋ^m` measure in every ball
(Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, 15.14). As a consequence, at
`ℋ^m`-almost every point of `A` the upper cone density of `A` in the direction `v` is positive
(Mattila 15.15 and 18.2).

## Main declarations

* `subset_cone_union_cone`: the geometric covering of Mattila 15.14 (1).
* `hausdorffMeasure_inter_ball_le_of_cone`: Mattila 15.14.
* `hausdorffMeasure_upperConeDensity_eq_zero`: Mattila 15.15, 18.2.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BV

variable {m : ℕ} {v : E}

omit [FiniteDimensional ℝ E] in
/-- **Mattila 15.14 (1).** Let `h > 0` bound `‖y - x‖` for the points `y ∈ A` in the cone of
aperture `s/4` around `x`, and let `x'` be such a point with `‖x' - x‖ > 3h/4`. Then the points of
`A` whose projection onto `v^⊥` is `s h/4`-close to that of `x` lie in two cones of aperture `s`. -/
theorem subset_cone_union_cone {A : Set E} {x x' : E} {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (hmax : ∀ y ∈ A, ‖projOrth v (y - x)‖ < s / 4 * ‖y - x‖ → ‖y - x‖ ≤ h)
    (hx' : ‖projOrth v (x' - x)‖ < s / 4 * ‖x' - x‖) (hx'h : 3 * h / 4 < ‖x' - x‖)
    (hx'le : ‖x' - x‖ ≤ h) :
    A ∩ {z | ‖projOrth v (z - x)‖ < s * h / 4} ⊆
      cone x (5 * h / 2) v s ∪ cone x' (5 * h / 2) v s := by
  rintro z ⟨hzA, hz⟩
  rw [mem_ofPred_eq] at hz
  have hQ0 := norm_nonneg (projOrth v (z - x))
  have hzx : ‖z - x‖ ≤ h := by
    by_contra hlt
    push Not at hlt
    have : s / 4 * h < s / 4 * ‖z - x‖ := mul_lt_mul_of_pos_left hlt (by positivity)
    have := hmax z hzA (by linarith)
    linarith
  have hzx' : ‖z - x'‖ ≤ 2 * h := by
    have : z - x' = (z - x) - (x' - x) := by abel
    rw [this]
    linarith [norm_sub_le (z - x) (x' - x)]
  by_cases hc : z ∈ cone x' (5 * h / 2) v s
  · exact Or.inr hc
  left
  have hc' : s * ‖z - x'‖ ≤ ‖projOrth v (z - x')‖ := by
    by_contra hlt
    exact hc ⟨by linarith, not_le.1 hlt⟩
  have hQ : ‖projOrth v (z - x')‖ ≤ ‖projOrth v (z - x)‖ + ‖projOrth v (x' - x)‖ := by
    have : z - x' = (z - x) - (x' - x) := by abel
    rw [this, map_sub]
    exact norm_sub_le _ _
  have h1 : s / 4 * ‖x' - x‖ ≤ s / 4 * h := mul_le_mul_of_nonneg_left hx'le (by positivity)
  have h2 : ‖z - x'‖ < h / 2 := by
    by_contra hlt
    push Not at hlt
    have : s * (h / 2) ≤ s * ‖z - x'‖ := mul_le_mul_of_nonneg_left hlt hs.le
    linarith
  have h3 : h / 4 < ‖z - x‖ := by
    have : x' - x = (z - x) - (z - x') := by abel
    have h4 := norm_sub_le (z - x) (z - x')
    rw [← this] at h4
    linarith
  have h5 : s * (h / 4) < s * ‖z - x‖ := mul_lt_mul_of_pos_left h3 hs
  exact ⟨by linarith, by linarith⟩

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- The pointwise estimate in the proof of Mattila 15.14: around every point `x` of
`A' ⊆ A ∩ ball a (δ/6)` whose cone of aperture `s/4` meets `A'`, there is a cylinder
`{z | ‖projOrth v (z - x)‖ < 5 ρ}` with `0 < ρ ≤ δ/60` in which `A'` has measure `≲ λ ρ^m`. -/
theorem exists_cylinder_hausdorffMeasure_le {A A' : Set E} {a x : E} {s δ l : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1)
    (h : ∀ x ∈ A, ∀ r ∈ Ioo 0 δ,
      μH[(m : ℝ)] (A ∩ cone x r v s) ≤ ENNReal.ofReal l * ENNReal.ofReal (r * s) ^ m)
    (hA' : A' ⊆ A ∩ ball a (δ / 6)) (hx : x ∈ A') (hy : ∃ y ∈ A', y ∈ cone x δ v (s / 4)) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ δ / 60 ∧ μH[(m : ℝ)] (A' ∩ {z | ‖projOrth v (z - x)‖ < 5 * ρ}) ≤
      2 * 50 ^ m * ENNReal.ofReal l * ENNReal.ofReal ρ ^ m := by
  set T : Set ℝ := {t | ∃ y ∈ A', ‖projOrth v (y - x)‖ < s / 4 * ‖y - x‖ ∧ ‖y - x‖ = t} with hT
  have hdist : ∀ y ∈ A', ‖y - x‖ < δ / 3 := fun y hy ↦ by
    have h1 := mem_ball.1 (hA' hy).2
    have h2 := mem_ball.1 (hA' hx).2
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y x a]
  have hbdd : BddAbove T := ⟨δ / 3, by rintro t ⟨y, hy, -, rfl⟩; exact (hdist y hy).le⟩
  obtain ⟨y, hyA, hyc⟩ := hy
  have hyT : ‖y - x‖ ∈ T := ⟨y, hyA, hyc.2, rfl⟩
  have hypos : 0 < ‖y - x‖ := by
    have := hyc.2
    by_contra h0
    have h00 : ‖y - x‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [h00, mul_zero] at this
    exact (norm_nonneg _).not_gt this
  set H := sSup T with hH
  have hpos : 0 < H := hypos.trans_le (le_csSup hbdd hyT)
  have hle : H ≤ δ / 3 := csSup_le ⟨_, hyT⟩ (by rintro t ⟨y, hy, -, rfl⟩; exact (hdist y hy).le)
  obtain ⟨t, ⟨x', hx'A, hx'c, rfl⟩, hx't⟩ :=
    exists_lt_of_lt_csSup ⟨_, hyT⟩ (show 3 * H / 4 < H by linarith)
  have hmax : ∀ y ∈ A', ‖projOrth v (y - x)‖ < s / 4 * ‖y - x‖ → ‖y - x‖ ≤ H :=
    fun y hy hyc ↦ le_csSup hbdd ⟨y, hy, hyc, rfl⟩
  have hsub := subset_cone_union_cone hs hpos hmax hx'c hx't (hmax x' hx'A hx'c)
  refine ⟨s * H / 20, by positivity, ?_, ?_⟩
  · have : s * H ≤ 1 * (δ / 3) := mul_le_mul hs1 hle hpos.le zero_le_one
    linarith
  have hr : 5 * H / 2 ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
  have hxA : x ∈ A := (hA' hx).1
  have hx'A' : x' ∈ A := (hA' hx'A).1
  have heq : 5 * (s * H / 20) = s * H / 4 := by ring
  rw [heq]
  calc μH[(m : ℝ)] (A' ∩ {z | ‖projOrth v (z - x)‖ < s * H / 4})
      ≤ μH[(m : ℝ)] (A ∩ cone x (5 * H / 2) v s ∪ A ∩ cone x' (5 * H / 2) v s) := by
        refine measure_mono fun z hz ↦ ?_
        rcases hsub hz with h1 | h1
        · exact Or.inl ⟨(hA' hz.1).1, h1⟩
        · exact Or.inr ⟨(hA' hz.1).1, h1⟩
    _ ≤ μH[(m : ℝ)] (A ∩ cone x (5 * H / 2) v s) + μH[(m : ℝ)] (A ∩ cone x' (5 * H / 2) v s) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal l * ENNReal.ofReal (5 * H / 2 * s) ^ m +
          ENNReal.ofReal l * ENNReal.ofReal (5 * H / 2 * s) ^ m :=
        add_le_add (h x hxA _ hr) (h x' hx'A' _ hr)
    _ = 2 * 50 ^ m * ENNReal.ofReal l * ENNReal.ofReal (s * H / 20) ^ m := by
        have : 5 * H / 2 * s = 50 * (s * H / 20) := by ring
        rw [this, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_pow, ← two_mul]
        ring

/-- **Mattila 15.14.** Let `A` be purely `m`-unrectifiable (with respect to Lipschitz graphs),
`0 < s ≤ 1` and `0 < δ`. If `ℋ^m(A ∩ cone x r v s) ≤ λ (r s)^m` for all `x ∈ A` and `0 < r < δ`,
then `ℋ^m(A ∩ ball a (δ/6)) ≤ 2 · 50^m λ δ^m` for every `a`. -/
theorem hausdorffMeasure_inter_ball_le_of_cone (hm : m + 1 = finrank ℝ E) (hv : v ≠ 0)
    {A : Set E} (hA : IsPurelyGraphUnrectifiable m A) {s δ l : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hδ : 0 < δ)
    (h : ∀ x ∈ A, ∀ r ∈ Ioo 0 δ,
      μH[(m : ℝ)] (A ∩ cone x r v s) ≤ ENNReal.ofReal l * ENNReal.ofReal (r * s) ^ m)
    (a : E) :
    μH[(m : ℝ)] (A ∩ ball a (δ / 6)) ≤ 2 * 50 ^ m * ENNReal.ofReal l * ENNReal.ofReal δ ^ m := by
  set A' := A ∩ ball a (δ / 6) with hA'
  set A₀ := {x ∈ A' | ∀ y ∈ A', y ∉ cone x δ v (s / 4)} with hA₀
  have h0 : μH[(m : ℝ)] A₀ = 0 := by
    have hrect : IsGraphRectifiable A₀ :=
      isGraphRectifiable_of_forall_notMem_cone hv hδ (by positivity) fun x hx y hy ↦ hx.2 y hy.1
    have := hA A₀ hrect
    rwa [inter_eq_right.2 (show A₀ ⊆ A from fun x hx ↦ hx.1.1)] at this
  set A₁ := A' \ A₀ with hA₁
  have key : ∀ x ∈ A₁, ∃ ρ, 0 < ρ ∧ ρ ≤ δ / 60 ∧
      μH[(m : ℝ)] (A' ∩ {z | ‖projOrth v (z - x)‖ < 5 * ρ}) ≤
        2 * 50 ^ m * ENNReal.ofReal l * ENNReal.ofReal ρ ^ m := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := (Set.mem_sdiff x).1 hx
    refine exists_cylinder_hausdorffMeasure_le hs hs1 h subset_rfl hx1 ?_
    by_contra hne
    push Not at hne
    exact hx2 ⟨hx1, hne⟩
  choose! ρ hρpos hρle hρμ using key
  obtain ⟨u, hut, hud, hu⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball A₁
    (projOrth v) ρ (δ / 60) hρle 5 (by norm_num)
  have hc : u.Countable := hud.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    fun i hi ↦ nonempty_ball.2 (hρpos i (hut hi))
  have hcov : A₁ ⊆ ⋃ y ∈ u, A' ∩ {z | ‖projOrth v (z - y)‖ < 5 * ρ y} := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := hu x hx
    have hmem := hxy (mem_ball_self (hρpos x hx))
    rw [mem_ball, dist_eq_norm, ← map_sub] at hmem
    exact mem_iUnion₂.2 ⟨y, hy, hx.1, hmem⟩
  have hpack : ∑' y : u, ENNReal.ofReal (ρ y) ^ m ≤ ENNReal.ofReal δ ^ m := by
    refine tsum_ofReal_pow_le_of_pairwiseDisjoint hm hv hc (projOrth v) ρ
      (fun i hi ↦ hρpos i (hut hi)) (fun i _ ↦ projOrth_mem v i) hud (projOrth v a) hδ
      fun i hi ↦ ball_subset_ball' ?_
    have h1 : dist (projOrth v i) (projOrth v a) ≤ dist i a := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact norm_projOrth_le v _
    have h2 := mem_ball.1 (hut hi).1.2
    linarith [hρle i (hut hi)]
  calc μH[(m : ℝ)] A' = μH[(m : ℝ)] A₁ := (measure_sdiff_null h0).symm
    _ ≤ μH[(m : ℝ)] (⋃ y ∈ u, A' ∩ {z | ‖projOrth v (z - y)‖ < 5 * ρ y}) := measure_mono hcov
    _ ≤ ∑' y : u, μH[(m : ℝ)] (A' ∩ {z | ‖projOrth v (z - y)‖ < 5 * ρ y}) :=
        measure_biUnion_le _ hc _
    _ ≤ ∑' y : u, 2 * 50 ^ m * ENNReal.ofReal l * ENNReal.ofReal (ρ y) ^ m :=
        tsum_le_tsum fun y ↦ hρμ y (hut y.2)
    _ = 2 * 50 ^ m * ENNReal.ofReal l * ∑' y : u, ENNReal.ofReal (ρ y) ^ m :=
        ENNReal.tsum_mul_left
    _ ≤ 2 * 50 ^ m * ENNReal.ofReal l * ENNReal.ofReal δ ^ m := by gcongr

omit [FiniteDimensional ℝ E] in
/-- `ℋ^m(A ∩ cone x r v s) ≤ coneDensity m A x v δ s · (r s)^m` for `0 < r < δ`, `0 < s`. -/
theorem hausdorffMeasure_inter_cone_le_coneDensity {A : Set E} {x : E} {δ r s : ℝ}
    (hr : r ∈ Ioo 0 δ) (hs : 0 < s) :
    μH[(m : ℝ)] (A ∩ cone x r v s) ≤ coneDensity m A x v δ s * ENNReal.ofReal (r * s) ^ m := by
  have hrs : 0 < r * s := mul_pos hr.1 hs
  have h0 : ENNReal.ofReal (r * s) ^ m ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hrs).ne'
  have ht : ENNReal.ofReal (r * s) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [← ENNReal.div_le_iff h0 ht]
  exact le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 δ) ↦
    μH[(m : ℝ)] (A ∩ cone x r v s) / ENNReal.ofReal (r * s) ^ m) r hr

/-- Step of Mattila 15.15: the points of a purely (graph) unrectifiable `A` at which the upper cone
density vanishes meet every ball of radius `δ/6` in a set of measure at most `2 · 50^m λ δ^m`,
`λ > 0`. -/
theorem hausdorffMeasure_upperConeDensity_inter_ball_le (hm : m + 1 = finrank ℝ E) (hv : v ≠ 0)
    {A : Set E} (hA : IsPurelyGraphUnrectifiable m A) {δ l : ℝ} (hδ : 0 < δ) (hl : 0 < l) (c : E) :
    μH[(m : ℝ)] ({a ∈ A | upperConeDensity m A a v δ = 0} ∩ ball c (δ / 6)) ≤
      2 * 50 ^ m * ENNReal.ofReal l * ENNReal.ofReal δ ^ m := by
  set Ai : ℕ → Set E := fun i ↦
    {a ∈ A | ∀ s ∈ Ioo 0 (1 / ((i : ℝ) + 1)), coneDensity m A a v δ s ≤ ENNReal.ofReal l}
    with hAi
  have hmem : ∀ i a, a ∈ Ai i ↔ a ∈ A ∧
      ∀ s ∈ Ioo 0 (1 / ((i : ℝ) + 1)), coneDensity m A a v δ s ≤ ENNReal.ofReal l :=
    fun _ _ ↦ Iff.rfl
  have hmono : Monotone Ai := by
    intro i j hij a ha
    rw [hmem] at ha ⊢
    refine ⟨ha.1, fun s hs ↦ ha.2 s ⟨hs.1, hs.2.trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))⟩⟩
  have hcov : {a ∈ A | upperConeDensity m A a v δ = 0} ⊆ ⋃ i, Ai i := by
    rintro a ⟨ha, h0⟩
    have hlt : upperConeDensity m A a v δ < ENNReal.ofReal l := by
      rw [h0]; exact ENNReal.ofReal_pos.2 hl
    have hev := eventually_lt_of_limsup_lt hlt
    obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (mem_Ioi.1 hε)
    exact mem_iUnion.2 ⟨i, (hmem i a).2 ⟨ha, fun s hs ↦ (hεs ⟨hs.1, hs.2.trans hi⟩).le⟩⟩
  have hbound : ∀ i, μH[(m : ℝ)] (Ai i ∩ ball c (δ / 6)) ≤
      2 * 50 ^ m * ENNReal.ofReal l * ENNReal.ofReal δ ^ m := fun i ↦ by
    have hs : (0 : ℝ) < 1 / ((i : ℝ) + 2) := by positivity
    have hs1 : 1 / ((i : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hsi : 1 / ((i : ℝ) + 2) < 1 / ((i : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    refine hausdorffMeasure_inter_ball_le_of_cone hm hv (hA.mono fun a ha ↦ ((hmem i a).1 ha).1)
      hs hs1 hδ (fun x hx r hr ↦ ?_) c
    calc μH[(m : ℝ)] (Ai i ∩ cone x r v (1 / ((i : ℝ) + 2)))
        ≤ μH[(m : ℝ)] (A ∩ cone x r v (1 / ((i : ℝ) + 2))) :=
          measure_mono (inter_subset_inter_left _ fun a ha ↦ ((hmem i a).1 ha).1)
      _ ≤ coneDensity m A x v δ (1 / ((i : ℝ) + 2)) *
            ENNReal.ofReal (r * (1 / ((i : ℝ) + 2))) ^ m :=
          hausdorffMeasure_inter_cone_le_coneDensity hr hs
      _ ≤ _ := by gcongr; exact ((hmem i x).1 hx).2 _ ⟨hs, hsi⟩
  calc μH[(m : ℝ)] ({a ∈ A | upperConeDensity m A a v δ = 0} ∩ ball c (δ / 6))
      ≤ μH[(m : ℝ)] (⋃ i, Ai i ∩ ball c (δ / 6)) := by
        rw [← iUnion_inter]; exact measure_mono (inter_subset_inter_left _ hcov)
    _ = ⨆ i, μH[(m : ℝ)] (Ai i ∩ ball c (δ / 6)) :=
        Monotone.measure_iUnion fun i j hij ↦ inter_subset_inter_left _ (hmono hij)
    _ ≤ _ := iSup_le hbound

/-- **Mattila 15.15, 18.2.** If `A` is purely `m`-unrectifiable (with respect to Lipschitz graphs)
and `δ > 0`, then at `ℋ^m`-almost every point of `A` the upper cone density
`limsup_{s → 0+} sup_{0<r<δ} (r s)^{-m} ℋ^m(A ∩ cone a r v s)` is positive. (Mattila assumes
`ℋ^m(A) < ∞`; this is not needed.) -/
theorem hausdorffMeasure_upperConeDensity_eq_zero (hm : m + 1 = finrank ℝ E) (hv : v ≠ 0)
    {A : Set E} (hA : IsPurelyGraphUnrectifiable m A) {δ : ℝ} (hδ : 0 < δ) :
    μH[(m : ℝ)] {a ∈ A | upperConeDensity m A a v δ = 0} = 0 := by
  set B := {a ∈ A | upperConeDensity m A a v δ = 0} with hB
  have hball : ∀ c, μH[(m : ℝ)] (B ∩ ball c (δ / 6)) = 0 := fun c ↦ by
    set K : ℝ≥0∞ := 2 * 50 ^ m * ENNReal.ofReal δ ^ m with hK
    have hKt : K ≠ ⊤ := by
      rw [hK]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    have hlim : Tendsto (fun n : ℕ ↦ K * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hKt)
    refine le_antisymm (ge_of_tendsto' hlim fun n ↦ ?_) bot_le
    calc μH[(m : ℝ)] (B ∩ ball c (δ / 6))
        ≤ 2 * 50 ^ m * ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ENNReal.ofReal δ ^ m :=
          hausdorffMeasure_upperConeDensity_inter_ball_le hm hv hA hδ (by positivity) c
      _ = K * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by rw [hK]; ring
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq E
  have hsub : B ⊆ ⋃ k, B ∩ ball (c k) (δ / 6) := fun x hx ↦ by
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hc x (δ / 6) (by positivity)
    exact mem_iUnion.2 ⟨k, hx, mem_ball.2 hk⟩
  exact measure_mono_null hsub (measure_iUnion_null fun k ↦ hball (c k))

end BV
