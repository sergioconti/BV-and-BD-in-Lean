/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The density theorem of Mickle and Radó

Let `ψ` be a monotone, countably subadditive set function on a finite-dimensional real normed
space `F` of dimension `d` (an outer measure in Mattila's terminology; it need not be additive on
any reasonable class of sets), and let `S` be a Lebesgue measurable set with `ψ(S) = 0`. Then for
Lebesgue almost every `x ∈ S` the upper density `limsup_{r ↓ 0} r⁻ᵈ ψ(B(x, r))` is either `0` or
`∞` (Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Theorem 18.5).

The proof follows Mattila. Lemma 18.6: if `F` is closed and `ψ(B(x, r)) ≤ M rᵈ` for all small balls
meeting `F`, then `r⁻ᵈ ψ(B(x, r) \ F) → 0` at Lebesgue almost every point of `F`; this follows from
the `5r`-covering lemma and the Lebesgue density theorem. Theorem 18.5 is then reduced to closed
sets `S` by inner regularity, and Lemma 18.6 is applied to the closures of the sets
`F_j = {x ∈ S : ψ(B(x, r)) ≤ j rᵈ for 0 < r < 1/j}`.

Inside the proofs, `ψ` is packaged as a `MeasureTheory.OuterMeasure`.

## Main declarations

* `BV.MickleRado.ae_tendsto_measure_closedBall_sdiff_div`: Lebesgue density of the complement
  tends to zero at almost every point of a measurable set.
* `BV.MickleRado.measure_ball_one_mul_le`: the `5r`-covering estimate in the proof of Lemma 18.6.
* `BV.MickleRado.ae_tendsto_ball_sdiff_div_pow`: Mattila, Lemma 18.6.
* `BV.MickleRado.exists_isClosed_subset_measure_sdiff_eq_zero`: a measurable set is, up to a null
  set, a countable union of closed subsets.
* `BV.MickleRado.ae_limsup_eq_zero_or_top_of_isClosed`: Theorem 18.5 for closed sets and an outer
  measure.
* `BV.ae_limsup_eq_zero_or_top`: Mattila, Theorem 18.5 (density theorem of Mickle and Radó).
-/

open MeasureTheory Measure Metric Set Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace BV

namespace MickleRado

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Lebesgue density theorem**, complement form: at almost every point `x` of a measurable set
`G`, the relative measure of `B̄(x, r) \ G` tends to `0` as `r ↓ 0`. -/
theorem ae_tendsto_measure_closedBall_sdiff_div (μ : Measure F) [μ.IsAddHaarMeasure] {G : Set F}
    (hG : MeasurableSet G) :
    ∀ᵐ x ∂μ, x ∈ G → Tendsto (fun r ↦ μ (closedBall x r \ G) / μ (closedBall x r))
      (𝓝[>] 0) (𝓝 0) := by
  have h := Besicovitch.ae_tendsto_measure_inter_div μ G
  rw [ae_restrict_iff' hG] at h
  filter_upwards [h] with x hx hxG
  have h2 : Tendsto (fun r ↦ 1 - μ (G ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds (hx hxG) (Or.inl ENNReal.one_ne_top)
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hpos : μ (closedBall x r) ≠ 0 := (measure_closedBall_pos μ x hr).ne'
  have hfin : μ (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hadd : μ (closedBall x r ∩ G) + μ (closedBall x r \ G) = μ (closedBall x r) :=
    measure_inter_add_sdiff _ hG
  rw [inter_comm G]
  symm
  refine ENNReal.eq_sub_of_add_eq (ENNReal.div_ne_top (measure_ne_top_of_subset
    inter_subset_left hfin) hpos) ?_
  rw [ENNReal.div_add_div_same, add_comm, hadd, ENNReal.div_self hpos hfin]

/-- The covering estimate in the proof of Mattila, Lemma 18.6: if `G` is closed, `x ∈ G`,
`3 r < δ` and `m(B(y, ρ)) ≤ M ρᵈ` for all balls of radius `ρ < δ` meeting `G`, then
`μ(B(0, 1)) m(B(x, r) \ G) ≤ 6ᵈ M μ(B̄(x, 2r) \ G)`. -/
theorem measure_ball_one_mul_le (μ : Measure F) [μ.IsAddHaarMeasure] (m : OuterMeasure F)
    {G : Set F} (hG : IsClosed G) {δ : ℝ} {M : ℝ≥0∞}
    (h : ∀ y ρ, 0 < ρ → ρ < δ → (ball y ρ ∩ G).Nonempty →
      m (ball y ρ) ≤ M * ENNReal.ofReal ρ ^ finrank ℝ F)
    {x : F} (hx : x ∈ G) {r : ℝ} (hrδ : 3 * r < δ) :
    μ (ball 0 1) * m (ball x r \ G) ≤ 6 ^ finrank ℝ F * M * μ (closedBall x (2 * r) \ G) := by
  set d := finrank ℝ F
  have hGne : G.Nonempty := ⟨x, hx⟩
  set s : F → ℝ := fun y ↦ infDist y G / 2 with hs
  have hs_lt : ∀ y ∈ ball x r \ G, s y < r / 2 := fun y hy ↦ by
    have := (infDist_le_dist_of_mem (x := y) hx).trans_lt (mem_ball.1 hy.1)
    simp only [hs]; linarith
  have hs_pos : ∀ y ∈ ball x r \ G, 0 < s y := fun y hy ↦ by
    have := (hG.notMem_iff_infDist_pos hGne).1 hy.2
    simp only [hs]; linarith
  obtain ⟨u, hut, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (ball x r \ G) id s r (fun y hy ↦ by linarith [hs_lt y hy, hs_pos y hy]) 5 (by norm_num)
  simp only [id] at hdisj hcov
  have hucount : u.Countable :=
    hdisj.countable_of_nonempty_interior fun a ha ↦ by
      rw [interior_closedBall _ (hs_pos a (hut ha)).ne']
      exact ⟨a, mem_ball_self (hs_pos a (hut ha))⟩
  -- the enlarged balls cover `B(x, r) \ G`
  have hcover : ball x r \ G ⊆ ⋃ b ∈ u, ball b (6 * s b) := by
    intro y hy
    obtain ⟨b, hb, hsub⟩ := hcov y hy
    refine mem_biUnion hb ?_
    have hy' : y ∈ closedBall b (5 * s b) := hsub (mem_closedBall_self (hs_pos y hy).le)
    exact closedBall_subset_ball (by linarith [hs_pos b (hut hb)]) hy'
  -- estimate on each enlarged ball
  have hball : ∀ b ∈ u, μ (ball 0 1) * m (ball b (6 * s b)) ≤
      6 ^ d * M * μ (closedBall b (s b)) := by
    intro b hb
    have hb0 := hs_pos b (hut hb)
    have hbr := hs_lt b (hut hb)
    have hne : (ball b (6 * s b) ∩ G).Nonempty := by
      have : infDist b G < 6 * s b := by simp only [hs] at hb0 ⊢; linarith
      obtain ⟨z, hzG, hz⟩ := (infDist_lt_iff hGne).1 this
      exact ⟨z, mem_ball'.2 hz, hzG⟩
    have h1 := h b (6 * s b) (by linarith) (by linarith) hne
    rw [addHaar_closedBall μ b hb0.le, ENNReal.ofReal_pow hb0.le]
    rw [ENNReal.ofReal_mul (by norm_num), mul_pow] at h1
    calc μ (ball 0 1) * m (ball b (6 * s b))
        ≤ μ (ball 0 1) * (M * (ENNReal.ofReal 6 ^ d * ENNReal.ofReal (s b) ^ d)) := by gcongr
      _ = 6 ^ d * M * (ENNReal.ofReal (s b) ^ d * μ (ball 0 1)) := by
        rw [show ENNReal.ofReal 6 = 6 by simp]; ring
  -- the small balls are disjoint and contained in `B̄(x, 2r) \ G`
  have hsmall : (⋃ b ∈ u, closedBall b (s b)) ⊆ closedBall x (2 * r) \ G := by
    refine iUnion₂_subset fun b hb z hz ↦ ⟨?_, fun hzG ↦ ?_⟩
    · have hbx := mem_ball.1 (hut hb).1
      have := hs_lt b (hut hb)
      rw [mem_closedBall] at hz ⊢
      linarith [dist_triangle z b x, dist_nonneg (x := b) (y := x)]
    · have h1 := infDist_le_dist_of_mem (x := b) hzG
      have h2 := hs_pos b (hut hb)
      rw [mem_closedBall, dist_comm] at hz
      simp only [hs] at h2 hz
      linarith
  calc μ (ball 0 1) * m (ball x r \ G)
      ≤ μ (ball 0 1) * m (⋃ b ∈ u, ball b (6 * s b)) := by gcongr
    _ ≤ μ (ball 0 1) * ∑' b : u, m (ball b (6 * s b)) := by
        gcongr; exact measure_biUnion_le _ hucount _
    _ = ∑' b : u, μ (ball 0 1) * m (ball b (6 * s b)) := by rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' b : u, 6 ^ d * M * μ (closedBall b (s b)) := tsum_le_tsum fun b ↦ hball b.1 b.2
    _ = 6 ^ d * M * μ (⋃ b ∈ u, closedBall b (s b)) := by
        rw [ENNReal.tsum_mul_left, measure_biUnion hucount hdisj fun _ _ ↦ measurableSet_closedBall]
    _ ≤ 6 ^ d * M * μ (closedBall x (2 * r) \ G) := by gcongr

/-- **Mattila, Lemma 18.6.** Let `m` be an outer measure, `G` a closed set, and suppose that
`m(B(y, ρ)) ≤ M ρᵈ` whenever `0 < ρ < δ` and `B(y, ρ)` meets `G`. Then
`ρ⁻ᵈ m(B(x, ρ) \ G) → 0` as `ρ ↓ 0` for Lebesgue almost every `x ∈ G`. -/
theorem ae_tendsto_ball_sdiff_div_pow (μ : Measure F) [μ.IsAddHaarMeasure] (m : OuterMeasure F)
    {G : Set F} (hG : IsClosed G) {δ : ℝ} (hδ : 0 < δ) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : ∀ y ρ, 0 < ρ → ρ < δ → (ball y ρ ∩ G).Nonempty →
      m (ball y ρ) ≤ M * ENNReal.ofReal ρ ^ finrank ℝ F) :
    ∀ᵐ x ∂μ, x ∈ G → Tendsto (fun r ↦ m (ball x r \ G) / ENNReal.ofReal r ^ finrank ℝ F)
      (𝓝[>] 0) (𝓝 0) := by
  set d := finrank ℝ F
  filter_upwards [ae_tendsto_measure_closedBall_sdiff_div μ hG.measurableSet] with x hx hxG
  have h2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact mul_pos two_pos hr
  set K : ℝ≥0∞ := 6 ^ d * M * 2 ^ d with hK
  have hKt : K ≠ ∞ := by
    simp only [hK]; finiteness
  have hlim : Tendsto (fun r ↦ K * (μ (closedBall x (2 * r) \ G) / μ (closedBall x (2 * r))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ((hx hxG).comp h2) (Or.inr hKt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 3 by positivity)] with r hr
  have hr0 : 0 < r := hr.1
  set c := μ (ball 0 1)
  set A := μ (closedBall x (2 * r) \ G)
  set B := μ (closedBall x (2 * r))
  set ρ := ENNReal.ofReal r ^ d
  have hc0 : c ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have hct : c ≠ ∞ := measure_ball_lt_top.ne
  have hB0 : B ≠ 0 := (measure_closedBall_pos μ x (by positivity)).ne'
  have hBt : B ≠ ∞ := measure_closedBall_lt_top.ne
  have hB : B = 2 ^ d * ρ * c := by
    simp only [B, ρ, c]
    rw [addHaar_closedBall μ x (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.ofReal_ofNat]
  have hest := measure_ball_one_mul_le μ m hG h hxG (r := r) (by linarith [hr.2])
  refine ENNReal.div_le_of_le_mul ((ENNReal.mul_le_mul_iff_right hc0 hct).1 ?_)
  calc c * m (ball x r \ G) ≤ 6 ^ d * M * A := hest
    _ = 6 ^ d * M * (A / B * B) := by rw [ENNReal.div_mul_cancel hB0 hBt]
    _ = c * (K * (A / B) * ρ) := by rw [hB, hK]; ring

/-- **Mattila, Theorem 18.5** for a closed set `S` and an outer measure `m` with `m(S) = 0`. -/
theorem ae_limsup_eq_zero_or_top_of_isClosed (μ : Measure F) [μ.IsAddHaarMeasure]
    (m : OuterMeasure F) {S : Set F} (hS : IsClosed S) (hmS : m S = 0) :
    ∀ᵐ x ∂μ, x ∈ S →
      limsup (fun r ↦ m (ball x r) / ENNReal.ofReal r ^ finrank ℝ F) (𝓝[>] 0) = 0 ∨
      limsup (fun r ↦ m (ball x r) / ENNReal.ofReal r ^ finrank ℝ F) (𝓝[>] 0) = ⊤ := by
  set d := finrank ℝ F
  set Fj : ℕ → Set F := fun j ↦ {x ∈ S | ∀ r : ℝ, 0 < r → r < 1 / (j + 1) →
    m (ball x r) ≤ ((j : ℝ≥0∞) + 1) * ENNReal.ofReal r ^ d} with hFj
  have hhyp : ∀ j : ℕ, ∀ y (ρ : ℝ), 0 < ρ → ρ < 1 / (2 * (j + 1)) →
      (ball y ρ ∩ closure (Fj j)).Nonempty →
      m (ball y ρ) ≤ (2 ^ d * ((j : ℝ≥0∞) + 1)) * ENNReal.ofReal ρ ^ d := by
    intro j y ρ hρ hρδ ⟨z, hzb, hzG⟩
    obtain ⟨w, hwb, hwF⟩ := mem_closure_iff.1 hzG _ isOpen_ball hzb
    have h2ρ : 2 * ρ < 1 / (j + 1) := by
      have : (0 : ℝ) < j + 1 := by positivity
      rw [lt_div_iff₀ (by positivity)] at hρδ
      rw [lt_div_iff₀ this]; linarith
    have hsub : ball y ρ ⊆ ball w (2 * ρ) :=
      ball_subset_ball' (by rw [dist_comm]; linarith [mem_ball.1 hwb])
    calc m (ball y ρ) ≤ m (ball w (2 * ρ)) := measure_mono hsub
      _ ≤ ((j : ℝ≥0∞) + 1) * ENNReal.ofReal (2 * ρ) ^ d := hwF.2 _ (by positivity) h2ρ
      _ = (2 ^ d * ((j : ℝ≥0∞) + 1)) * ENNReal.ofReal ρ ^ d := by
        rw [ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.ofReal_ofNat]; ring
  have hae : ∀ j : ℕ, ∀ᵐ x ∂μ, x ∈ closure (Fj j) →
      Tendsto (fun r ↦ m (ball x r \ closure (Fj j)) / ENNReal.ofReal r ^ d) (𝓝[>] 0) (𝓝 0) :=
    fun j ↦ ae_tendsto_ball_sdiff_div_pow μ m isClosed_closure (by positivity)
      (by finiteness) (hhyp j)
  filter_upwards [ae_all_iff.2 hae] with x hx hxS
  by_cases hF : ∃ j, x ∈ Fj j
  · obtain ⟨j, hj⟩ := hF
    left
    refine Tendsto.limsup_eq (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hx j (subset_closure hj)) (fun _ ↦ bot_le) fun r ↦ ?_)
    have hG0 : m (ball x r ∩ closure (Fj j)) = 0 :=
      le_antisymm (hmS ▸ measure_mono (inter_subset_right.trans
        (closure_minimal (sep_subset _ _) hS))) bot_le
    gcongr ?_ / _
    simpa [hG0] using measure_le_inter_add_sdiff m (ball x r) (closure (Fj j))
  · right
    push Not at hF
    refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (max (c : ℝ) (1 / ε))
    have hjF := hF j
    simp only [Fj, mem_ofPred_eq, not_and, not_forall, not_le] at hjF
    obtain ⟨r, hr0, hrj, hlt⟩ := hjF hxS
    refine ⟨r, ⟨hr0, ?_⟩, ?_⟩
    · have h1 : 1 < j * ε := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hj)
      refine hrj.trans ?_
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · have hρ0 : ENNReal.ofReal r ^ d ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hr0).ne'
      have hρt : ENNReal.ofReal r ^ d ≠ ∞ := by finiteness
      have hcj : (c : ℝ≥0∞) ≤ (j : ℝ≥0∞) + 1 := by
        have : (c : ℝ) ≤ j := ((le_max_left _ _).trans_lt hj).le
        have : (c : ℝ≥0∞) ≤ j := by exact_mod_cast this
        exact this.trans le_self_add
      rw [ENNReal.le_div_iff_mul_le (Or.inl hρ0) (Or.inl hρt)]
      calc (c : ℝ≥0∞) * ENNReal.ofReal r ^ d ≤ ((j : ℝ≥0∞) + 1) * ENNReal.ofReal r ^ d := by
            gcongr
        _ ≤ m (ball x r) := hlt.le

/-- A measurable set agrees, up to a `μ`-null set, with a countable union of closed subsets. -/
theorem exists_isClosed_subset_measure_sdiff_eq_zero (μ : Measure F) [μ.IsAddHaarMeasure]
    {S : Set F} (hS : MeasurableSet S) :
    ∃ C : ℕ × ℕ → Set F, (∀ k, IsClosed (C k)) ∧ (∀ k, C k ⊆ S) ∧ μ (S \ ⋃ k, C k) = 0 := by
  have h : ∀ k : ℕ × ℕ, ∃ K, K ⊆ S ∩ ball 0 k.1 ∧ IsClosed K ∧
      μ ((S ∩ ball 0 k.1) \ K) < (k.2 : ℝ≥0∞)⁻¹ := fun k ↦
    (hS.inter measurableSet_ball).exists_isClosed_sdiff_lt
      (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  choose C hCS hCc hCμ using h
  refine ⟨C, hCc, fun k ↦ (hCS k).trans inter_subset_left, ?_⟩
  have hsub : S \ ⋃ k, C k ⊆ ⋃ n : ℕ, ((S ∩ ball 0 n) \ ⋃ k, C k) := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.2 ⟨n, ⟨hx.1, mem_ball_zero_iff.2 hn⟩, hx.2⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  refine le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun k ↦ ?_) bot_le
  refine (measure_mono fun y hy ↦ ?_).trans (hCμ (n, k)).le
  exact ⟨hy.1, fun h ↦ hy.2 (mem_iUnion.2 ⟨(n, k), h⟩)⟩

end MickleRado

/-- **Density theorem of Mickle and Radó** (Mattila, *Geometry of Sets and Measures in Euclidean
Spaces*, Theorem 18.5). Let `ψ` be a monotone, countably subadditive set function on a
finite-dimensional real normed space `F` (not necessarily a measure), and let `S` be a measurable
set with `ψ(S) = 0`. Then for `μ`-almost every `x ∈ S` (`μ` a Haar measure) the upper density
`limsup_{r ↓ 0} r^{-dim F} ψ(B(x, r))` is either `0` or `∞`. -/
theorem ae_limsup_eq_zero_or_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] (ψ : Set F → ℝ≥0∞) (hmono : Monotone ψ)
    (hsub : ∀ s : ℕ → Set F, ψ (⋃ i, s i) ≤ ∑' i, ψ (s i)) {S : Set F} (hS : MeasurableSet S)
    (hψ : ψ S = 0) :
    ∀ᵐ x ∂μ, x ∈ S →
      limsup (fun r ↦ ψ (ball x r) / ENNReal.ofReal r ^ finrank ℝ F) (𝓝[>] 0) = 0 ∨
      limsup (fun r ↦ ψ (ball x r) / ENNReal.ofReal r ^ finrank ℝ F) (𝓝[>] 0) = ⊤ := by
  have h0 : ψ ∅ = 0 := le_antisymm (hψ ▸ hmono (empty_subset S)) bot_le
  let m : OuterMeasure F :=
    { measureOf := ψ, empty := h0, mono := fun h ↦ hmono h, iUnion_nat := fun s _ ↦ hsub s }
  obtain ⟨C, hCc, hCS, hnull⟩ := MickleRado.exists_isClosed_subset_measure_sdiff_eq_zero μ hS
  have hC := fun k ↦ MickleRado.ae_limsup_eq_zero_or_top_of_isClosed μ m (hCc k)
    (le_antisymm (hψ ▸ hmono (hCS k)) bot_le)
  filter_upwards [ae_all_iff.2 hC, measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxn hxS
  have : x ∈ ⋃ k, C k := by
    by_contra h
    exact hxn ⟨hxS, h⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 this
  exact hx k hk

end BV
