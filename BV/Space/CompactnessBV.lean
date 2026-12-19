/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Space.Compactness
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Compactness theorem for `BV`

Every sequence bounded in `BV(Ω)` has a subsequence converging in `L¹_loc(Ω)` to an element of
`BV(Ω)`.

## Main declarations

* `BVSpace.exists_subseq_tendsto`: the compactness theorem.
* `exists_limit_of_local_cauchy`: completeness of `L¹_loc` along a measurable exhaustion.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal

set_option linter.unusedSectionVars false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

section Exhaustion

variable (Ω) in
/-- A compact exhaustion of `Ω`. -/
def exhaust (n : ℕ) : Set E :=
  closedBall 0 n ∩ {x | ∀ y, y ∉ (Ω : Set E) → 1 / ((n : ℝ) + 1) ≤ dist x y}

theorem isCompact_exhaust (n : ℕ) : IsCompact (exhaust Ω n) := by
  refine (isCompact_closedBall 0 (n : ℝ)).inter_right ?_
  have : {x : E | ∀ y, y ∉ (Ω : Set E) → 1 / ((n : ℝ) + 1) ≤ dist x y} =
      ⋂ y ∈ (Ω : Set E)ᶜ, {x : E | 1 / ((n : ℝ) + 1) ≤ dist x y} := by
    ext x; simp
  rw [this]
  exact isClosed_biInter fun y _ ↦
    isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem exhaust_subset (n : ℕ) : exhaust Ω n ⊆ Ω := by
  intro x hx
  by_contra h
  have := hx.2 x h
  simp at this
  have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem exhaust_mono : Monotone (exhaust Ω) := by
  intro n m hnm x hx
  refine ⟨closedBall_subset_closedBall (by exact_mod_cast hnm) hx.1, fun y hy ↦ ?_⟩
  refine le_trans ?_ (hx.2 y hy)
  gcongr

theorem exists_subset_exhaust {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ n, K ⊆ exhaust Ω n := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_thickening_subset_open Ω.isOpen hKΩ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨n, hn⟩ := exists_nat_ge (max R (1 / r))
  refine ⟨n, fun x hx ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · exact closedBall_subset_closedBall ((le_max_left _ _).trans hn) (hR hx)
  · have h1 : r ≤ dist y x := by
      by_contra h
      exact hy (hrΩ (Metric.mem_thickening_iff.2 ⟨x, hx, not_le.1 h⟩))
    have h2 : 1 / r ≤ (n : ℝ) := (le_max_right _ _).trans hn
    have h3 : 1 / ((n : ℝ) + 1) ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hr] at h2
      nlinarith
    rw [dist_comm]
    exact h3.trans h1

theorem iUnion_exhaust : (⋃ n, exhaust Ω n) = Ω := by
  refine Set.Subset.antisymm (Set.iUnion_subset exhaust_subset) fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := exists_subset_exhaust (isCompact_singleton (x := x))
    (Set.singleton_subset_iff.2 hx)
  exact Set.mem_iUnion.2 ⟨n, hn rfl⟩

end Exhaustion

section Weight

variable (K : ℕ → Set E)

/-- A weight, equal to `2⁻ⁿ` on `K n \ K (n-1)` (for increasing `K`) and `0` outside `⋃ K n`. -/
def weight (x : E) : ℝ≥0∞ := ⨆ n, (K n).indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞) ^ n) x

variable {K}

theorem measurable_weight (hK : ∀ n, MeasurableSet (K n)) : Measurable (weight K) :=
  Measurable.iSup fun n ↦ measurable_const.indicator (hK n)

theorem weight_le_one (x : E) : weight K x ≤ 1 :=
  iSup_le fun n ↦ by
    by_cases hx : x ∈ K n
    · simp only [indicator_of_mem hx]
      exact pow_le_one₀ (zero_le) (by norm_num)
    · simp [indicator_of_notMem hx]

theorem pow_le_weight {n : ℕ} {x : E} (hx : x ∈ K n) : (2⁻¹ : ℝ≥0∞) ^ n ≤ weight K x :=
  le_iSup_of_le n (by simp [indicator_of_mem hx])

theorem weight_eq_zero {x : E} (hx : x ∉ ⋃ n, K n) : weight K x = 0 := by
  simp only [weight, ENNReal.iSup_eq_zero]
  intro n
  exact indicator_of_notMem (fun h ↦ hx (Set.mem_iUnion.2 ⟨n, h⟩)) _

theorem weight_le_of_notMem (hmono : Monotone K) {N : ℕ} {x : E} (hx : x ∉ K N) :
    weight K x ≤ (2⁻¹ : ℝ≥0∞) ^ (N + 1) :=
  iSup_le fun n ↦ by
    by_cases hn : n ≤ N
    · simp [indicator_of_notMem (fun h ↦ hx (hmono hn h))]
    · refine (indicator_le_self' (fun _ _ ↦ zero_le) x).trans ?_
      exact pow_le_pow_right_of_le_one' (by norm_num) (by omega)

end Weight

section Complete

theorem _root_.Lp.edist_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a b : Lp ℝ 1 μ) : edist a b = ∫⁻ x, ‖a x - b x‖ₑ ∂μ := by
  rw [Lp.edist_def, eLpNorm_one_eq_lintegral_eNorm
    ((Lp.aestronglyMeasurable a).sub (Lp.aestronglyMeasurable b))]
  rfl

variable {K : ℕ → Set E}

theorem lintegral_mul_weight_le (hK : ∀ n, MeasurableSet (K n)) (hmono : Monotone K)
    {f : E → ℝ≥0∞} (hf : Measurable f) (N : ℕ) :
    ∫⁻ x, f x * weight K x ≤
      (∫⁻ x in K N, f x) + (2⁻¹ : ℝ≥0∞) ^ (N + 1) * ∫⁻ x in ⋃ n, K n, f x := by
  have hU : MeasurableSet (⋃ n, K n) := MeasurableSet.iUnion hK
  calc ∫⁻ x, f x * weight K x
      ≤ ∫⁻ x, (K N).indicator f x + (2⁻¹ : ℝ≥0∞) ^ (N + 1) * (⋃ n, K n).indicator f x := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hxK : x ∈ K N
        · calc f x * weight K x ≤ f x * 1 := mul_le_mul_right (weight_le_one x) _
            _ = (K N).indicator f x := by simp [indicator_of_mem hxK]
            _ ≤ _ := le_self_add
        · by_cases hxU : x ∈ ⋃ n, K n
          · calc f x * weight K x ≤ f x * (2⁻¹ : ℝ≥0∞) ^ (N + 1) :=
                  mul_le_mul_right (weight_le_of_notMem hmono hxK) _
              _ = (2⁻¹ : ℝ≥0∞) ^ (N + 1) * (⋃ n, K n).indicator f x := by
                  rw [indicator_of_mem hxU, mul_comm]
              _ ≤ _ := le_add_self
          · simp [weight_eq_zero hxU]
    _ = _ := by
        rw [lintegral_add_left (hf.indicator (hK N)),
          lintegral_const_mul _ (hf.indicator hU), lintegral_indicator (hK N),
          lintegral_indicator hU]

/-- **Completeness of `L¹_loc`** (for a measurable exhaustion): a sequence of measurable
functions which is bounded in `L¹(⋃ K n)` and Cauchy in `L¹(K n)` for every `n` converges in
`L¹(K n)` for every `n` to a measurable function. -/
theorem exists_limit_of_local_cauchy (hK : ∀ n, MeasurableSet (K n)) (hmono : Monotone K)
    {F : ℕ → E → ℝ} (hF : ∀ k, Measurable (F k)) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hbound : ∀ k, ∫⁻ x in ⋃ n, K n, ‖F k x‖ₑ ≤ B)
    (hcauchy : ∀ n, ∀ ε > 0, ∃ L, ∀ k ≥ L, ∀ l ≥ L, ∫⁻ x in K n, ‖F k x - F l x‖ₑ ≤ ε) :
    ∃ G : E → ℝ, Measurable G ∧
      ∀ n, Tendsto (fun k ↦ ∫⁻ x in K n, ‖F k x - G x‖ₑ) atTop (𝓝 0) := by
  set ν : Measure E := volume.withDensity (weight K) with hν
  have hw := measurable_weight hK
  have hlin : ∀ {f : E → ℝ≥0∞}, Measurable f → ∫⁻ x, f x ∂ν = ∫⁻ x, f x * weight K x := by
    intro f hf
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hw hf]
    simp [mul_comm]
  have hU : MeasurableSet (⋃ n, K n) := MeasurableSet.iUnion hK
  have hmem : ∀ k, MemLp (F k) 1 ν := by
    intro k
    rw [memLp_iff, eLpNorm_one_eq_lintegral_eNorm (hF k).aestronglyMeasurable,
      hlin (hF k).eNorm]
    calc _ ≤ ∫⁻ x, (⋃ n, K n).indicator (fun x ↦ ‖F k x‖ₑ) x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ ⋃ n, K n
          · simpa [indicator_of_mem hx] using mul_le_of_le_one_right' (a := ‖F k x‖ₑ)
              (weight_le_one (K := K) x)
          · simp [weight_eq_zero hx, indicator_of_notMem hx]
      _ = ∫⁻ x in ⋃ n, K n, ‖F k x‖ₑ := lintegral_indicator hU _
      _ < ∞ := (hbound k).trans_lt hB.lt_top
  set v : ℕ → Lp ℝ 1 ν := fun k ↦ (hmem k).toLp (F k) with hv
  have hedist : ∀ k l : ℕ, edist (v k) (v l) = ∫⁻ x, ‖F k x - F l x‖ₑ * weight K x := by
    intro k l
    have hm : Measurable fun x ↦ ‖F k x - F l x‖ₑ := ((hF k).sub (hF l)).eNorm
    rw [Lp.edist_eq_lintegral, ← hlin hm]
    refine lintegral_congr_ae ?_
    filter_upwards [(hmem k).coeFn_toLp, (hmem l).coeFn_toLp] with x h1 h2
    simp only [hv, h1, h2]
  have hcau : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set ε' := ENNReal.ofReal ε with hε'
    have hε'0 : 0 < ε' / 2 := ENNReal.div_pos (by simpa [hε'] using hε) (by norm_num)
    have hε'top : ε' / 2 ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top (by norm_num)
    have hlim : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (N + 1) * (2 * B)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const
        ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)) (Or.inr (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hB))
      simpa using this
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε'0)).exists
    obtain ⟨L, hL⟩ := hcauchy N (ε' / 2) hε'0
    refine ⟨L, fun k hk l hl ↦ ?_⟩
    rw [← edist_lt_ofReal, hedist k l]
    have hA := hL k hk l hl
    have hC : (2⁻¹ : ℝ≥0∞) ^ (N + 1) * ∫⁻ x in ⋃ n, K n, ‖F k x - F l x‖ₑ < ε' / 2 := by
      refine lt_of_le_of_lt ?_ hN
      gcongr
      calc ∫⁻ x in ⋃ n, K n, ‖F k x - F l x‖ₑ
          ≤ ∫⁻ x in ⋃ n, K n, (‖F k x‖ₑ + ‖F l x‖ₑ) := lintegral_mono fun x ↦ eNorm_sub_le
        _ = (∫⁻ x in ⋃ n, K n, ‖F k x‖ₑ) + ∫⁻ x in ⋃ n, K n, ‖F l x‖ₑ :=
          lintegral_add_left (hF k).eNorm _
        _ ≤ B + B := add_le_add (hbound k) (hbound l)
        _ = 2 * B := (two_mul B).symm
    calc ∫⁻ x, ‖F k x - F l x‖ₑ * weight K x
        ≤ (∫⁻ x in K N, ‖F k x - F l x‖ₑ) +
            (2⁻¹ : ℝ≥0∞) ^ (N + 1) * ∫⁻ x in ⋃ n, K n, ‖F k x - F l x‖ₑ :=
          lintegral_mul_weight_le hK hmono ((hF k).sub (hF l)).eNorm N
      _ < ε' / 2 + ε' / 2 :=
          ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hε'top hA) hA hC
      _ = ε' := ENNReal.add_halves _
  obtain ⟨g', hg'⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨g', (Lp.stronglyMeasurable g').measurable, fun n ↦ ?_⟩
  have h0 : Tendsto (fun k ↦ ∫⁻ x, ‖F k x - g' x‖ₑ * weight K x) atTop (𝓝 0) := by
    refine (tendsto_iff_edist_tendsto_0.1 hg').congr fun k ↦ ?_
    have hm : Measurable fun x ↦ ‖F k x - g' x‖ₑ :=
      ((hF k).sub (Lp.stronglyMeasurable g').measurable).eNorm
    rw [Lp.edist_eq_lintegral, ← hlin hm]
    refine lintegral_congr_ae ?_
    filter_upwards [(hmem k).coeFn_toLp] with x h1
    simp only [hv, h1]
  have h1 := ENNReal.Tendsto.const_mul h0
    (Or.inr (ENNReal.pow_ne_top (by norm_num) : (2 : ℝ≥0∞) ^ n ≠ ∞))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun _ ↦ zero_le) (fun k ↦ ?_)
  have hm : Measurable fun x ↦ ‖F k x - g' x‖ₑ :=
    ((hF k).sub (Lp.stronglyMeasurable g').measurable).eNorm
  rw [← lintegral_indicator (hK n), show (2 : ℝ≥0∞) ^ n * ∫⁻ x, ‖F k x - g' x‖ₑ * weight K x =
    ∫⁻ x, 2 ^ n * (‖F k x - g' x‖ₑ * weight K x) from (lintegral_const_mul _ (hm.mul hw)).symm]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ K n
  · rw [indicator_of_mem hx]
    have h2 : (1 : ℝ≥0∞) ≤ 2 ^ n * weight K x := by
      calc (1 : ℝ≥0∞) = 2 ^ n * (2⁻¹) ^ n := by
            rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
        _ ≤ 2 ^ n * weight K x := mul_le_mul_right (pow_le_weight hx) _
    calc ‖F k x - g' x‖ₑ = ‖F k x - g' x‖ₑ * 1 := (mul_one _).symm
      _ ≤ ‖F k x - g' x‖ₑ * (2 ^ n * weight K x) := mul_le_mul_right h2 _
      _ = 2 ^ n * (‖F k x - g' x‖ₑ * weight K x) := by ring
  · simp [indicator_of_notMem hx]

end Complete

section Stage

theorem lintegral_iUnion_of_monotone {K : ℕ → Set E} (hK : ∀ n, MeasurableSet (K n))
    (hmono : Monotone K) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ⋃ n, K n, f x = ⨆ n, ∫⁻ x in K n, f x := by
  rw [← lintegral_indicator (MeasurableSet.iUnion hK)]
  rw [iSup_congr fun n ↦ (lintegral_indicator (hK n) f).symm]
  rw [← lintegral_iSup (fun n ↦ hf.indicator (hK n))]
  · refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ ⋃ n, K n
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
      rw [indicator_of_mem hx]
      exact le_antisymm (le_iSup_of_le m (le_of_eq (indicator_of_mem hm f).symm))
        (iSup_le fun n ↦ indicator_le_self' (fun _ _ ↦ zero_le) x)
    · simp only [indicator_of_notMem hx]
      refine (iSup_eq_bot.2 fun n ↦ ?_).symm
      exact indicator_of_notMem (fun h ↦ hx (Set.mem_iUnion.2 ⟨n, h⟩)) _
  · intro n m hnm x
    exact indicator_le_indicator_of_subset (hmono hnm) (fun _ ↦ zero_le) x

theorem lintegral_enorm_toLp_le (f : BVSpace Ω) {s : Set E} (hs : s ⊆ Ω) :
    ∫⁻ x in s, ‖BVSpace.toLp f x‖ₑ ≤ ENNReal.ofReal ‖BVSpace.toLp f‖ := by
  calc ∫⁻ x in s, ‖BVSpace.toLp f x‖ₑ ≤ ∫⁻ x in (Ω : Set E), ‖BVSpace.toLp f x‖ₑ :=
        lintegral_mono_set hs
    _ = ENNReal.ofReal ‖BVSpace.toLp f‖ := by
        rw [ofReal_norm, Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm
          (Lp.aestronglyMeasurable _)]

/-- Stage 1: a subsequence of a `BV`-bounded sequence converges in `L¹(K n)` for every `n`. -/
theorem exists_subseq_local_limit (u : ℕ → BVSpace Ω) {M : ℝ} (hM : ∀ k, ‖u k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (G : E → ℝ), StrictMono φ ∧ Measurable G ∧
      ∀ n, Tendsto (fun k ↦ ∫⁻ x in exhaust Ω n, ‖BVSpace.toLp (u (φ k)) x - G x‖ₑ)
        atTop (𝓝 0) := by
  let S : ∀ n : ℕ, Set (Lp ℝ 1 (volume.restrict (exhaust Ω n))) := fun n ↦
    {v : Lp ℝ 1 (volume.restrict (exhaust Ω n)) |
      ∃ f : BVSpace Ω, ‖f‖ ≤ M ∧ v =ᵐ[volume.restrict (exhaust Ω n)] ⇑(BVSpace.toLp f)}
  have hS : ∀ n, TotallyBounded (S n) := fun n ↦
    totallyBounded_bvBall (isCompact_exhaust n) (exhaust_subset n) M
  have hmem : ∀ n k, MemLp (BVSpace.toLp (u k)) 1 (volume.restrict (exhaust Ω n)) := fun n k ↦
    (Lp.memLp (BVSpace.toLp (u k))).mono_measure (Measure.restrict_mono (exhaust_subset n) le_rfl)
  let R : ∀ n, ℕ → Lp ℝ 1 (volume.restrict (exhaust Ω n)) := fun n k ↦ (hmem n k).toLp _
  have hR : ∀ n k, R n k ∈ S n := fun n k ↦ ⟨u k, hM k, (hmem n k).coeFn_toLp⟩
  have hP : IsCompact (Set.pi Set.univ fun n ↦ closure (S n)) :=
    isCompact_univ_pi fun n ↦ TotallyBounded.isCompact_of_isClosed (hS n).closure isClosed_closure
  obtain ⟨a, -, φ, hφ, hlim⟩ := hP.tendsto_subseq
    (x := fun k n ↦ R n k) fun k n _ ↦ subset_closure (hR n k)
  have hcoord : ∀ n, Tendsto (fun k ↦ R n (φ k)) atTop (𝓝 (a n)) := fun n ↦
    tendsto_pi_nhds.1 hlim n
  have hedist : ∀ n k l, edist (R n k) (R n l) =
      ∫⁻ x in exhaust Ω n, ‖BVSpace.toLp (u k) x - BVSpace.toLp (u l) x‖ₑ := by
    intro n k l
    rw [Lp.edist_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [(hmem n k).coeFn_toLp, (hmem n l).coeFn_toLp] with x h1 h2
    simp only [R, h1, h2]
  have hbound : ∀ k, ∫⁻ x in ⋃ n, exhaust Ω n, ‖BVSpace.toLp (u (φ k)) x‖ₑ ≤
      ENNReal.ofReal M := by
    intro k
    rw [iUnion_exhaust]
    exact (lintegral_enorm_toLp_le _ subset_rfl).trans
      (ENNReal.ofReal_le_ofReal ((BVSpace.norm_toLp_le _).trans (hM _)))
  obtain ⟨G, hG, hconv⟩ := exists_limit_of_local_cauchy
    (K := exhaust Ω) (fun n ↦ (isCompact_exhaust n).isClosed.measurableSet) exhaust_mono
    (F := fun k ↦ ⇑(BVSpace.toLp (u (φ k))))
    (fun k ↦ (Lp.stronglyMeasurable _).measurable) ENNReal.ofReal_ne_top hbound
    (fun n ε hε ↦ by
      obtain ⟨L, hL⟩ := EMetric.cauchySeq_iff.1 (hcoord n).cauchySeq ε hε
      exact ⟨L, fun k hk l hl ↦ by rw [← hedist]; exact (hL k hk l hl).le⟩)
  exact ⟨φ, G, hφ, hG, hconv⟩

/-- Local `L¹` convergence implies convergence against test functions. -/
theorem tendsto_integral_mul_testFunction_of_local {F : ℕ → E → ℝ} {G : E → ℝ}
    (hF : ∀ k, IntegrableOn (F k) Ω) (hG : IntegrableOn G Ω)
    (h : ∀ n, Tendsto (fun k ↦ ∫ x in exhaust Ω n, ‖F k x - G x‖) atTop (𝓝 0))
    (ψ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k ↦ ∫ x, F k x * ψ x) atTop (𝓝 (∫ x, G x * ψ x)) := by
  obtain ⟨n, hn⟩ := exists_subset_exhaust ψ.hasCompactSupport ψ.tsupport_subset
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hint (u : E → ℝ) (hu : IntegrableOn u Ω) : Integrable (fun x ↦ u x * ψ x) := by
    simpa only [smul_eq_mul, mul_comm] using ψ.integrable_smul hu.locallyIntegrableOn
  have h2 : Tendsto (fun k ↦ C * ∫ x in exhaust Ω n, ‖F k x - G x‖) atTop (𝓝 0) := by
    simpa using (h n).const_mul C
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) h2
  have e : (∫ x, F k x * ψ x) - ∫ x, G x * ψ x = ∫ x, (F k x - G x) * ψ x := by
    rw [← integral_sub (hint _ (hF k)) (hint _ hG)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [e]
  have hz : ∀ x ∉ exhaust Ω n, (F k x - G x) * ψ x = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hn h)), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hint2 : IntegrableOn (fun x ↦ ‖F k x - G x‖) (exhaust Ω n) :=
    have h0 : IntegrableOn (fun x ↦ ‖F k x - G x‖) Ω volume := ((hF k).sub hG).norm
    h0.mono_set (exhaust_subset n)
  calc ‖∫ x in exhaust Ω n, (F k x - G x) * ψ x‖
      ≤ ∫ x in exhaust Ω n, C * ‖F k x - G x‖ :=
        norm_integral_le_of_norm_le (hint2.const_mul C)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul]
            calc ‖F k x - G x‖ * ‖ψ x‖ ≤ ‖F k x - G x‖ * C :=
                  mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
              _ = C * ‖F k x - G x‖ := mul_comm _ _)
    _ = C * ∫ x in exhaust Ω n, ‖F k x - G x‖ := integral_const_mul _ _

end Stage

/-- **Compactness in `BV`.** Every sequence which is bounded in `BV(Ω)` has a subsequence
converging in `L¹_loc(Ω)` to some `g ∈ BV(Ω)` with `‖g‖ ≤ M`. -/
theorem BVSpace.exists_subseq_tendsto (u : ℕ → BVSpace Ω) {M : ℝ} (hM : ∀ k, ‖u k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : BVSpace Ω), StrictMono φ ∧ ‖g‖ ≤ M ∧ ∀ K : Set E, IsCompact K →
      K ⊆ Ω → Tendsto (fun k ↦ ∫ x in K, |BVSpace.toLp (u (φ k)) x - BVSpace.toLp g x|)
        atTop (𝓝 0) := by
  -- extract a subsequence along which the `L¹` norms and the variations converge
  have hab : ∀ k, (‖BVSpace.toLp (u k)‖, BVSpace.var (u k)) ∈
      Set.Icc (0 : ℝ) M ×ˢ Set.Icc (0 : ℝ) M := fun k ↦
    ⟨⟨norm_nonneg _, (BVSpace.norm_toLp_le _).trans (hM k)⟩,
      ⟨BVSpace.var_nonneg _, (BVSpace.var_le_norm _).trans (hM k)⟩⟩
  obtain ⟨⟨A, B⟩, -, φ₂, hφ₂, hAB⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc _ _ |>.prod (Metric.isBounded_Icc _ _)) hab
  have hA : Tendsto (fun k ↦ ‖BVSpace.toLp (u (φ₂ k))‖) atTop (𝓝 A) :=
    (continuous_fst.tendsto _).comp hAB
  have hB : Tendsto (fun k ↦ BVSpace.var (u (φ₂ k))) atTop (𝓝 B) :=
    (continuous_snd.tendsto _).comp hAB
  have hABM : A + B ≤ M := le_of_tendsto' (hA.add hB) fun k ↦ by
    have := hM (φ₂ k)
    rw [BVSpace.norm_def] at this
    exact this
  obtain ⟨φ₁, G, hφ₁, hG, hconv⟩ := exists_subseq_local_limit (fun k ↦ u (φ₂ k)) (M := M)
    fun k ↦ hM _
  set φ : ℕ → ℕ := φ₂ ∘ φ₁ with hφ
  have hA' : Tendsto (fun k ↦ ‖BVSpace.toLp (u (φ k))‖) atTop (𝓝 A) := hA.comp hφ₁.tendsto_atTop
  have hB' : Tendsto (fun k ↦ BVSpace.var (u (φ k))) atTop (𝓝 B) := hB.comp hφ₁.tendsto_atTop
  have hA0 : 0 ≤ A := ge_of_tendsto' hA' fun k ↦ norm_nonneg _
  have hB0 : 0 ≤ B := ge_of_tendsto' hB' fun k ↦ BVSpace.var_nonneg _
  have hmeasF : ∀ k, Measurable (⇑(BVSpace.toLp (u (φ k)))) := fun k ↦
    (Lp.stronglyMeasurable _).measurable
  -- `G` is integrable on `Ω` with `∫_Ω |G| ≤ A`
  have hGK : ∀ n, ∫⁻ x in exhaust Ω n, ‖G x‖ₑ ≤ ENNReal.ofReal A := by
    intro n
    have hle : ∀ k, ∫⁻ x in exhaust Ω n, ‖G x‖ₑ ≤
        ENNReal.ofReal ‖BVSpace.toLp (u (φ k))‖ +
          ∫⁻ x in exhaust Ω n, ‖BVSpace.toLp (u (φ k)) x - G x‖ₑ := by
      intro k
      calc ∫⁻ x in exhaust Ω n, ‖G x‖ₑ
          ≤ ∫⁻ x in exhaust Ω n, (‖BVSpace.toLp (u (φ k)) x‖ₑ +
              ‖BVSpace.toLp (u (φ k)) x - G x‖ₑ) := by
            refine lintegral_mono fun x ↦ ?_
            have := eNorm_sub_le (a := BVSpace.toLp (u (φ k)) x)
              (b := BVSpace.toLp (u (φ k)) x - G x)
            rwa [sub_sub_cancel] at this
        _ = (∫⁻ x in exhaust Ω n, ‖BVSpace.toLp (u (φ k)) x‖ₑ) +
              ∫⁻ x in exhaust Ω n, ‖BVSpace.toLp (u (φ k)) x - G x‖ₑ :=
            lintegral_add_left (hmeasF k).eNorm _
        _ ≤ _ := add_le_add (lintegral_enorm_toLp_le (u (φ k)) (exhaust_subset n)) le_rfl
    have := ge_of_tendsto' ((ENNReal.tendsto_ofReal hA').add (hconv n)) hle
    simpa using this
  have hGΩ : ∫⁻ x in (Ω : Set E), ‖G x‖ₑ ≤ ENNReal.ofReal A := by
    rw [← iUnion_exhaust, lintegral_iUnion_of_monotone
      (fun n ↦ (isCompact_exhaust n).isClosed.measurableSet) exhaust_mono hG.eNorm]
    exact iSup_le hGK
  have hGint : IntegrableOn G Ω :=
    ⟨hG.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 (hGΩ.trans_lt ENNReal.ofReal_lt_top)⟩
  -- the `L¹` limit
  set gL : Lp ℝ 1 (volume.restrict (Ω : Set E)) :=
    (memLp_one_iff_integrable.2 hGint).toLp G with hgL
  have hgLae : ⇑gL =ᵐ[volume.restrict (Ω : Set E)] G := MemLp.coeFn_toLp _
  -- real-valued local convergence
  have hreal : ∀ n, Tendsto (fun k ↦ ∫ x in exhaust Ω n,
      ‖BVSpace.toLp (u (φ k)) x - G x‖) atTop (𝓝 0) := by
    intro n
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hconv n)
    rw [ENNReal.toReal_zero] at this
    refine this.congr fun k ↦ ?_
    exact (integral_norm_eq_lintegral_eNorm ((hmeasF k).sub hG).aestronglyMeasurable).symm
  -- the variation of the limit
  have hvar : variation Ω (⇑gL) ≤ ENNReal.ofReal B := by
    have h1 := variation_le_liminf (Ω := Ω) (l := atTop) (f := ⇑gL)
      (fk := fun k ↦ ⇑(BVSpace.toLp (u (φ k)))) (fun ψ ↦ by
        rw [integral_mul_testFunction_congr_ae hgLae]
        exact tendsto_integral_mul_testFunction_of_local (fun k ↦ integrableOn_lp _) hGint
          hreal ψ)
    have h2 : Tendsto (fun k ↦ variation Ω ⇑(BVSpace.toLp (u (φ k)))) atTop
        (𝓝 (ENNReal.ofReal B)) := by
      refine (ENNReal.tendsto_ofReal hB').congr fun k ↦ ?_
      exact (ENNReal.ofReal_toReal (BVSpace.varLp_toLp_lt_top _).ne)
    rwa [h2.liminf_eq] at h1
  have hfin : varLp Ω gL < ∞ := hvar.trans_lt ENNReal.ofReal_lt_top
  refine ⟨φ, BVSpace.mk gL hfin, hφ₂.comp hφ₁, ?_, fun K hK hKΩ ↦ ?_⟩
  · rw [BVSpace.norm_def]
    simp only [BVSpace.toLp_mk]
    have h1 : ‖gL‖ ≤ A := by
      refine (ENNReal.ofReal_le_ofReal_iff hA0).1 ?_
      rw [ofReal_norm, Lp.eNorm_def,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      calc ∫⁻ x, ‖gL x‖ₑ ∂volume.restrict (Ω : Set E) = ∫⁻ x in (Ω : Set E), ‖G x‖ₑ :=
            lintegral_congr_ae (hgLae.mono fun x hx ↦ by simp only [hx])
        _ ≤ _ := hGΩ
    have h2 : BVSpace.var (BVSpace.mk gL hfin) ≤ B :=
      ENNReal.toReal_le_of_le_ofReal hB0 hvar
    linarith
  · obtain ⟨n, hn⟩ := exists_subset_exhaust hK hKΩ
    refine squeeze_zero (fun k ↦ setIntegral_nonneg hK.measurableSet fun x _ ↦ abs_nonneg _)
      (fun k ↦ ?_) (hreal n)
    have hae : ∀ᵐ x ∂volume.restrict K, gL x = G x :=
      ae_restrict_of_ae_restrict_of_subset hKΩ hgLae
    have hint : IntegrableOn (fun x ↦ ‖BVSpace.toLp (u (φ k)) x - G x‖) (exhaust Ω n) := by
      have h0 : IntegrableOn (fun x ↦ ‖BVSpace.toLp (u (φ k)) x - G x‖) Ω volume :=
        ((integrableOn_lp _).sub hGint).norm
      exact h0.mono_set (exhaust_subset n)
    calc ∫ x in K, |BVSpace.toLp (u (φ k)) x - (BVSpace.toLp (BVSpace.mk gL hfin)) x|
        = ∫ x in K, ‖BVSpace.toLp (u (φ k)) x - G x‖ := by
          refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
          simp only [BVSpace.toLp_mk, hx, Real.norm_eq_abs]
      _ ≤ ∫ x in exhaust Ω n, ‖BVSpace.toLp (u (φ k)) x - G x‖ :=
          setIntegral_mono_set hint (Eventually.of_forall fun x ↦ norm_nonneg _)
            (Eventually.of_forall hn)

end BV
