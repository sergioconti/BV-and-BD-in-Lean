/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.BesicovitchFederer.Hyperplane

/-!
# Finiteness of the fibres of the projection onto a hyperplane

Let `m + 1 = finrank ℝ E`, `v ≠ 0` and `f = projOrth v`. Eilenberg's inequality for the counting
measure on the fibres (Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Theorem 7.7
with `s = m`) bounds the upper integral of `y ↦ #(A ∩ f⁻¹{y})` with respect to `ℋ^m` by
`2^m ℋ^m(A)` (Mathlib's Hausdorff measure is not normalized). Consequently, if `ℋ^m(A) < ∞`, then
for `ℋ^m`-a.e. `y` the fibre `A ∩ f⁻¹{y}` is finite (Mattila, Lemma 18.4).

## Main declarations

* `exists_measurable_encard_fibre_le`: Eilenberg's inequality, as an upper integral.
* `hausdorffMeasure_projOrth_infinite_fibre`: the points of `A` on infinite fibres project to a
  `ℋ^m`-null set.
* `ae_finite_slice`: for a.e. `y ∈ ℝ^m` the slice `{t | J y + t v ∈ A}` is finite.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace BV

namespace FiniteFibres

variable {m : ℕ} {v : E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Covers by closed sets of small diameter almost realizing the Hausdorff measure. -/
theorem exists_closed_cover_tsum_lt (d : ℝ) {A : Set E} (hA : μH[d] A ≠ ⊤) {r ε : ℝ≥0∞}
    (hr : 0 < r) (hε : ε ≠ 0) :
    ∃ t : ℕ → Set E, A ⊆ ⋃ n, t n ∧ (∀ n, IsClosed (t n)) ∧ (∀ n, ediam (t n) ≤ r) ∧
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d < μH[d] A + ε := by
  have h1 : μH[d] A < μH[d] A + ε := ENNReal.lt_add_right hA hε
  have h2 := (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) ↦
    ⨅ (t : ℕ → Set E) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) r hr).trans_lt
    (by rwa [← Measure.hausdorffMeasure_apply])
  simp only [iInf_lt_iff] at h2
  obtain ⟨t, hcov, hdiam, hsum⟩ := h2
  refine ⟨fun n ↦ closure (t n), hcov.trans (iUnion_mono fun n ↦ subset_closure),
    fun n ↦ isClosed_closure, fun n ↦ by rw [ediam_closure]; exact hdiam n, ?_⟩
  simpa only [ediam_closure, closure_nonempty_iff] using hsum

/-- The projection of a bounded set `s` onto `v^⊥` has `ℋ^m` measure at most `2^m diam(s)^m`. -/
theorem hausdorffMeasure_projOrth_image_le (hm : m + 1 = finrank ℝ E) (hv : v ≠ 0) {s : Set E}
    (hs : ediam s ≠ ⊤) :
    μH[(m : ℝ)] (projOrth v '' s) ≤ 2 ^ m * ⨆ _ : s.Nonempty, ediam s ^ (m : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  rw [iSup_pos ⟨e, he⟩, ENNReal.rpow_natCast]
  have hb : Bornology.IsBounded s := isBounded_iff_ediam_ne_top.2 hs
  have hd : ediam s = ENNReal.ofReal (diam s) := by rw [diam, ENNReal.ofReal_toReal hs]
  rw [hd]
  have htend : Tendsto (fun ρ : ℝ ↦ 2 ^ m * ENNReal.ofReal ρ ^ m) (𝓝[>] (diam s))
      (𝓝 (2 ^ m * ENNReal.ofReal (diam s) ^ m)) := by
    refine (((ENNReal.continuous_const_mul (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).comp
      ((ENNReal.continuous_pow m).comp ENNReal.continuous_ofReal)).tendsto _).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ρ (hρ : diam s < ρ) ↦ ?_)
  refine le_trans (measure_mono ?_)
    (hausdorffMeasure_ball_inter_orthogonal_le hm hv (projOrth v e)
      (diam_nonneg.trans_lt hρ))
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, projOrth_mem v x⟩
  rw [mem_ball, dist_eq_norm, ← map_sub]
  exact (norm_projOrth_le v _).trans_lt
    (by rw [← dist_eq_norm]; exact (dist_le_diam_of_mem hb hx he).trans_lt hρ)

/-- The number of sets of the family `t` whose projection contains `y`. -/
def coverCount (v : E) (t : ℕ → Set E) (y : E) : ℝ≥0∞ :=
  ∑' n, (projOrth v '' t n).indicator (fun _ ↦ (1 : ℝ≥0∞)) y

theorem measurableSet_projOrth_image {s : Set E} (hc : IsClosed s) (hs : ediam s ≠ ⊤) :
    MeasurableSet (projOrth v '' s) :=
  ((isCompact_of_isClosed_isBounded hc (isBounded_iff_ediam_ne_top.2 hs)).image
    (projOrth v).continuous).isClosed.measurableSet

theorem measurable_coverCount {t : ℕ → Set E} (hc : ∀ n, IsClosed (t n))
    (hs : ∀ n, ediam (t n) ≠ ⊤) : Measurable (coverCount v t) :=
  Measurable.tsum fun n ↦
    measurable_const.indicator (measurableSet_projOrth_image (hc n) (hs n))

theorem lintegral_coverCount_le (hm : m + 1 = finrank ℝ E) (hv : v ≠ 0) {t : ℕ → Set E}
    (hc : ∀ n, IsClosed (t n)) (hs : ∀ n, ediam (t n) ≠ ⊤) :
    ∫⁻ y, coverCount v t y ∂μH[(m : ℝ)] ≤
      2 ^ m * ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (m : ℝ) := by
  unfold coverCount
  rw [lintegral_tsum fun n ↦ (measurable_const.indicator
    (measurableSet_projOrth_image (hc n) (hs n))).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  rw [lintegral_indicator_const (measurableSet_projOrth_image (hc n) (hs n)), one_mul]
  exact hausdorffMeasure_projOrth_image_le hm hv (hs n)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `N` points of a fibre are at mutual distance larger than `r`, and `A` is covered by sets of
diameter at most `r`, then at least `N` of the projected sets contain the base point. -/
theorem card_le_coverCount {A : Set E} {t : ℕ → Set E} (hcov : A ⊆ ⋃ n, t n) {r : ℝ≥0∞}
    (hdiam : ∀ n, ediam (t n) ≤ r) {y : E} {F : Finset E}
    (hF : ∀ a ∈ F, a ∈ A ∧ projOrth v a = y)
    (hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → r < edist a b) :
    (F.card : ℝ≥0∞) ≤ coverCount v t y := by
  have hex : ∀ a ∈ A, ∃ n, a ∈ t n := fun a ha ↦ mem_iUnion.1 (hcov ha)
  choose! idx hidx using hex
  have hinj : Set.InjOn idx F := by
    intro a ha b hb hab
    by_contra hne
    have h1 := edist_le_ediam_of_mem (hidx a (hF a ha).1) (hab ▸ hidx b (hF b hb).1)
    exact (hsep a ha b hb hne).not_ge (h1.trans (hdiam _))
  calc (F.card : ℝ≥0∞) = ((F.image idx).card : ℝ≥0∞) := by
        rw [Finset.card_image_of_injOn hinj]
    _ = ∑ n ∈ F.image idx, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ n ∈ F.image idx, (projOrth v '' t n).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hn
        rw [← (hF a ha).2, indicator_of_mem (mem_image_of_mem _ (hidx a (hF a ha).1))]
    _ ≤ coverCount v t y := sum_le_tsum _

end FiniteFibres

open FiniteFibres

/-- **Eilenberg's inequality** for the counting measure on the fibres of the projection onto a
hyperplane (Mattila, Theorem 7.7, with `s = m`, `ℋ^0 = #`): the upper integral of
`y ↦ #(A ∩ f⁻¹{y})` with respect to `ℋ^m` is at most `2^m ℋ^m(A)`. -/
theorem exists_measurable_encard_fibre_le {m : ℕ} (hm : m + 1 = finrank ℝ E) {v : E} (hv : v ≠ 0)
    (A : Set E) :
    ∃ g : E → ℝ≥0∞, Measurable g ∧ (∀ y, ((A ∩ projOrth v ⁻¹' {y}).encard : ℝ≥0∞) ≤ g y) ∧
      ∫⁻ y, g y ∂μH[(m : ℝ)] ≤ 2 ^ m * μH[(m : ℝ)] A := by
  by_cases hA : μH[(m : ℝ)] A = ⊤
  · refine ⟨fun _ ↦ ⊤, measurable_const, fun _ ↦ le_top, ?_⟩
    rw [hA, ENNReal.mul_top (pow_ne_zero _ two_ne_zero)]
    exact le_top
  set r : ℕ → ℝ≥0∞ := fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ with hr_def
  have hr0 : ∀ k, 0 < r k := fun k ↦ ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  have hrt : ∀ k, r k ≠ ⊤ := fun k ↦ ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 k.succ_ne_zero)
  have hrlim : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  choose t hAt htc htd hts using fun k ↦
    exists_closed_cover_tsum_lt (m : ℝ) hA (hr0 k) (hr0 k).ne'
  have htd' : ∀ k n, ediam (t k n) ≠ ⊤ := fun k n ↦ ne_top_of_le_ne_top (hrt k) (htd k n)
  refine ⟨fun y ↦ liminf (fun k ↦ coverCount v (t k) y) atTop,
    Measurable.liminf fun k ↦ measurable_coverCount (htc k) (htd' k), fun y ↦ ?_, ?_⟩
  · have key : ∀ N : ℕ, (N : ℕ∞) ≤ (A ∩ projOrth v ⁻¹' {y}).encard →
        (N : ℝ≥0∞) ≤ liminf (fun k ↦ coverCount v (t k) y) atTop := by
      intro N hN
      obtain ⟨s, hs, hsc⟩ := exists_subset_encard_eq hN
      have hfin : s.Finite := finite_of_encard_eq_coe hsc
      have hcard : hfin.toFinset.card = N := by
        have := hfin.encard_eq_coe_toFinset_card
        rw [hsc] at this
        exact_mod_cast this.symm
      have hev : ∀ᶠ k in atTop, ∀ a ∈ hfin.toFinset, ∀ b ∈ hfin.toFinset, a ≠ b →
          r k < edist a b := by
        rw [eventually_all_finset]
        intro a _
        rw [eventually_all_finset]
        intro b _
        by_cases hab : a = b
        · exact Eventually.of_forall fun _ h ↦ absurd hab h
        · filter_upwards [hrlim.eventually (gt_mem_nhds (edist_pos.2 hab))] with k hk _ using hk
      refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun k hk ↦ ?_)
      rw [← hcard]
      refine card_le_coverCount (hAt k) (htd k) (fun a ha ↦ ?_) hk
      have := hs (hfin.mem_toFinset.1 ha)
      exact ⟨this.1, this.2⟩
    rcases eq_or_ne (A ∩ projOrth v ⁻¹' {y}).encard ⊤ with h | h
    · rw [h, ENat.toENNReal_top, top_le_iff]
      refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge c
      exact (ENNReal.coe_le_coe.2 hN |>.trans_eq (by simp)).trans
        (key N (by rw [h]; exact le_top))
    · obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 h
      rw [← hN, ENat.toENNReal_coe]
      exact key N hN.le
  · calc ∫⁻ y, liminf (fun k ↦ coverCount v (t k) y) atTop ∂μH[(m : ℝ)]
        ≤ liminf (fun k ↦ ∫⁻ y, coverCount v (t k) y ∂μH[(m : ℝ)]) atTop :=
          lintegral_liminf_le fun k ↦ measurable_coverCount (htc k) (htd' k)
      _ ≤ liminf (fun k ↦ 2 ^ m * (μH[(m : ℝ)] A + r k)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k ↦
            (lintegral_coverCount_le hm hv (htc k) (htd' k)).trans (by gcongr; exact (hts k).le))
      _ = 2 ^ m * μH[(m : ℝ)] A := by
          refine Tendsto.liminf_eq ?_
          simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hrlim)
            (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) (a := 2 ^ m)

/-- **Finiteness of fibres** (Mattila, Lemma 18.4): if `ℋ^m(A) < ∞`, then the points of `A` whose
fibre under the projection onto `v^⊥` is infinite project to a `ℋ^m`-null set. -/
theorem hausdorffMeasure_projOrth_infinite_fibre {m : ℕ} (hm : m + 1 = finrank ℝ E) {v : E}
    (hv : v ≠ 0) {A : Set E} (hfin : μH[(m : ℝ)] A ≠ ⊤) :
    μH[(m : ℝ)] (projOrth v '' {a ∈ A | (A ∩ projOrth v ⁻¹' {projOrth v a}).Infinite}) = 0 := by
  obtain ⟨g, hg, hle, hint⟩ := exists_measurable_encard_fibre_le hm hv A
  have hne : ∫⁻ y, g y ∂μH[(m : ℝ)] ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hfin) hint
  have h0 := ae_iff.1 (ae_lt_top hg hne)
  refine measure_mono_null ?_ h0
  rintro _ ⟨a, ⟨-, ha⟩, rfl⟩
  have := hle (projOrth v a)
  rw [ha.encard_eq, ENat.toENNReal_top, top_le_iff] at this
  simp [this]

/-- **Finite slices**: if `ℋ^m(A) < ∞`, `v` is a unit vector and `J` is an isometry of `ℝ^m` into
`v^⊥`, then for a.e. `y ∈ ℝ^m` the slice `{t | J y + t v ∈ A}` is finite. -/
theorem ae_finite_slice {m : ℕ} (hm : m + 1 = finrank ℝ E) {v : E} (hv : ‖v‖ = 1)
    (J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E) (hJ : ∀ y, ⟪J y, v⟫ = 0) {A : Set E}
    (hA : μH[(m : ℝ)] A ≠ ⊤) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m), {t : ℝ | J y + t • v ∈ A}.Finite := by
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  set Z := projOrth v '' {a ∈ A | (A ∩ projOrth v ⁻¹' {projOrth v a}).Infinite}
  have hZ : μH[(m : ℝ)] Z = 0 := hausdorffMeasure_projOrth_infinite_fibre hm hv0 hA
  have hproj : ∀ (y : EuclideanSpace ℝ (Fin m)) (t : ℝ), projOrth v (J y + t • v) = J y :=
    fun y t ↦ by
      rw [projOrth_apply, inner_add_right, real_inner_comm, hJ, inner_smul_right,
        real_inner_self_eq_norm_sq, hv]
      simp
  have hsub : {y | ¬ {t : ℝ | J y + t • v ∈ A}.Finite} ⊆ J ⁻¹' Z := by
    intro y hy
    obtain ⟨t₀, ht₀⟩ := Set.Infinite.nonempty hy
    refine ⟨J y + t₀ • v, ⟨ht₀, ?_⟩, hproj y t₀⟩
    rw [hproj]
    have hinj : Function.Injective fun t : ℝ ↦ J y + t • v := fun s t h ↦
      smul_left_injective ℝ hv0 (add_left_cancel h)
    refine (Set.Infinite.image hinj.injOn hy).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨ht, hproj y t⟩
  have hJZ : μH[(m : ℝ)] (J ⁻¹' Z) = 0 := by
    rw [← J.isometry.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
    exact measure_mono_null (image_preimage_subset _ _) hZ
  have hvol : volume (J ⁻¹' Z) = 0 := by
    have h := hausdorffMeasure_apply_eq (volume : Measure (EuclideanSpace ℝ (Fin m))) (J ⁻¹' Z)
    rw [finrank_euclideanSpace_fin, hJZ] at h
    have h0 : volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ≠ ⊤ := measure_ball_lt_top.ne
    rcases mul_eq_zero.1 h.symm with h1 | h1
    · exfalso
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (pow_ne_zero _ (by norm_num))
      · exact absurd h2 (ENNReal.inv_ne_zero.2 h0)
    · exact h1
  exact measure_eq_zero_iff_ae_notMem.1 (measure_mono_null hsub hvol) |>.mono fun y hy ↦
    not_not.1 hy

end BV
