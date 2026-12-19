/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.BesicovitchFederer.Measurability
import BV.GMT.BesicovitchFederer.MickleRado

/-!
# Mattila's Lemma 18.7 in codimension one

Let `A ⊆ E` be σ-compact with `ℋ^m(A) < ∞`, `m + 1 = dim E`, and let `w ↦ J w + e` be a chart of
directions (`dirVec`). For almost every `w ∈ W` and `ℋ^m`-almost every `a ∈ A`, either the upper
cone density of `A` at `a` in the direction `J w + e` is `0` or `∞`, or the line through `a` in
this direction meets `A \ {a}` within distance `δ` of `a`.

For fixed `a`, the proof applies the Mickle–Radó density theorem to the set function
`ψ(B) = sup_{0<r<δ} r^{-m} ℋ^m(A ∩ ⋃_{w ∈ B} {a + t (J w + e) : 0 < ‖t (J w + e)‖ < r})`
on `W`: small balls in `W` correspond to thin cones in `E` (`Directions.lean`). The order of
the quantifiers is then exchanged by Fubini's theorem, using the measurability results of
`Measurability.lean`.

## Main declarations

* `lineHits`: the set of pairs `(a, w)` such that the line through `a` with direction
  `dirVec J e w` meets `A \ {a}` within distance `δ` of `a`.
* `ae_trichotomy`: the statement for a fixed point `a`.
* `ae_ae_trichotomy`: Mattila, Lemma 18.7, for `m = n - 1`.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace BV

/-- An open subset of a locally compact second countable space is σ-compact. -/
theorem _root_.IsOpen.isSigmaCompact {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] {U : Set X} (hU : IsOpen U) : IsSigmaCompact U := by
  have := hU.locallyCompactSpace
  have h := isSigmaCompact_univ (X := U)
  rwa [Subtype.isSigmaCompact_iff, image_univ, Subtype.range_coe] at h

/-- A product of σ-compact sets is σ-compact. -/
theorem _root_.IsSigmaCompact.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) :
    IsSigmaCompact (s ×ˢ t) := by
  obtain ⟨K, hK, rfl⟩ := hs
  obtain ⟨L, hL, rfl⟩ := ht
  have : (⋃ n, K n) ×ˢ (⋃ n, L n) = ⋃ i, ⋃ j, K i ×ˢ L j := by
    ext x; simp only [mem_prod, mem_iUnion]; tauto
  rw [this]
  exact isSigmaCompact_iUnion _ fun i ↦ isSigmaCompact_iUnion _ fun j ↦
    ((hK i).prod (hL j)).isSigmaCompact

theorem _root_.IsSigmaCompact.measurableSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : IsSigmaCompact s) :
    MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n ↦ (hK n).measurableSet

variable (J : W →ₗᵢ[ℝ] E) (e : E)

/-- The pairs `(a, w)` such that the line through `a` with direction `dirVec J e w` meets
`A \ {a}` within distance `δ` of `a`. -/
def lineHits (A : Set E) (δ : ℝ) : Set (E × W) :=
  {p | ∃ t : ℝ, t ≠ 0 ∧ ‖t • dirVec J e p.2‖ < δ ∧ p.1 + t • dirVec J e p.2 ∈ A}

variable {J e}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem isSigmaCompact_lineHits {A : Set E} (hA : IsSigmaCompact A) (δ : ℝ) :
    IsSigmaCompact (lineHits J e A δ) := by
  have hd : Continuous fun q : W × ℝ ↦ q.2 • dirVec J e q.1 :=
    continuous_snd.smul ((J.continuous.comp continuous_fst).add continuous_const)
  set U : Set (W × ℝ) := {q | q.2 ≠ 0 ∧ ‖q.2 • dirVec J e q.1‖ < δ}
  have hU : IsOpen U :=
    (isOpen_ne_fun continuous_snd continuous_const).inter (isOpen_lt hd.norm continuous_const)
  have h : lineHits J e A δ =
      (fun p : E × (W × ℝ) ↦ (p.1 - p.2.2 • dirVec J e p.2.1, p.2.1)) '' (A ×ˢ U) := by
    ext ⟨a, w⟩
    constructor
    · rintro ⟨t, ht, htδ, hx⟩
      exact ⟨(a + t • dirVec J e w, (w, t)), ⟨hx, ht, htδ⟩, by simp⟩
    · rintro ⟨⟨x, w', t⟩, ⟨hx, ht, htδ⟩, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t, ht, htδ, by simpa using hx⟩
  rw [h]
  exact (hA.prod hU.isSigmaCompact).image
    ((continuous_fst.sub (hd.comp continuous_snd)).prodMk (continuous_fst.comp continuous_snd))

variable [MeasurableSpace W] [BorelSpace W]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_lineHits {A : Set E} (hA : IsSigmaCompact A) (δ : ℝ) :
    MeasurableSet (lineHits J e A δ) :=
  (isSigmaCompact_lineHits hA δ).measurableSet

/-- Points of `A` on the rays through `a` with directions `dirVec J e w`, `w ∈ B`, at distance
in `(0, r)` from `a`. -/
def raySet (J : W →ₗᵢ[ℝ] E) (e : E) (a : E) (r : ℝ) (B : Set W) : Set E :=
  ⋃ w ∈ B, {x | ∃ t : ℝ, t ≠ 0 ∧ ‖t • dirVec J e w‖ < r ∧ x = a + t • dirVec J e w}

/-- Mattila's set function `ψ` in the proof of Lemma 18.7. -/
def rayContent (m : ℕ) (J : W →ₗᵢ[ℝ] E) (e : E) (A : Set E) (a : E) (δ : ℝ) (B : Set W) :
    ℝ≥0∞ :=
  ⨆ r ∈ Ioo 0 δ, μH[(m : ℝ)] (A ∩ raySet J e a r B) / ENNReal.ofReal r ^ m

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem monotone_rayContent (m : ℕ) (A : Set E) (a : E) (δ : ℝ) :
    Monotone (rayContent m J e A a δ) := fun B B' h ↦
  iSup₂_mono fun r _ ↦ by
    gcongr
    exact biUnion_subset_biUnion_left h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem rayContent_iUnion_le (m : ℕ) (A : Set E) (a : E) (δ : ℝ) (s : ℕ → Set W) :
    rayContent m J e A a δ (⋃ i, s i) ≤ ∑' i, rayContent m J e A a δ (s i) := by
  refine iSup₂_le fun r hr ↦ ?_
  have h : A ∩ raySet J e a r (⋃ i, s i) = ⋃ i, A ∩ raySet J e a r (s i) := by
    rw [← inter_iUnion, raySet, biUnion_iUnion]
    rfl
  rw [h, div_eq_mul_inv]
  calc μH[(m : ℝ)] (⋃ i, A ∩ raySet J e a r (s i)) * (ENNReal.ofReal r ^ m)⁻¹
      ≤ (∑' i, μH[(m : ℝ)] (A ∩ raySet J e a r (s i))) * (ENNReal.ofReal r ^ m)⁻¹ := by
        gcongr; exact measure_iUnion_le _
    _ = ∑' i, μH[(m : ℝ)] (A ∩ raySet J e a r (s i)) / ENNReal.ofReal r ^ m := by
        rw [← ENNReal.tsum_mul_right]; rfl
    _ ≤ ∑' i, rayContent m J e A a δ (s i) :=
        tsum_le_tsum fun i ↦ le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 δ) ↦
          μH[(m : ℝ)] (A ∩ raySet J e a r (s i)) / ENNReal.ofReal r ^ m) r hr

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem rayContent_eq_zero (m : ℕ) (A : Set E) (a : E) (δ : ℝ) :
    rayContent m J e A a δ {w | (a, w) ∉ lineHits J e A δ} = 0 := by
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) bot_le
  have : A ∩ raySet J e a r {w | (a, w) ∉ lineHits J e A δ} = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨hxA, hx⟩ ↦ ?_
    simp only [raySet, mem_iUnion, mem_ofPred_eq] at hx
    obtain ⟨w, hw, t, ht, htr, rfl⟩ := hx
    exact hw ⟨t, ht, htr.trans hr.2, hxA⟩
  simp [this]

theorem ENNReal.div_mul_le_mul_div_mul {x ψ a b k : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ⊤)
    (hk : k ≠ 0) (hk' : k ≠ ⊤) (h : x ≤ ψ * a) : x / (a * b) ≤ k * (ψ / (k * b)) := by
  rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hk hk']
  calc x / (a * b) ≤ ψ * a / (a * b) := by gcongr
    _ = ψ / b := by rw [mul_comm ψ, ENNReal.mul_div_mul_left _ _ ha ha']

theorem ENNReal.div_div_le_div_mul {x y a b : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ⊤) (h : x ≤ y) :
    x / a / b ≤ y / (a * b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ENNReal.mul_inv (Or.inl ha) (Or.inl ha')]
  gcongr

variable (hJ : range J = ((ℝ ∙ e)ᗮ : Set E)) (he : ‖e‖ = 1)
include hJ he

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W] [BorelSpace W] in
/-- A thin cone around `ℝ (dirVec J e w)` lies in the rays with directions close to `w`. -/
theorem cone_subset_raySet {w : W} {s : ℝ} (hs : s ≤ 1 / (4 * ‖dirVec J e w‖)) (a : E) (r : ℝ) :
    cone a r (dirVec J e w) s ⊆
      raySet J e a r (ball w (4 * ‖dirVec J e w‖ * (1 + ‖dirVec J e w‖) * s)) := by
  intro x hx
  obtain ⟨w', hw', t, rfl⟩ := exists_eq_add_smul_dirVec_of_mem_cone hJ he hs hx
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at hx
    exact self_notMem_cone a r _ s hx
  have hr : ‖t • dirVec J e w'‖ < r := by simpa using hx.1
  simp only [raySet, mem_iUnion]
  exact ⟨w', by rwa [mem_ball, dist_eq_norm], t, ht, hr, rfl⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W] [BorelSpace W] in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The rays with directions close to `w` lie in a thin cone around `ℝ (dirVec J e w)`. -/
theorem raySet_subset_cone (w : W) (ρ : ℝ) (a : E) (r : ℝ) :
    raySet J e a r (ball w ρ) ⊆ cone a r (dirVec J e w) ρ := by
  intro x hx
  simp only [raySet, mem_iUnion] at hx
  obtain ⟨w', hw', t, ht, hr, rfl⟩ := hx
  rw [mem_ball, dist_eq_norm] at hw'
  exact mem_cone_of_dist_lt hJ he hw' a ht hr

variable {m : ℕ} {A : Set E} {a : E} {δ : ℝ}

omit [MeasurableSpace W] [BorelSpace W] in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem rayContent_ball_div_le_coneDensity (w : W) {ρ : ℝ} (hρ : 0 < ρ) :
    rayContent m J e A a δ (ball w ρ) / ENNReal.ofReal ρ ^ m ≤
      coneDensity m A a (dirVec J e w) δ ρ := by
  have hb : ENNReal.ofReal ρ ^ m ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hρ).ne'
  refine (ENNReal.div_le_iff hb (by simp)).2 (iSup₂_le fun r hr ↦ ?_)
  have ha : ENNReal.ofReal r ^ m ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hr.1).ne'
  refine (ENNReal.div_le_iff hb (by simp)).1 ?_
  calc μH[(m : ℝ)] (A ∩ raySet J e a r (ball w ρ)) / ENNReal.ofReal r ^ m /
        ENNReal.ofReal ρ ^ m
      ≤ μH[(m : ℝ)] (A ∩ cone a r (dirVec J e w) ρ) /
          (ENNReal.ofReal r ^ m * ENNReal.ofReal ρ ^ m) :=
        ENNReal.div_div_le_div_mul ha (by simp)
          (measure_mono (inter_subset_inter_right _ (raySet_subset_cone hJ he w ρ a r)))
    _ = μH[(m : ℝ)] (A ∩ cone a r (dirVec J e w) ρ) / ENNReal.ofReal (r * ρ) ^ m := by
        rw [ENNReal.ofReal_mul hr.1.le, mul_pow]
    _ ≤ coneDensity m A a (dirVec J e w) δ ρ :=
        le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 δ) ↦
          μH[(m : ℝ)] (A ∩ cone a r (dirVec J e w) ρ) / ENNReal.ofReal (r * ρ) ^ m) r hr

omit [MeasurableSpace W] [BorelSpace W] in
theorem coneDensity_le_rayContent_ball (w : W) {s : ℝ}
    (hs : s ≤ 1 / (4 * ‖dirVec J e w‖)) :
    coneDensity m A a (dirVec J e w) δ s ≤
      ENNReal.ofReal (4 * ‖dirVec J e w‖ * (1 + ‖dirVec J e w‖)) ^ m *
        (rayContent m J e A a δ (ball w (4 * ‖dirVec J e w‖ * (1 + ‖dirVec J e w‖) * s)) /
          ENNReal.ofReal (4 * ‖dirVec J e w‖ * (1 + ‖dirVec J e w‖) * s) ^ m) := by
  set K := 4 * ‖dirVec J e w‖ * (1 + ‖dirVec J e w‖)
  have hK : 0 < K := by positivity [dirVec_ne_zero hJ he w]
  refine iSup₂_le fun r hr ↦ ?_
  have ha : ENNReal.ofReal r ^ m ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hr.1).ne'
  rw [ENNReal.ofReal_mul hr.1.le, mul_pow, ENNReal.ofReal_mul hK.le, mul_pow]
  refine ENNReal.div_mul_le_mul_div_mul ha (by simp)
    (pow_ne_zero _ (ENNReal.ofReal_pos.2 hK).ne') (by simp) ?_
  calc μH[(m : ℝ)] (A ∩ cone a r (dirVec J e w) s)
      ≤ μH[(m : ℝ)] (A ∩ raySet J e a r (ball w (K * s))) :=
        measure_mono (inter_subset_inter_right _ (cone_subset_raySet hJ he hs a r))
    _ ≤ rayContent m J e A a δ (ball w (K * s)) * ENNReal.ofReal r ^ m :=
        (ENNReal.div_le_iff ha (by simp)).1 (le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 δ) ↦
          μH[(m : ℝ)] (A ∩ raySet J e a r (ball w (K * s))) / ENNReal.ofReal r ^ m) r hr)

omit hJ he in
theorem tendsto_const_mul_nhdsGT_zero {K : ℝ} (hK : 0 < K) :
    Tendsto (fun s : ℝ ↦ K * s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s hs ↦
    mul_pos hK hs⟩
  have : Tendsto (fun s : ℝ ↦ K * s) (𝓝 0) (𝓝 (K * 0)) := tendsto_id.const_mul K
  rw [mul_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- Mattila, Lemma 18.7 (codimension one) for a fixed point `a`: for almost every `w`, the cone
density at `a` in the direction `dirVec J e w` is `0` or `∞`, or the line through `a` in this
direction meets `A \ {a}` within distance `δ`. -/
theorem ae_trichotomy (hW : finrank ℝ W = m) (μ : Measure W) [μ.IsAddHaarMeasure]
    (hA : IsSigmaCompact A) (δ : ℝ) (a : E) :
    ∀ᵐ w ∂μ, (a, w) ∈ lineHits J e A δ ∨ upperConeDensity m A a (dirVec J e w) δ = 0 ∨
      upperConeDensity m A a (dirVec J e w) δ = ⊤ := by
  have hS : MeasurableSet {w | (a, w) ∉ lineHits J e A δ} :=
    measurable_prodMk_left (measurableSet_lineHits hA δ).compl
  have hMR := ae_limsup_eq_zero_or_top μ (rayContent m J e A a δ)
    (monotone_rayContent m A a δ) (rayContent_iUnion_le m A a δ) hS
    (rayContent_eq_zero m A a δ)
  filter_upwards [hMR] with w hw
  by_cases hQ : (a, w) ∈ lineHits J e A δ
  · exact Or.inl hQ
  right
  rw [hW] at hw
  set f : ℝ → ℝ≥0∞ := fun t ↦ rayContent m J e A a δ (ball w t) / ENNReal.ofReal t ^ m
  rcases hw hQ with h0 | htop
  · left
    set N := ‖dirVec J e w‖
    set K := 4 * N * (1 + N)
    have hN : 0 < N := norm_pos_iff.2 (dirVec_ne_zero hJ he w)
    have hK : 0 < K := by positivity
    refine le_antisymm ?_ bot_le
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), coneDensity m A a (dirVec J e w) δ s ≤
        ENNReal.ofReal K ^ m * (f ∘ fun s ↦ K * s) s := by
      have : Ioo (0 : ℝ) (1 / (4 * N)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
      filter_upwards [this] with s hs
      exact coneDensity_le_rayContent_ball hJ he w hs.2.le
    calc upperConeDensity m A a (dirVec J e w) δ
        ≤ limsup (fun s ↦ ENNReal.ofReal K ^ m * (f ∘ fun s ↦ K * s) s) (𝓝[>] 0) :=
          limsup_le_limsup hev
      _ = ENNReal.ofReal K ^ m * limsup (f ∘ fun s ↦ K * s) (𝓝[>] 0) :=
          ENNReal.limsup_const_mul_of_ne_top (by simp)
      _ ≤ ENNReal.ofReal K ^ m * limsup f (𝓝[>] 0) := by
          gcongr
          rw [limsup_comp]
          exact limsup_le_limsup_of_le (tendsto_const_mul_nhdsGT_zero hK)
      _ = 0 := by rw [h0, mul_zero]
  · right
    refine top_le_iff.1 (htop ▸ limsup_le_limsup ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact rayContent_ball_div_le_coneDensity hJ he w hρ

/-- **Mattila, Lemma 18.7** in codimension one: for almost every `w` and `ℋ^m`-almost every
`a ∈ A`, the cone density at `a` in the direction `dirVec J e w` is `0` or `∞`, or the line
through `a` in this direction meets `A \ {a}` within distance `δ`. -/
theorem ae_ae_trichotomy (hW : finrank ℝ W = m) (μ : Measure W) [μ.IsAddHaarMeasure]
    (hA : IsSigmaCompact A) (hfin : μH[(m : ℝ)] A ≠ ⊤) (δ : ℝ) :
    ∀ᵐ w ∂μ, ∀ᵐ a ∂(μH[(m : ℝ)].restrict A), (a, w) ∈ lineHits J e A δ ∨
      upperConeDensity m A a (dirVec J e w) δ = 0 ∨
      upperConeDensity m A a (dirVec J e w) δ = ⊤ := by
  have : IsFiniteMeasure ((μH[(m : ℝ)] : Measure E).restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hf := measurable_upperConeDensity hJ he hfin (W := W) δ
  have hmeas : MeasurableSet {p : E × W | (p.1, p.2) ∈ lineHits J e A δ ∨
      upperConeDensity m A p.1 (dirVec J e p.2) δ = 0 ∨
      upperConeDensity m A p.1 (dirVec J e p.2) δ = ⊤} :=
    (measurableSet_lineHits hA δ).union
      ((hf (measurableSet_singleton 0)).union (hf (measurableSet_singleton ⊤)))
  exact (Measure.ae_ae_comm hmeas).1 (Eventually.of_forall fun a ↦ ae_trichotomy hJ he hW μ hA δ a)

end BV
