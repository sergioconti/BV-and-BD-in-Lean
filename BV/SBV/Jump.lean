/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.SBV.Cantor

/-!
# Lower semicontinuity of `ℋ^{n-1}(S_f)`

Under the hypotheses of Ambrosio's theorem, `ℋ^{n-1}(S_g) ≤ liminf ℋ^{n-1}(S_{f k})`.

## Proof

For rational `s < t` let `A_{s,t} = {g⁻ < s < t < g⁺}` and let `φ` be monotone, `0` below `s`, `1`
above `t`, Lipschitz. For compact `K ⊆ A_{s,t}` and open `U ⊇ K`, `U ⊆ Ω`,
`κ ℋ^{n-1}(K) ≤ |D(φ ∘ g)|(U) ≤ Lip(φ) C^{1/q} |U|^{1-1/q} + κ liminf ℋ^{n-1}(S_{f k} ∩ U)`; as `K`
is Lebesgue null, `ℋ^{n-1}(K) ≤ μ̂(U) := liminf ℋ^{n-1}(S_{f k} ∩ U)`. The set function `μ̂` is
superadditive on disjoint open sets; disjoint compact subsets of finitely many `A_{s,t}` have
disjoint open neighbourhoods, and `S_g = ⋃ A_{s,t}`. Since `|g| ≤ M` a.e. in `Ω`, `g` is first
replaced by `g 𝟙_{Ω ∩ {|g| ≤ M}}`, which has the same approximate discontinuity set in `Ω`.

## Main declarations

* `hausdorffMeasure_le_of_superadditive`: the covering argument.
* `hausdorffMeasure_le_liminf_of_isCompact`: `ℋ^{n-1}(K) ≤ μ̂(U)`.
* `hausdorffMeasure_inter_approxDiscSet_le_liminf`: the theorem for bounded `g`.
* `hausdorffMeasure_approxDiscSet_le_liminf`.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- `liminf u + liminf v ≤ liminf (u + v)` in `ℝ≥0∞`. -/
theorem le_liminf_add_of_ennreal (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (u + v) atTop := by
  simp only [liminf_eq_iSup_iInf_of_nat]
  exact ENNReal.iSup_add_iSup_le fun i j ↦ le_iSup_of_le (max i j) (le_iInf₂ fun k hk ↦
    add_le_add (iInf₂_le k (le_of_max_le_left hk)) (iInf₂_le k (le_of_max_le_right hk)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- Finite superadditivity of a set function on pairwise disjoint open sets. -/
theorem sum_le_of_superadditive {μ' : Set E → ℝ≥0∞}
    (hsup : ∀ U V, IsOpen U → IsOpen V → Disjoint U V → μ' U + μ' V ≤ μ' (U ∪ V))
    {U : ℕ → Set E} (hU : ∀ i, IsOpen (U i)) (N : ℕ)
    (hd : ∀ i < N, ∀ j < N, i ≠ j → Disjoint (U i) (U j)) :
    ∑ i ∈ Finset.range N, μ' (U i) ≤ μ' (⋃ i ∈ Finset.range N, U i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
    refine (add_le_add_left (ih fun i hi j hj ↦ hd i (by omega) j (by omega)) _).trans
      (hsup _ _ (isOpen_biUnion fun _ _ ↦ hU _) (hU N) ?_)
    simp only [disjoint_iUnion_left, Finset.mem_range]
    exact fun i hi ↦ hd i (by omega) N (by omega) (by omega)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- Finitely many pairwise disjoint compact subsets of an open set `O` have pairwise disjoint
`δ`-neighbourhoods inside `O`. -/
theorem exists_thickening_separated {O : Set E} (hO : IsOpen O) {K : ℕ → Set E}
    (hK : ∀ i, IsCompact (K i)) (hKO : ∀ i, K i ⊆ O)
    (hd : Pairwise fun i j ↦ Disjoint (K i) (K j)) (N : ℕ) :
    ∃ δ, 0 < δ ∧ (∀ i < N, thickening δ (K i) ⊆ O) ∧
      ∀ i < N, ∀ j < N, i ≠ j → Disjoint (thickening δ (K i)) (thickening δ (K j)) := by
  have h1 : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), thickening δ (K i) ⊆ O := fun i ↦ by
    obtain ⟨δ₀, hδ₀, h⟩ := (hK i).exists_thickening_subset_open hO (hKO i)
    filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
    exact (thickening_mono hδ.2 _).trans h
  have h2 : ∀ i j, i ≠ j → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Disjoint (thickening δ (K i)) (thickening δ (K j)) := fun i j hij ↦ by
    obtain ⟨δ₀, hδ₀, h⟩ := (hd hij).exists_thickenings (hK i) (hK j).isClosed
    filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
    exact h.mono (thickening_mono hδ.2 _) (thickening_mono hδ.2 _)
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ (∀ i ∈ Finset.range N, thickening δ (K i) ⊆ O) ∧
      ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
        Disjoint (thickening δ (K i)) (thickening δ (K j)) := by
    refine (eventually_mem_nhdsWithin.and ((Finset.eventually_all _).2 fun i _ ↦ h1 i)).and
      ((Finset.eventually_all _).2 fun i _ ↦ (Finset.eventually_all _).2 fun j _ ↦ ?_)
      |>.mono fun δ hδ ↦ ⟨hδ.1.1, hδ.1.2, hδ.2⟩
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    · exact (h2 i j hij).mono fun _ h _ ↦ h
  obtain ⟨δ, hδ, hO', hd'⟩ := h3.exists
  exact ⟨δ, hδ, fun i hi ↦ hO' i (Finset.mem_range.2 hi),
    fun i hi j hj ↦ hd' i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj)⟩

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- **Covering argument.** If `ℋ^s(K) ≤ μ'(U)` for compact `K` in one of countably many measurable
sets `A i ⊆ Ω` of finite measure and open `K ⊆ U ⊆ Ω`, and `μ'` is monotone and superadditive on
disjoint open sets, then `ℋ^s(⋃ A i) ≤ μ'(Ω)`. -/
theorem hausdorffMeasure_le_of_superadditive {s : ℝ} {O : Set E} (hO : IsOpen O)
    {A : ℕ → Set E} (hA : ∀ i, MeasurableSet (A i)) (hAO : ∀ i, A i ⊆ O)
    (hAfin : ∀ i, μH[s] (A i) ≠ ∞) {μ' : Set E → ℝ≥0∞} (hmono : ∀ U V, U ⊆ V → μ' U ≤ μ' V)
    (hsup : ∀ U V, IsOpen U → IsOpen V → Disjoint U V → μ' U + μ' V ≤ μ' (U ∪ V))
    (h : ∀ i K U, IsCompact K → K ⊆ A i → IsOpen U → K ⊆ U → U ⊆ O → μH[s] K ≤ μ' U) :
    μH[s] (⋃ i, A i) ≤ μ' O := by
  have hBm : ∀ i, MeasurableSet (disjointed A i) := MeasurableSet.disjointed hA
  rw [← iUnion_disjointed, measure_iUnion (disjoint_disjointed A) hBm]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨ε', hε'0, hε'⟩ :=
    ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have hK : ∀ i, ∃ K, K ⊆ disjointed A i ∧ IsCompact K ∧ μH[s] (disjointed A i \ K) < ε' i :=
    fun i ↦ (hBm i).exists_isCompact_sdiff_lt
      (ne_top_of_le_ne_top (hAfin i) (measure_mono (disjointed_subset A i))) (hε'0 i).ne'
  choose K hKB hKc hKε using hK
  have hKA : ∀ i, K i ⊆ A i := fun i ↦ (hKB i).trans (disjointed_subset A i)
  have hsum : ∑' i, μH[s] (K i) ≤ μ' O := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    obtain ⟨δ, hδ, hδO, hδd⟩ := exists_thickening_separated hO (fun i ↦ hKc i)
      (fun i ↦ (hKA i).trans (hAO i))
      (fun i j hij ↦ (disjoint_disjointed A hij).mono (hKB i) (hKB j)) N
    calc ∑ i ∈ Finset.range N, μH[s] (K i)
        ≤ ∑ i ∈ Finset.range N, μ' (thickening δ (K i)) := by
          refine Finset.sum_le_sum fun i hi ↦ h i _ _ (hKc i) (hKA i) isOpen_thickening
            (self_subset_thickening hδ _) (hδO i (Finset.mem_range.1 hi))
      _ ≤ μ' (⋃ i ∈ Finset.range N, thickening δ (K i)) :=
          sum_le_of_superadditive hsup (fun _ ↦ isOpen_thickening) N hδd
      _ ≤ μ' O := hmono _ _ (iUnion₂_subset fun i hi ↦ hδO i (Finset.mem_range.1 hi))
  calc ∑' i, μH[s] (disjointed A i) ≤ ∑' i, (μH[s] (K i) + ε' i) := by
        refine tsum_le_tsum fun i ↦ ?_
        calc μH[s] (disjointed A i) = μH[s] (K i ∪ (disjointed A i \ K i)) := by
              rw [union_sdiff_cancel (hKB i)]
          _ ≤ μH[s] (K i) + μH[s] (disjointed A i \ K i) := measure_union_le _ _
          _ ≤ μH[s] (K i) + ε' i := by gcongr; exact (hKε i).le
    _ = ∑' i, μH[s] (K i) + ∑' i, ε' i := tsum_add
    _ ≤ μ' O + ε := add_le_add hsum hε'.le

/-- A monotone Lipschitz ramp from `0` (below `s`) to `1` (above `t`). -/
theorem exists_ramp {s t : ℝ} (hst : s < t) :
    ∃ (φ : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L φ ∧ Monotone φ ∧ φ s = 0 ∧ φ t = 1 ∧
      ∀ a b, |φ a - φ b| ≤ 1 := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hl : LipschitzWith ⟨(t - s)⁻¹, by positivity⟩ fun y ↦ (y - s) / (t - s) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, show (a - s) / (t - s) - (b - s) / (t - s) =
      (t - s)⁻¹ * (a - b) by field_simp; ring, abs_mul, abs_of_pos (inv_pos.2 hts)]
    exact le_rfl
  have h01 : ∀ y,
      0 ≤ max 0 (min 1 ((y - s) / (t - s))) ∧ max 0 (min 1 ((y - s) / (t - s))) ≤ 1 :=
    fun y ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun y ↦ max 0 (min 1 ((y - s) / (t - s))), _, (hl.const_min 1).const_max 0,
    fun a b hab ↦ ?_, by simp, by simp [hts.ne'], fun a b ↦ ?_⟩
  · exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hts.le))
  · have := h01 a; have := h01 b
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- The truncation at `±M` is `1`-Lipschitz, has oscillation at most `2M` and does not change
values in `[-M, M]`. -/
theorem exists_clamp {M : ℝ} (hM : 0 ≤ M) :
    ∃ (φ : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L φ ∧ (∀ y, |y| ≤ M → φ y = y) ∧
      ∀ a b, |φ a - φ b| ≤ 2 * M := by
  have hM' : ∀ y, -M ≤ max (-M) (min M y) ∧ max (-M) (min M y) ≤ M :=
    fun y ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨fun y ↦ max (-M) (min M y), 1, (LipschitzWith.id.const_min M).const_max (-M),
    fun y hy ↦ ?_, fun a b ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 hy
    simp [min_eq_right h2, max_eq_right h1]
  · have := hM' a; have := hM' b
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

variable {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
  (hΩ : volume (Ω : Set E) ≠ ∞) {q : ℝ} (hq : 1 < q) {M : ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
  {f : ℕ → E → ℝ} {g : E → ℝ} (hfm : ∀ k, Measurable (f k)) (hgm : Measurable g)
  (hS : ∀ k, IsSBV Ω (f k)) (hM : ∀ k x, |f k x| ≤ M)
  (hgrad : ∀ k, ∫⁻ x in (Ω : Set E), ‖derivDensityExt Ω (f k) x‖ₑ ^ q ≤ C)
  (hjump : ∀ k, μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' approxDiscSetIn Ω (f k)) ≤ C)
  (hlim : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun k ↦ ∫⁻ x in K, ‖f k x - g x‖ₑ) atTop (𝓝 0))
include hp hΩ hq hC hfm hgm hS hM hgrad hjump hlim

omit hM in
/-- `φ ∘ g ∈ BV(Ω)` for Lipschitz `φ` of bounded oscillation (by the basic estimate). -/
theorem memBV_comp_of_tendsto {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) {c : ℝ}
    (hc : ∀ a b, |φ a - φ b| ≤ c) : MemBV Ω (φ ∘ g) := by
  refine ⟨Measure.integrableOn_of_bounded hΩ
    (hφ.continuous.measurable.comp hgm).aestronglyMeasurable (M := |φ 0| + c)
    (Eventually.of_forall fun x ↦ ?_), ?_⟩
  · rw [Real.norm_eq_abs, Function.comp_apply]
    calc |φ (g x)| = |φ 0 + (φ (g x) - φ 0)| := by ring_nf
      _ ≤ |φ 0| + |φ (g x) - φ 0| := abs_add_le _ _
      _ ≤ |φ 0| + c := by gcongr; exact hc _ _
  refine (variation_comp_le hp hfm hgm hS hlim hφ (Or.inr hΩ) hc hq hgrad
    (U := Ω) le_rfl).trans_lt ?_
  have hle : liminf (fun k ↦ μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
      (Subtype.val '' approxDiscSetIn Ω (f k) ∩ (Ω : Set E))) atTop ≤ C :=
    (liminf_le_liminf (Eventually.of_forall fun k ↦
      (measure_mono inter_subset_left).trans (hjump k))).trans_eq (liminf_const C)
  have hq0 : 0 ≤ 1 / q := by have := zero_lt_one.trans hq; positivity
  have hq1 : 0 ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one (zero_lt_one.trans hq)]; exact hq.le
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hq0 hC)) (ENNReal.rpow_lt_top_of_nonneg hq1 hΩ),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hle.trans_lt hC.lt_top)⟩

omit hM in
/-- The estimate `ℋ^{n-1}(K) ≤ μ̂(U)` for compact `K` in `{g⁻ < s < t < g⁺}`, for bounded `g`. -/
theorem hausdorffMeasure_le_liminf_of_isCompact (hgM : ∀ x, |g x| ≤ M) {s t : ℝ} (hst : s < t)
    {K U : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hKS : ∀ x ∈ K, apLiminf g x < s ∧ t < apLimsup g x) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUΩ : U ⊆ Ω) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] K ≤ liminf (fun k ↦
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' approxDiscSetIn Ω (f k) ∩ U))
      atTop := by
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨φ, L, hφ, hφm, hφs, hφt, hφc⟩ := exists_ramp hst
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
  have hgBV : MemBV Ω g := by
    obtain ⟨ψ, L', hψ, hψg, hψc⟩ := exists_clamp hM0
    have := memBV_comp_of_tendsto hp hΩ hq hC hfm hgm hS hgrad hjump hlim hψ hψc
    rwa [show ψ ∘ g = g from funext fun x ↦ hψg _ (hgM x)] at this
  have hφBV : MemBV Ω (φ ∘ g) :=
    memBV_comp_of_tendsto hp hΩ hq hC hfm hgm hS hgrad hjump hlim hφ hφc
  set κ := ENNReal.ofReal (gaussGreenConst E)
  have hκ : κ ≠ 0 := (ENNReal.ofReal_pos.2 gaussGreenConst_pos).ne'
  set μU := liminf (fun k ↦
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' approxDiscSetIn Ω (f k) ∩ U)) atTop
  have hK₀ : MeasurableSet ((Subtype.val : Ω → E) ⁻¹' K) :=
    hK.isClosed.measurableSet.preimage measurable_subtype_coe
  have h1 : κ * μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] K ≤
      totalVariation Ω (φ ∘ g) ((Subtype.val : Ω → E) ⁻¹' K) := by
    have := MemBV.le_totalVariation_comp hgm hgBV hp hφ (Or.inr hΩ) hgM hφm hφs hφt hK₀
      fun x hx ↦ hKS x hx
    rwa [image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hKΩ hx⟩, rfl⟩] at this
  have hq1 : 0 < 1 - 1 / q := by
    rw [sub_pos, div_lt_one (zero_lt_one.trans hq)]; exact hq
  have h2 : ∀ V : Opens E, K ⊆ V → (V : Set E) ⊆ U →
      κ * μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] K ≤
      L * C ^ (1 / q) * volume (V : Set E) ^ (1 - 1 / q) + κ * μU := by
    intro V hKV hVU
    have hVΩ : V ≤ Ω := hVU.trans hUΩ
    calc κ * μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] K
        ≤ totalVariation Ω (φ ∘ g) ((Subtype.val : Ω → E) ⁻¹' K) := h1
      _ ≤ totalVariation Ω (φ ∘ g) ((Subtype.val : Ω → E) ⁻¹' V) :=
          measure_mono (preimage_mono hKV)
      _ = variation V (φ ∘ g) := hφBV.totalVariation_eq_variation_of_le hVΩ
      _ ≤ _ := variation_comp_le hp hfm hgm hS hlim hφ (Or.inr hΩ) hφc hq hgrad hVΩ
      _ ≤ _ := by
          rw [mul_one]
          gcongr
          exact liminf_le_liminf (Eventually.of_forall fun k ↦
            measure_mono (inter_subset_inter_right _ hVU))
  have hgloc : LocallyIntegrable g := locallyIntegrable_iff.2 fun k hk ↦
    Measure.integrableOn_of_bounded hk.measure_lt_top.ne hgm.aestronglyMeasurable (M := M)
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hgM x)
  have hK0 : volume K = 0 := measure_mono_null (fun x hx ↦
    (mem_approxDiscSet_iff_apLiminf_lt hgm hgM).2 ((hKS x hx).1.trans (hst.trans (hKS x hx).2)))
    (volume_approxDiscSet_eq_zero hgloc)
  have h3 : ∀ n : ℕ, κ * μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] K ≤
      L * C ^ (1 / q) * ((n : ℝ≥0∞)⁻¹) ^ (1 - 1 / q) + κ * μU := by
    intro n
    obtain ⟨V, hKV, hV, hVvol⟩ := Set.exists_isOpen_lt_of_lt K (n : ℝ≥0∞)⁻¹
      (by rw [hK0]; exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    refine (h2 ⟨V ∩ U, hV.inter hU⟩ (subset_inter hKV hKU) inter_subset_right).trans ?_
    gcongr
    exact (measure_mono inter_subset_left).trans hVvol.le
  have hLC : (L : ℝ≥0∞) * C ^ (1 / q) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by have := zero_lt_one.trans hq; positivity) hC)
  have h4 : Tendsto (fun n : ℕ ↦ L * C ^ (1 / q) * ((n : ℝ≥0∞)⁻¹) ^ (1 - 1 / q) + κ * μU) atTop
      (𝓝 (κ * μU)) := by
    have h := ((ENNReal.continuous_rpow_const (y := 1 - 1 / q)).tendsto 0).comp
      ENNReal.tendsto_inv_nat_nhds_zero
    rw [ENNReal.zero_rpow_of_pos hq1] at h
    simpa using (ENNReal.Tendsto.const_mul h (Or.inr hLC)).add_const (κ * μU)
  exact (ENNReal.mul_le_mul_iff_right hκ ENNReal.ofReal_ne_top).1 (ge_of_tendsto' h4 h3)

omit hM in
/-- Lower semicontinuity of `ℋ^{n-1}(Ω ∩ S_g)` for bounded `g`. -/
theorem hausdorffMeasure_inter_approxDiscSet_le_liminf (hgM : ∀ x, |g x| ≤ M) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] ((Ω : Set E) ∩ approxDiscSet g) ≤
      liminf (fun k ↦ μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
        (Subtype.val '' approxDiscSetIn Ω (f k))) atTop := by
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set μ' : Set E → ℝ≥0∞ := fun U ↦ liminf (fun k ↦ μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
    (Subtype.val '' approxDiscSetIn Ω (f k) ∩ U)) atTop with hμ'
  set A : ℚ × ℚ → Set E := fun r ↦ (Ω : Set E) ∩
    {x | apLiminf g x < r.1 ∧ (r.1 : ℝ) < r.2 ∧ (r.2 : ℝ) < apLimsup g x} with hA
  have hAm : ∀ r, MeasurableSet (A r) := fun r ↦ by
    have h : MeasurableSet ({x | apLiminf g x < r.1} ∩
        ({_x | (r.1 : ℝ) < r.2} ∩ {x | (r.2 : ℝ) < apLimsup g x})) :=
      (measurableSet_lt (measurable_apLiminf hgm) measurable_const).inter
        ((MeasurableSet.const _).inter
          (measurableSet_lt measurable_const (measurable_apLimsup hgm)))
    exact Ω.isOpen.measurableSet.inter h
  have hunion : (Ω : Set E) ∩ approxDiscSet g = ⋃ r, A r := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, hA, mem_ofPred_eq,
      mem_approxDiscSet_iff_apLiminf_lt hgm hgM]
    constructor
    · rintro ⟨hxΩ, hx⟩
      obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hx
      obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hs2
      exact ⟨(s, t), hxΩ, hs1, ht1, ht2⟩
    · rintro ⟨r, hxΩ, h1, h2, h3⟩
      exact ⟨hxΩ, h1.trans (h2.trans h3)⟩
  have hcpt : ∀ r K U, IsCompact K → K ⊆ A r → IsOpen U → K ⊆ U → U ⊆ Ω →
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] K ≤ μ' U := by
    intro r K U hK hKA hU hKU hUΩ
    rcases lt_or_ge (r.1 : ℝ) r.2 with hst | hst
    · exact hausdorffMeasure_le_liminf_of_isCompact hp hΩ hq hC hfm hgm hS hgrad hjump hlim
        hgM hst hK (fun x hx ↦ (hKA hx).1) (fun x hx ↦ ⟨(hKA hx).2.1, (hKA hx).2.2.2⟩) hU hKU hUΩ
    · rw [show K = ∅ from eq_empty_of_forall_notMem fun x hx ↦ (not_lt.2 hst) (hKA hx).2.2.1,
        measure_empty]
      exact zero_le
  have hfin : ∀ r, μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (A r) ≠ ∞ := by
    intro r
    rcases lt_or_ge (r.1 : ℝ) r.2 with hst | hst
    · obtain ⟨φ, L, hφ, hφm, hφs, hφt, hφc⟩ := exists_ramp hst
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
      have hgBV : MemBV Ω g := by
        obtain ⟨ψ, L', hψ, hψg, hψc⟩ := exists_clamp hM0
        have := memBV_comp_of_tendsto hp hΩ hq hC hfm hgm hS hgrad hjump hlim hψ hψc
        rwa [show ψ ∘ g = g from funext fun x ↦ hψg _ (hgM x)] at this
      have hA₀ : MeasurableSet ((Subtype.val : Ω → E) ⁻¹' A r) :=
        (hAm r).preimage measurable_subtype_coe
      have h := MemBV.le_totalVariation_comp hgm hgBV hp hφ (Or.inr hΩ) hgM hφm hφs hφt hA₀
        fun x hx ↦ ⟨hx.2.1, hx.2.2.2⟩
      rw [image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hx.1⟩, rfl⟩] at h
      intro htop
      have := h.trans_lt (measure_lt_top _ _)
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 gaussGreenConst_pos).ne'] at this
      exact lt_irrefl _ this
    · rw [show A r = ∅ from eq_empty_of_forall_notMem fun x hx ↦ (not_lt.2 hst) hx.2.2.1,
        measure_empty]
      exact ENNReal.zero_ne_top
  have hmono : ∀ U V, U ⊆ V → μ' U ≤ μ' V := fun U V hUV ↦
    liminf_le_liminf (Eventually.of_forall fun k ↦ measure_mono (inter_subset_inter_right _ hUV))
  have hsup : ∀ U V, IsOpen U → IsOpen V → Disjoint U V → μ' U + μ' V ≤ μ' (U ∪ V) := by
    intro U V hU _ hUV
    refine (le_liminf_add_of_ennreal _ _).trans
      (le_of_eq (congrArg (liminf · atTop) (funext fun k ↦ ?_)))
    rw [Pi.add_apply, ← measure_inter_add_sdiff
      (Subtype.val '' approxDiscSetIn Ω (f k) ∩ (U ∪ V)) hU.measurableSet, inter_assoc,
      union_inter_cancel_left, inter_sdiff_assoc, union_sdiff_left, hUV.symm.sdiff_eq_left]
  set e := (Denumerable.eqv (ℚ × ℚ)).symm
  calc μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] ((Ω : Set E) ∩ approxDiscSet g)
      = μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (⋃ i, A (e i)) := by
        rw [hunion, e.surjective.iUnion_comp A]
    _ ≤ μ' Ω := hausdorffMeasure_le_of_superadditive Ω.isOpen (fun i ↦ hAm _)
        (fun i ↦ inter_subset_left) (fun i ↦ hfin _) hmono hsup (fun i ↦ hcpt (e i))
    _ = _ := by
        refine congrArg (liminf · atTop) (funext fun k ↦ ?_)
        exact congrArg _ (inter_eq_left.2 (Subtype.coe_image_subset _ _))

/-- **Lower semicontinuity of the measure of the jump set.** -/
theorem hausdorffMeasure_approxDiscSet_le_liminf :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' approxDiscSetIn Ω g) ≤
      liminf (fun k ↦ μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
        (Subtype.val '' approxDiscSetIn Ω (f k))) atTop := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  set T : Set E := (Ω : Set E) ∩ {x | |g x| ≤ M}
  have hTm : MeasurableSet T := Ω.isOpen.measurableSet.inter
    (measurableSet_le (continuous_abs.measurable.comp hgm) measurable_const)
  have hhm : Measurable (T.indicator g) := hgm.indicator hTm
  have hhM : ∀ x, |T.indicator g x| ≤ M := fun x ↦ by
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]; exact hx.2
    · rw [indicator_of_notMem hx, abs_zero]; exact hM0
  have hae : ∀ᵐ x ∂(volume.restrict (Ω : Set E)), T.indicator g x = g x := by
    filter_upwards [ae_abs_le_of_tendsto hgm hM hlim,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    exact indicator_of_mem (show x ∈ T from ⟨hxΩ, hx⟩) g
  have hlim' : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖f k x - T.indicator g x‖ₑ) atTop (𝓝 0) := by
    intro K hK hKΩ
    refine (hlim K hK hKΩ).congr fun k ↦ lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKΩ hae] with x hx
    rw [hx]
  have hSg : Subtype.val '' approxDiscSetIn Ω g = (Ω : Set E) ∩ approxDiscSet (T.indicator g) := by
    have h1 : (Ω : Set E).indicator g =ᵐ[volume] T.indicator g := by
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hae] with x hx
      by_cases hxΩ : x ∈ (Ω : Set E)
      · rw [indicator_of_mem hxΩ, hx hxΩ]
      · rw [indicator_of_notMem hxΩ, indicator_of_notMem (show x ∉ T from fun h ↦ hxΩ h.1)]
    rw [approxDiscSetIn, approxDiscSet_congr_ae h1, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_comm]
  rw [hSg]
  exact hausdorffMeasure_inter_approxDiscSet_le_liminf hp hΩ hq hC hfm hhm hS hgrad hjump hlim' hhM

end BV
