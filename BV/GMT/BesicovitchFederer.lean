/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.BesicovitchFederer.Concentrated
import BV.GMT.BesicovitchFederer.FiniteFibres
import BV.GMT.BesicovitchFederer.Scattered
import BV.GMT.BesicovitchFederer.Trichotomy

/-!
# The Besicovitch–Federer projection theorem in codimension one

Let `A ⊆ E` be a measurable, purely `(n-1)`-unrectifiable set with `ℋ^{n-1}(A) < ∞`,
`n = dim E ≥ 2`. Then for almost every `v ∈ E` the orthogonal projection of `A` onto `v^⊥` is
`ℋ^{n-1}`-null (Mattila, *Geometry of sets and measures in Euclidean spaces*, Theorem 18.1 (2),
for `m = n - 1`).

The proof follows Mattila. Fix a chart of directions `w ↦ J w + e`, `δ = 1 / (i + 1)` and a
direction `v = J w + e` given by Lemma 18.7 (`ae_ae_trichotomy`). Up to an `ℋ^{n-1}`-null set,
every `a ∈ A` has, for some `i`, upper cone density `0` (these points form a null set,
`hausdorffMeasure_upperConeDensity_eq_zero`) or `∞` (their projection is null,
`hausdorffMeasure_projOrth_upperConeDensity_eq_top`); otherwise there are points of `A \ {a}`
on the line `a + ℝ v` arbitrarily close to `a`, so the fibre of `A` through `a` is infinite
(projection null, `hausdorffMeasure_projOrth_infinite_fibre`). Finally the chart is turned into
almost every `v ∈ E` by Fubini's theorem.

## Main declarations

* `hausdorffMeasure_projOrth_dirVec_eq_zero`: the statement for almost every `w` in a chart.
* `ae_hausdorffMeasure_projOrth_eq_zero`: **Besicovitch–Federer projection theorem**,
  codimension one.
* `ae_hausdorffMeasure_projOrth_eq_zero_of_graph`: the same under the weaker hypothesis
  `IsPurelyGraphUnrectifiable` (pure unrectifiability with respect to Lipschitz graphs).
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BV

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] in
theorem hausdorffMeasure_projOrth_image_eq_zero {m : ℕ} (v : E) {s : Set E}
    (hs : μH[(m : ℝ)] s = 0) : μH[(m : ℝ)] (projOrth v '' s) = 0 := by
  refine le_antisymm ?_ bot_le
  refine ((lipschitzWith_projOrth v).hausdorffMeasure_image_le (Nat.cast_nonneg m) s).trans ?_
  simp [hs]

variable {J : W →ₗᵢ[ℝ] E} {e : E} (hJ : range J = ((ℝ ∙ e)ᗮ : Set E)) (he : ‖e‖ = 1)
include hJ he

omit [MeasurableSpace E] [BorelSpace E] in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- If the line through `a` with direction `dirVec J e w` meets `A \ {a}` arbitrarily close to
`a`, then the fibre of `A` through `a` is infinite. -/
theorem infinite_fibre_of_forall_lineHits [MeasurableSpace W] {A : Set E} {a : E} {w : W}
    (h : ∀ i : ℕ, (a, w) ∈ lineHits J e A (1 / ((i : ℝ) + 1))) :
    (A ∩ projOrth (dirVec J e w) ⁻¹' {projOrth (dirVec J e w) a}).Infinite := by
  intro hfin
  set v := dirVec J e w
  have hcl : IsClosed ((A ∩ projOrth v ⁻¹' {projOrth v a}) \ {a}) :=
    (hfin.subset sdiff_subset).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl a (by simp)
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  obtain ⟨t, ht, htδ, hx⟩ := h i
  refine hball (show a + t • v ∈ ball a ε by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact htδ.trans hi) ⟨⟨hx, ?_⟩, ?_⟩
  · simp [map_add, map_smul, projOrth_self]
  · simpa [v] using smul_ne_zero ht (dirVec_ne_zero hJ he w)

variable [MeasurableSpace W] [BorelSpace W]

/-- **Besicovitch–Federer in a chart of directions.** For a σ-compact set `A`, purely
`m`-unrectifiable with respect to Lipschitz graphs, with `ℋ^m(A) < ∞`, `m + 1 = dim E`, the
projection of `A` onto the orthogonal complement of `dirVec J e w` is `ℋ^m`-null for almost every
`w`. -/
theorem hausdorffMeasure_projOrth_dirVec_eq_zero {m : ℕ} (hm : m + 1 = finrank ℝ E)
    (hW : finrank ℝ W = m) (μ : Measure W) [μ.IsAddHaarMeasure] {A : Set E}
    (hA : IsSigmaCompact A) (hfin : μH[(m : ℝ)] A ≠ ⊤) (hpu : IsPurelyGraphUnrectifiable m A) :
    ∀ᵐ w ∂μ, μH[(m : ℝ)] (projOrth (dirVec J e w) '' A) = 0 := by
  set δ : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  have hδ : ∀ i, 0 < δ i := fun i ↦ by positivity
  have h1 := ae_all_iff.2 fun i ↦ ae_ae_trichotomy hJ he hW μ hA hfin (δ i)
  filter_upwards [h1] with w hw
  set v := dirVec J e w
  have hv : v ≠ 0 := dirVec_ne_zero hJ he w
  set P : ℕ → E → Prop := fun i a ↦ (a, w) ∈ lineHits J e A (δ i) ∨
    upperConeDensity m A a v (δ i) = 0 ∨ upperConeDensity m A a v (δ i) = ⊤
  set N : ℕ → Set E := fun i ↦ {a ∈ A | ¬ P i a}
  have hN : ∀ i, μH[(m : ℝ)] (N i) = 0 := fun i ↦ by
    have := (ae_restrict_iff' hA.measurableSet).1 (hw i)
    rw [ae_iff] at this
    exact measure_mono_null (fun a ha ↦ fun h ↦ ha.2 (h ha.1)) this
  have hcover : A ⊆ (⋃ i, (N i ∪ {a ∈ A | upperConeDensity m A a v (δ i) = 0} ∪
      {a ∈ A | upperConeDensity m A a v (δ i) = ⊤})) ∪
      {a ∈ A | (A ∩ projOrth v ⁻¹' {projOrth v a}).Infinite} := by
    intro a ha
    by_cases h : ∀ i, (a, w) ∈ lineHits J e A (δ i)
    · exact Or.inr ⟨ha, infinite_fibre_of_forall_lineHits hJ he h⟩
    obtain ⟨i, hi⟩ := not_forall.1 h
    refine Or.inl (mem_iUnion.2 ⟨i, ?_⟩)
    by_cases hP : P i a
    · rcases hP with h | h | h
      · exact absurd h hi
      · exact Or.inl (Or.inr ⟨ha, h⟩)
      · exact Or.inr ⟨ha, h⟩
    · exact Or.inl (Or.inl ⟨ha, hP⟩)
  refine measure_mono_null (image_mono hcover) ?_
  rw [image_union, image_iUnion]
  refine measure_union_null (measure_iUnion_null fun i ↦ ?_)
    (hausdorffMeasure_projOrth_infinite_fibre hm hv hfin)
  rw [image_union, image_union]
  exact measure_union_null (measure_union_null
    (hausdorffMeasure_projOrth_image_eq_zero v (hN i))
    (hausdorffMeasure_projOrth_image_eq_zero v
      (hausdorffMeasure_upperConeDensity_eq_zero hm hv hpu (hδ i))))
    (hausdorffMeasure_projOrth_upperConeDensity_eq_top hm hv hfin)

end Chart

section Directions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Passing from a chart of directions to almost every `v ∈ E`, for any Haar measure `μ`. -/
theorem ae_of_ae_dirVec {m : ℕ} (hm : m + 1 = finrank ℝ E)
    {J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E} {e : E} (hJ : range J = ((ℝ ∙ e)ᗮ : Set E))
    (he : ‖e‖ = 1) (μ : Measure E) [μ.IsAddHaarMeasure] {Q : (E →L[ℝ] E) → Prop}
    (h : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), Q (projOrth (dirVec J e w))) :
    ∀ᵐ v ∂μ, Q (projOrth v) := by
  set W := EuclideanSpace ℝ (Fin m)
  have hJe : ∀ y, ⟪J y, e⟫ = 0 := fun y ↦ by rw [real_inner_comm]; exact inner_map_left hJ y
  have hdim : finrank ℝ W + 1 = finrank ℝ E := by rw [finrank_euclideanSpace_fin, hm]
  set Φ := dirEquiv J he hJe hdim
  have hΦ := measurePreserving_dirEquiv J he hJe hdim
  -- a measurable null set of bad parameters
  set T := toMeasurable (volume : Measure W) {w | ¬ Q (projOrth (dirVec J e w))}
  have hT0 : (volume : Measure W) T = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  set Z : Set (W × ℝ) := (univ ×ˢ {0}) ∪ {p | p.2 ≠ 0 ∧ p.2⁻¹ • p.1 ∈ T}
  have hZ : (volume : Measure (W × ℝ)) Z = 0 := by
    rw [Measure.volume_eq_prod]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
    · have hmeas : MeasurableSet {p : W × ℝ | p.2 ≠ 0 ∧ p.2⁻¹ • p.1 ∈ T} :=
        (measurable_snd (measurableSet_singleton 0).compl).inter
          ((measurable_snd.inv.smul measurable_fst) (measurableSet_toMeasurable _ _))
      rw [Measure.prod_apply_symm hmeas]
      refine (lintegral_congr fun t ↦ ?_).trans lintegral_zero
      by_cases ht : t = 0
      · simp [ht]
      · have : (fun y : W ↦ (y, t)) ⁻¹' {p : W × ℝ | p.2 ≠ 0 ∧ p.2⁻¹ • p.1 ∈ T} =
            (t⁻¹ • ·) ⁻¹' T := by ext y; simp [ht]
        rw [this, Measure.addHaar_preimage_smul _ (inv_ne_zero ht), hT0, mul_zero]
  have hprod : ∀ᵐ p ∂(volume : Measure (W × ℝ)), Q (projOrth (Φ p)) := by
    refine measure_mono_null (fun p hp ↦ ?_) hZ
    by_contra hpZ
    simp only [Z, mem_union, mem_prod, mem_univ, true_and, mem_singleton_iff, mem_ofPred_eq,
      not_or, not_and] at hpZ
    obtain ⟨ht, hT⟩ := hpZ
    refine hp ?_
    change Q (projOrth (Φ p))
    have hQ : Q (projOrth (dirVec J e (p.2⁻¹ • p.1))) := by
      by_contra hQ
      exact hT ht (subset_toMeasurable _ _ hQ)
    have : Φ p = p.2 • dirVec J e (p.2⁻¹ • p.1) := by
      rw [dirEquiv_apply, dirVec, map_smul, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rwa [this, projOrth_smul ht]
  have hemb : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
  have h1 : ∀ᵐ v ∂(volume : Measure E), Q (projOrth v) := by
    rw [← hΦ.map_eq]
    exact hemb.ae_map_iff.2 hprod
  exact (Measure.absolutelyContinuous_isAddHaarMeasure μ volume).ae_le h1

end Directions

section Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Besicovitch–Federer projection theorem** in codimension one, under the hypothesis of pure
unrectifiability with respect to Lipschitz graphs: if `A` is measurable with `ℋ^{n-1}(A) < ∞` and
meets every Lipschitz graph over a hyperplane in an `ℋ^{n-1}`-null set, then its orthogonal
projection onto `v^⊥` is `ℋ^{n-1}`-null for almost every `v`. -/
theorem ae_hausdorffMeasure_projOrth_eq_zero_of_graph {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) {A : Set E} (hA : MeasurableSet A)
    (hfin : μH[((finrank ℝ E - 1 : ℕ) : ℝ)] A ≠ ⊤)
    (hpu : IsPurelyGraphUnrectifiable (finrank ℝ E - 1) A) :
    ∀ᵐ v ∂(volume : Measure E), μH[((finrank ℝ E - 1 : ℕ) : ℝ)] (projOrth v '' A) = 0 := by
  set m := finrank ℝ E - 1
  have hpos : 0 < finrank ℝ E := by exact_mod_cast hp.pos
  have hm : m + 1 = finrank ℝ E := Nat.sub_add_cancel hpos
  have : Nontrivial E := Module.finrank_pos_iff.1 hpos
  obtain ⟨e, he⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
  rw [mem_sphere_zero_iff_norm] at he
  have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
  obtain ⟨J, hJ⟩ := exists_linearIsometry_range_eq hm he0
  obtain ⟨K, hKA, hK, hAK⟩ := exists_isSigmaCompact_subset hA hfin
  have hchart := hausdorffMeasure_projOrth_dirVec_eq_zero hJ he hm finrank_euclideanSpace_fin
    (volume : Measure (EuclideanSpace ℝ (Fin m))) hK
    (ne_top_of_le_ne_top hfin (measure_mono hKA)) (hpu.mono hKA)
  filter_upwards [ae_of_ae_dirVec hm hJ he volume (Q := fun P ↦ μH[(m : ℝ)] (P '' K) = 0) hchart]
    with v hv
  have hsub : A ⊆ K ∪ A \ K := fun x hx ↦ by
    by_cases h : x ∈ K
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  refine measure_mono_null (image_mono hsub) ?_
  rw [image_union]
  exact measure_union_null hv (hausdorffMeasure_projOrth_image_eq_zero v hAK)

/-- **Besicovitch–Federer projection theorem** in codimension one (Mattila, Theorem 18.1 (2)):
if `A` is measurable and purely `(n-1)`-unrectifiable with `ℋ^{n-1}(A) < ∞`, then its
orthogonal projection onto `v^⊥` is `ℋ^{n-1}`-null for almost every `v`. -/
theorem ae_hausdorffMeasure_projOrth_eq_zero {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) {A : Set E} (hA : MeasurableSet A)
    (hfin : μH[((finrank ℝ E - 1 : ℕ) : ℝ)] A ≠ ⊤)
    (hpu : IsPurelyUnrectifiable (finrank ℝ E - 1) A) :
    ∀ᵐ v ∂(volume : Measure E), μH[((finrank ℝ E - 1 : ℕ) : ℝ)] (projOrth v '' A) = 0 :=
  ae_hausdorffMeasure_projOrth_eq_zero_of_graph hp hA hfin hpu.isPurelyGraphUnrectifiable

end Volume

end BV
