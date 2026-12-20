/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.Unrectifiable
import BV.GMT.BesicovitchFederer.Cone

/-!
# Rectifiability by Lipschitz graphs

A set is graph rectifiable if it is covered by countably many Lipschitz graphs
`{x | ⟪e, x⟫ = g (projOrth e x)}` over hyperplanes `e^⊥`. Graph rectifiable sets are countably
rectifiable. Conversely (not proved here) countably rectifiable sets are graph rectifiable up to
`ℋ^{n-1}`-null sets. The proof of the Besicovitch–Federer theorem only uses pure unrectifiability
with respect to graphs (`IsPurelyGraphUnrectifiable`), which is a weaker hypothesis.

## Main declarations

* `graphHeight`, `lipGraph`, `IsGraphRectifiable`, `IsPurelyGraphUnrectifiable`.
* `IsGraphRectifiable.isCountablyRectifiable`, `IsPurelyUnrectifiable.isPurelyGraphUnrectifiable`.
* `exists_isGraphRectifiable_isPurelyGraphUnrectifiable_diff`: decomposition of a set of finite
  measure into a graph rectifiable and a purely graph unrectifiable part.
* `exists_lipschitzWith_eq_comp`: factoring a function through a map, with a Lipschitz factor.
* `isGraphRectifiable_of_forall_notMem_cone`: Mattila 15.13 with graphs, and its corollary
  `isCountablyRectifiable_of_forall_notMem_cone`.
-/

open MeasureTheory Set Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BV

/-- The height `⟪e, x⟫ - g (projOrth e x)` of `x` above the graph of `g` over `e^⊥`. -/
def graphHeight (e : E) (g : E → ℝ) (x : E) : ℝ := ⟪e, x⟫ - g (projOrth e x)

/-- The graph `{x | ⟪e, x⟫ = g (projOrth e x)}` of `g` over `e^⊥`. -/
def lipGraph (e : E) (g : E → ℝ) : Set E := {x | graphHeight e g x = 0}

omit [FiniteDimensional ℝ E] in
/-- Reversing the orientation: the height above the graph of `-g` over `(-e)^⊥ = e^⊥` is `-h`. -/
theorem graphHeight_neg (e : E) (g : E → ℝ) :
    graphHeight (-e) (fun y ↦ -g y) = fun x ↦ -graphHeight e g x := by
  funext x
  simp only [graphHeight, projOrth_apply, inner_neg_left, norm_neg, neg_div, neg_smul, smul_neg,
    neg_neg]
  ring

omit [FiniteDimensional ℝ E] in
theorem lipGraph_neg (e : E) (g : E → ℝ) : lipGraph (-e) (fun y ↦ -g y) = lipGraph e g := by
  ext x
  simp [lipGraph, graphHeight_neg]

/-- `S` is covered by countably many Lipschitz graphs over hyperplanes. -/
def IsGraphRectifiable (S : Set E) : Prop :=
  ∃ (e : ℕ → E) (g : ℕ → E → ℝ) (L : ℕ → ℝ≥0), (∀ i, ‖e i‖ = 1) ∧
    (∀ i, LipschitzWith (L i) (g i)) ∧ S ⊆ ⋃ i, lipGraph (e i) (g i)

omit [FiniteDimensional ℝ E] in
theorem IsGraphRectifiable.mono {S T : Set E} (h : IsGraphRectifiable T) (hST : S ⊆ T) :
    IsGraphRectifiable S := by
  obtain ⟨e, g, L, h1, h2, h3⟩ := h
  exact ⟨e, g, L, h1, h2, hST.trans h3⟩

omit [FiniteDimensional ℝ E] in
/-- Countable unions of graph rectifiable sets are graph rectifiable. -/
theorem IsGraphRectifiable.iUnion {S : ℕ → Set E} (h : ∀ i, IsGraphRectifiable (S i)) :
    IsGraphRectifiable (⋃ i, S i) := by
  choose e g L h1 h2 h3 using h
  refine ⟨fun k ↦ e k.unpair.1 k.unpair.2, fun k ↦ g k.unpair.1 k.unpair.2,
    fun k ↦ L k.unpair.1 k.unpair.2, fun k ↦ h1 _ _, fun k ↦ h2 _ _, ?_⟩
  refine iUnion_subset fun i x hx ↦ ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h3 i hx)
  have key : ∀ p : ℕ × ℕ, p = (i, j) → x ∈ lipGraph (e p.1 p.2) (g p.1 p.2) := by
    rintro p rfl; exact hj
  exact mem_iUnion.2 ⟨Nat.pair i j, key _ (Nat.unpair_pair i j)⟩

omit [FiniteDimensional ℝ E] in
theorem IsGraphRectifiable.union {S T : Set E} (hS : IsGraphRectifiable S)
    (hT : IsGraphRectifiable T) : IsGraphRectifiable (S ∪ T) := by
  have := IsGraphRectifiable.iUnion (S := fun i ↦ if i = 0 then S else T)
    fun i ↦ by split_ifs <;> assumption
  refine this.mono fun x hx ↦ ?_
  rcases hx with hx | hx
  · exact mem_iUnion.2 ⟨0, by simpa using hx⟩
  · exact mem_iUnion.2 ⟨1, by simpa using hx⟩

/-- The empty set is graph rectifiable (in positive dimension). -/
theorem isGraphRectifiable_empty (hn : 0 < finrank ℝ E) : IsGraphRectifiable (∅ : Set E) := by
  have : Nontrivial E := Module.finrank_pos_iff.1 hn
  obtain ⟨e, he⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
  exact ⟨fun _ ↦ e, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ mem_sphere_zero_iff_norm.1 he,
    fun _ ↦ LipschitzWith.const 0, empty_subset _⟩

/-- Unions over a countable index set (in positive dimension, for the empty union). -/
theorem IsGraphRectifiable.biUnion (hn : 0 < finrank ℝ E) {ι : Type*} {t : Set ι}
    (ht : t.Countable) {S : ι → Set E} (h : ∀ i ∈ t, IsGraphRectifiable (S i)) :
    IsGraphRectifiable (⋃ i ∈ t, S i) := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simpa using isGraphRectifiable_empty hn
  obtain ⟨f, rfl⟩ := ht.exists_eq_range hne
  rw [biUnion_range]
  exact IsGraphRectifiable.iUnion fun k ↦ h _ (mem_range_self k)

omit [FiniteDimensional ℝ E] in
theorem isClosed_lipGraph (e : E) {g : E → ℝ} (hg : Continuous g) : IsClosed (lipGraph e g) := by
  have hc : Continuous (graphHeight e g) :=
    (continuous_const.inner continuous_id).sub (hg.comp (projOrth e).continuous)
  exact isClosed_eq hc continuous_const

/-- A graph rectifiable set is countably rectifiable: `lipGraph e g` is the image of
`w ↦ w + g w • e` on `e^⊥`. -/
theorem IsGraphRectifiable.isCountablyRectifiable {S : Set E}
    (h : IsGraphRectifiable S) : IsCountablyRectifiable S := by
  obtain ⟨e, g, L, he, hg, hS⟩ := h
  refine ⟨fun i ↦ (ℝ ∙ e i)ᗮ, fun i w ↦ (w : E) + g i w • e i, fun i ↦ 1 + L i, fun i ↦ ?_,
    fun i ↦ LipschitzWith.of_dist_le_mul fun w w' ↦ ?_,
    hS.trans (iUnion_mono fun i x hx ↦ ⟨⟨projOrth (e i) x, projOrth_mem _ x⟩, ?_⟩)⟩
  · have he0 : e i ≠ 0 := fun h0 ↦ by simpa [h0] using he i
    change finrank ℝ (ℝ ∙ e i)ᗮ + 1 = _
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e i)
    rw [finrank_span_singleton he0] at this
    omega
  · calc dist ((w : E) + g i w • e i) ((w' : E) + g i w' • e i)
        = ‖((w : E) - w') + (g i w - g i w') • e i‖ := by
          rw [dist_eq_norm, sub_smul]; congr 1; abel
      _ ≤ ‖(w : E) - w'‖ + ‖(g i w - g i w') • e i‖ := norm_add_le _ _
      _ = dist (w : E) w' + dist (g i w) (g i w') := by
          rw [norm_smul, he i, mul_one, dist_eq_norm, Real.dist_eq, Real.norm_eq_abs]
      _ ≤ dist (w : E) w' + L i * dist (w : E) w' := by
          gcongr; exact (hg i).dist_le_mul _ _
      _ = ((1 + L i : ℝ≥0) : ℝ) * dist w w' := by rw [Subtype.dist_eq]; push_cast; ring
  · have hx' : ⟪e i, x⟫ = g i (projOrth (e i) x) := sub_eq_zero.1 hx
    simp only
    rw [← hx', projOrth_apply, he i]
    simp

/-- A function `f` with `|f x - f y| ≤ L dist (P x) (P y)` on `K` factors on `K` through `P`
with an `L`-Lipschitz function (McShane extension). -/
theorem exists_lipschitzWith_eq_comp {X Y : Type*} [PseudoMetricSpace Y] {K : Set X} {f : X → ℝ}
    {P : X → Y} {L : ℝ≥0} (h : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist (P x) (P y)) :
    ∃ g : Y → ℝ, LipschitzWith L g ∧ ∀ x ∈ K, g (P x) = f x := by
  classical
  set g₀ : Y → ℝ := fun z ↦ if hz : ∃ x ∈ K, P x = z then f hz.choose else 0 with hg₀
  have hfx : ∀ x ∈ K, g₀ (P x) = f x := fun x hx ↦ by
    have hz : ∃ x' ∈ K, P x' = P x := ⟨x, hx, rfl⟩
    have := h hz.choose hz.choose_spec.1 x hx
    rw [hz.choose_spec.2, dist_self, mul_zero, dist_le_zero] at this
    rw [hg₀]
    dsimp only
    rw [dite_eq_left hz, this]
  have hL : LipschitzOnWith L g₀ (P '' K) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hfx x hx, hfx y hy]
    exact h x hx y hy
  obtain ⟨g, hg, hgeq⟩ := hL.extend_real
  exact ⟨g, hg, fun x hx ↦ (hgeq (mem_image_of_mem P hx)).symm.trans (hfx x hx)⟩

/-- Mattila 15.13 with graphs: a set without points in the cones `cone a r v s` of its points is
graph rectifiable. -/
theorem isGraphRectifiable_of_forall_notMem_cone {A : Set E} {v : E} (hv : v ≠ 0) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (h : ∀ a ∈ A, ∀ x ∈ A, x ∉ cone a r v s) :
    IsGraphRectifiable A := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set u : E := ‖v‖⁻¹ • v with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hPu : projOrth u = projOrth v := projOrth_smul (inv_ne_zero hn)
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq E
  have hpiece : ∀ k, ∃ g : E → ℝ, LipschitzWith (s.toNNReal)⁻¹ g ∧
      ∀ x ∈ A ∩ ball (c k) (r / 2), g (projOrth u x) = ⟪u, x⟫ := fun k ↦ by
    refine exists_lipschitzWith_eq_comp fun x hx y hy ↦ ?_
    have hxy : ‖x - y‖ < r := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right x y (c k), mem_ball.1 hx.2, mem_ball.1 hy.2]
    have hcone : s * ‖x - y‖ ≤ ‖projOrth v (x - y)‖ := by
      by_contra hlt
      exact h y hy.1 x hx.1 ⟨hxy, not_le.1 hlt⟩
    rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm, ← map_sub, hPu, NNReal.coe_inv,
      Real.coe_toNNReal _ hs.le]
    calc |⟪u, x - y⟫| ≤ ‖x - y‖ := by simpa [hun] using abs_real_inner_le_norm u (x - y)
      _ ≤ s⁻¹ * ‖projOrth v (x - y)‖ := by rw [le_inv_mul_iff₀ hs]; exact hcone
  choose g hg hgx using hpiece
  refine ⟨fun _ ↦ u, g, fun _ ↦ (s.toNNReal)⁻¹, fun _ ↦ hun, hg, fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hc x (r / 2) (by positivity)
  refine mem_iUnion.2 ⟨k, ?_⟩
  change ⟪u, x⟫ - g k (projOrth u x) = 0
  rw [hgx k x ⟨hx, mem_ball.2 hk⟩, sub_self]

/-- **Mattila 15.13.** A set that does not meet the cones `cone a r v s`, `a ∈ A`, is countably
rectifiable: it is covered by countably many Lipschitz graphs over `v^⊥`. -/
theorem isCountablyRectifiable_of_forall_notMem_cone {A : Set E} {v : E} (hv : v ≠ 0) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (h : ∀ a ∈ A, ∀ x ∈ A, x ∉ cone a r v s) :
    IsCountablyRectifiable A :=
  (isGraphRectifiable_of_forall_notMem_cone hv hr hs h).isCountablyRectifiable

variable [MeasurableSpace E] [BorelSpace E]

/-- `A` meets every graph rectifiable set in a `ℋ^m`-null set. -/
def IsPurelyGraphUnrectifiable (m : ℕ) (A : Set E) : Prop :=
  ∀ S, IsGraphRectifiable S → μH[(m : ℝ)] (A ∩ S) = 0

omit [FiniteDimensional ℝ E] in
theorem IsPurelyGraphUnrectifiable.mono {m : ℕ} {A B : Set E}
    (h : IsPurelyGraphUnrectifiable m B) (hAB : A ⊆ B) : IsPurelyGraphUnrectifiable m A :=
  fun S hS ↦ measure_mono_null (inter_subset_inter_left _ hAB) (h S hS)

/-- Pure unrectifiability implies pure unrectifiability with respect to Lipschitz graphs. -/
theorem IsPurelyUnrectifiable.isPurelyGraphUnrectifiable {m : ℕ} {A : Set E}
    (h : IsPurelyUnrectifiable m A) : IsPurelyGraphUnrectifiable m A :=
  fun S hS ↦ h S hS.isCountablyRectifiable

omit [FiniteDimensional ℝ E] in
/-- A graph rectifiable set is contained in a measurable graph rectifiable set, the union of
its (closed) graphs. -/
theorem IsGraphRectifiable.exists_measurableSet_superset {S : Set E}
    (h : IsGraphRectifiable S) : ∃ T, S ⊆ T ∧ IsGraphRectifiable T ∧ MeasurableSet T := by
  obtain ⟨e, g, L, h1, h2, h3⟩ := h
  exact ⟨⋃ i, lipGraph (e i) (g i), h3, ⟨e, g, L, h1, h2, subset_rfl⟩,
    MeasurableSet.iUnion fun i ↦ (isClosed_lipGraph (e i) (h2 i).continuous).measurableSet⟩

/-- **Decomposition** into a graph rectifiable and a purely graph unrectifiable part. -/
theorem exists_isGraphRectifiable_isPurelyGraphUnrectifiable_diff (hn : 0 < finrank ℝ E)
    (m : ℕ) {A : Set E} (hA : μH[(m : ℝ)] A ≠ ∞) :
    ∃ T, IsGraphRectifiable T ∧ MeasurableSet T ∧ IsPurelyGraphUnrectifiable m (A \ T) := by
  set P : Set E → Prop := fun T ↦ IsGraphRectifiable T ∧ MeasurableSet T with hP
  set s : Set ℝ≥0∞ := (fun T ↦ μH[(m : ℝ)] (A ∩ T)) '' {T | P T} with hs
  have hne : s.Nonempty :=
    ⟨_, ∅, ⟨isGraphRectifiable_empty hn, MeasurableSet.empty⟩, rfl⟩
  obtain ⟨x, -, hxlim, hxs⟩ := exists_seq_tendsto_sSup hne (OrderTop.bddAbove s)
  choose T hT hTx using hxs
  set T₀ := ⋃ k, T k with hT₀
  have hT₀P : P T₀ := ⟨IsGraphRectifiable.iUnion fun k ↦ (hT k).1,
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

end BV
