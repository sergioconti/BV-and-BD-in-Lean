/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Jump.Density
import BD.Trace
import BV.GMT.BesicovitchFederer

/-!
# `ℋ^{n-1}`-almost every point of positive `(n-1)`-density of `|Eu|` is a jump point

[ACD, Proposition 3.5]: for `u ∈ BD(Ω)`, `ℋ^{n-1}(Θ_u \ J_u) = 0`, where
`Θ_u = {x : limsup_{r ↓ 0} |Eu|(B_r(x)) / r^{n-1} > 0}`.

## Proof

Fix `ε > 0`; `ℋ^{n-1}(Θ^ε_u) ≤ C |Eu|(Ω) / ε < ∞`. Split `Θ^ε_u` into a part covered by countably
many Lipschitz graphs and a purely graph unrectifiable part `P`. By Besicovitch–Federer the
projections of `P` are null in almost every direction, so `|Eu|(P) = 0` and `ℋ^{n-1}(P) = 0`.
On a Lipschitz graph `Γ`, `u` has one-sided limits `a^±` along `n` independent transversal
directions at `ℋ^{n-1}`-a.e. point, hence limits on half balls at the points where `Γ` is
differentiable. Where `a⁺ = a⁻`, `⟨σ ξ, ξ⟩ = 0` for a dense set of transversal `ξ`, so `σ = 0`;
this set is `|Eu|`-null, hence `ℋ^{n-1}`-null on `Θ^ε_u`.

## Main declarations

* `InBD.hausdorffMeasure_lipGraph_inter_densitySetEps_diff_jumpSet`: the part on one graph.
* `InBD.exists_isGraphRectifiable_densitySetEps`: `Θ^ε_u` is covered by Lipschitz graphs up to
  an `ℋ^{n-1}`-null set.
* `InBD.hausdorffMeasure_densitySet_diff_jumpSet`: [ACD, Proposition 3.5].
* `InBDloc.hausdorffMeasure_densitySet_diff_jumpSet`: the same for `u ∈ BD_loc(Ω)`.
* `InBDloc.exists_lipGraph_cover_densitySet`, `InBDloc.exists_isGraphRectifiable_densitySet`,
  `InBDloc.exists_isCountablyRectifiable_densitySet`: `Θ_u` is countably `(n-1)`-rectifiable.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n}

/-- On a Lipschitz graph, `ℋ^{n-1}`-a.e. point of `Θ^ε_u` is a jump point. -/
theorem InBD.hausdorffMeasure_lipGraph_inter_densitySetEps_diff_jumpSet (hn : 2 ≤ n)
    (hΩ : IsOpen Ω) (hu : InBD Ω u) {ε : ℝ≥0∞} (hε : ε ≠ 0) {e : E n} (he : ‖e‖ = 1)
    {g : E n → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    μH[(n : ℝ) - 1] ((BV.lipGraph e g ∩ densitySetEps Ω u ε) \ jumpSetL1 Ω u) = 0 := by
  obtain ⟨σ, h⟩ := hu.inBDloc.exists_density hΩ
  have hloc : LocallyIntegrableOn u Ω := hu.inBDloc.1
  set m := strainMeasure Ω u
  set Γ := BV.lipGraph e g
  set Sp : Set (E n) := {x | 0 < BV.graphHeight e g x}
  set Sm : Set (E n) := {x | BV.graphHeight e g x < 0}
  obtain ⟨D, hDc, hD, -, hpol⟩ := exists_transversal_directions (n := n) he L
  have hdir := fun ξ (hξ : ξ ∈ D) ↦
    h.sideLimit_inner hn hΩ hloc he hg (hD ξ hξ).1 (hD ξ hξ).2
  -- the points of `Γ` without traces or without a tangent plane
  set N₀ := {x | ¬ (x ∈ Γ → x ∈ Ω →
      SideLimit u Sp x (sideTrace u Sp x) ∧ SideLimit u Sm x (sideTrace u Sm x) ∧
      MeanLimit u (halfBall x (BV.graphNormal e g x)) (sideTrace u Sp x) ∧
      MeanLimit u (halfBall x (-BV.graphNormal e g x)) (sideTrace u Sm x))}
  have hN₀ : μH[(n : ℝ) - 1] N₀ = 0 := ae_iff.1 (h.ae_sideLimit_sideTrace hn hΩ hloc he hg)
  set N₁ := {x ∈ Γ | ¬ DifferentiableAt ℝ (BV.graphHeight e g) x}
  have hN₁ : μH[(n : ℝ) - 1] N₁ = 0 := by
    have := BV.hausdorffMeasure_lipGraph_not_differentiableAt (m := n - 1)
      (by rw [finrank_euclideanSpace_fin]; omega) he hg
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  -- where the two traces agree, `σ = 0`: an `|Eu|`-null set
  set B := {x ∈ Γ ∩ Ω | ∃ a, SideLimit u Sp x a ∧ SideLimit u Sm x a}
  have hB : m B = 0 := by
    have h1 : ∀ᵐ x ∂m, ∀ ξ ∈ D, x ∈ Γ → x ∈ Ω → ∀ a b : ℝ,
        SideLimit (fun x ↦ ⟪u x, ξ⟫) Sp x a → SideLimit (fun x ↦ ⟪u x, ξ⟫) Sm x b → a = b →
        quad (σ x) ξ = 0 := (ae_ball_iff hDc).2 fun ξ hξ ↦ (hdir ξ hξ).2
    have h3 : ∀ᵐ x ∂m, ∀ i j, x ∈ Ω → σ x (i, j) = σ x (j, i) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ h.symm hΩ i j
    refine measure_mono_null ?_ (ae_iff.1 (h1.and (h.norm_eq_one.and h3)))
    intro x hx hP
    obtain ⟨⟨hxΓ, hxΩ⟩, a, ha, hb⟩ := hx
    obtain ⟨hq, hσ1, hsym⟩ := hP
    have := hpol (σ x) (fun i j ↦ hsym i j hxΩ) fun ξ hξ ↦
      hq ξ hξ hxΓ hxΩ _ _ (ha.inner ξ) (hb.inner ξ) rfl
    rw [this, norm_zero] at hσ1
    exact zero_ne_one hσ1
  have hBA : μH[(n : ℝ) - 1] (B ∩ densitySetEps Ω u ε) = 0 := by
    have := hausdorffMeasure_le_of_subset_densitySetEps (by omega) hu
      (inter_subset_right : B ∩ densitySetEps Ω u ε ⊆ _)
    rw [measure_mono_null inter_subset_left hB, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hε
  -- every other point is a jump point
  refine measure_mono_null (t := N₀ ∪ N₁ ∪ (B ∩ densitySetEps Ω u ε)) ?_
    (measure_union_null (measure_union_null hN₀ hN₁) hBA)
  rintro x ⟨⟨hxΓ, hxA⟩, hxJ⟩
  have hxΩ : x ∈ Ω := hxA.1
  by_contra hx
  simp only [mem_union, not_or] at hx
  obtain ⟨⟨hx0, hx1⟩, hxB⟩ := hx
  simp only [N₀, mem_ofPred_eq, not_not] at hx0
  obtain ⟨ha, hb, hmp, hmm⟩ := hx0 hxΓ hxΩ
  have hd : DifferentiableAt ℝ (BV.graphHeight e g) x := by
    by_contra hd
    exact hx1 ⟨hxΓ, hd⟩
  by_cases hab : sideTrace u Sp x = sideTrace u Sm x
  · exact hxB ⟨⟨⟨hxΓ, hxΩ⟩, _, ha, hab ▸ hb⟩, hxA⟩
  · exact hxJ ⟨hxΩ, _, _, _, BV.norm_graphNormal he hd, hab, hmp, hmm⟩

/-- **`Θ^ε_u` is covered by Lipschitz graphs**, up to an `ℋ^{n-1}`-null set: the purely graph
unrectifiable part has null projections in almost every direction (Besicovitch–Federer), so it is
`|Eu|`-null, hence `ℋ^{n-1}`-null. -/
theorem InBD.exists_isGraphRectifiable_densitySetEps (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBD Ω u) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ T, BV.IsGraphRectifiable T ∧ μH[(n : ℝ) - 1] (densitySetEps Ω u ε \ T) = 0 := by
  set A := densitySetEps Ω u ε
  have hrank : finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hk : ((finrank ℝ (E n) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [hrank, Nat.cast_sub (by omega), Nat.cast_one]
  have hle : ∀ Z ⊆ A, ε * μH[(n : ℝ) - 1] Z ≤ 8 ^ (n - 1) * strainMeasure Ω u Z :=
    fun Z hZ ↦ hausdorffMeasure_le_of_subset_densitySetEps (by omega) hu hZ
  have hnull : ∀ Z ⊆ A, strainMeasure Ω u Z = 0 → μH[(n : ℝ) - 1] Z = 0 := by
    intro Z hZ h0
    have := hle Z hZ
    rw [h0, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hε
  have hfin : μH[(n : ℝ) - 1] A ≠ ⊤ := by
    intro htop
    have h := hle A subset_rfl
    rw [htop, ENNReal.mul_top hε, top_le_iff] at h
    exact ENNReal.mul_ne_top (by simp) ((measure_mono (subset_univ _)).trans_lt hu.2.2).ne h
  rw [← hk] at hfin
  have hpos : 0 < finrank ℝ (E n) := by omega
  obtain ⟨T, hT, -, hpu⟩ :=
    BV.exists_isGraphRectifiable_isPurelyGraphUnrectifiable_diff hpos _ hfin
  refine ⟨T, hT, ?_⟩
  apply hnull _ sdiff_subset
  set μ : Measure (E n) := μH[((finrank ℝ (E n) - 1 : ℕ) : ℝ)]
  set P' := toMeasurable μ (A \ T)
  have hPfin : μ (A \ T) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  have hP'fin : μ P' ≠ ⊤ := by rwa [measure_toMeasurable]
  have hP'pu : BV.IsPurelyGraphUnrectifiable (finrank ℝ (E n) - 1) P' := by
    intro S hS
    obtain ⟨S', hSS', hS'g, hS'm⟩ := hS.exists_measurableSet_superset
    refine measure_mono_null (inter_subset_inter_right _ hSS') ?_
    rw [Measure.measure_toMeasurable_inter_of_cover hS'm (v := fun _ ↦ univ)
      (fun _ _ ↦ mem_iUnion.2 ⟨0, mem_univ _⟩) (fun _ ↦ by rw [inter_univ]; exact hPfin)]
    exact hpu S' hS'g
  have hp := NNReal.HolderConjugate.conjExponent (p := (finrank ℝ (E n) : ℝ≥0))
    (by rw [hrank]; exact_mod_cast (by omega : 1 < n))
  have hBF := BV.ae_hausdorffMeasure_projOrth_eq_zero_of_graph hp
    (measurableSet_toMeasurable _ _) hP'fin hP'pu
  refine measure_mono_null (subset_toMeasurable μ _) ?_
  exact hu.inBDloc.strainMeasure_eq_zero_of_projection hn hΩ (measurableSet_toMeasurable _ _)
    (Measure.dense_of_ae hBF) fun ξ hξ ↦ by rw [← hk]; exact hξ

/-- **[ACD, Proposition 3.5]**: `ℋ^{n-1}`-almost every point where `|Eu|` has positive upper
`(n-1)`-dimensional density is a jump point of `u`. -/
theorem InBD.hausdorffMeasure_densitySet_diff_jumpSet (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBD Ω u) : μH[(n : ℝ) - 1] (densitySet Ω u \ jumpSetL1 Ω u) = 0 := by
  rw [densitySet_eq_iUnion, iUnion_sdiff]
  refine measure_iUnion_null fun k ↦ ?_
  set ε : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹
  have hε : ε ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
  set A := densitySetEps Ω u ε
  obtain ⟨T, hT, hP⟩ := hu.exists_isGraphRectifiable_densitySetEps hn hΩ hε
  -- the part on Lipschitz graphs
  have hG : μH[(n : ℝ) - 1] ((A ∩ T) \ jumpSetL1 Ω u) = 0 := by
    obtain ⟨e, g, L, he, hg, hcov⟩ := hT
    refine measure_mono_null ?_ (measure_iUnion_null fun i ↦
      hu.hausdorffMeasure_lipGraph_inter_densitySetEps_diff_jumpSet hn hΩ hε (he i) (hg i))
    rintro x ⟨⟨hxA, hxT⟩, hxJ⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hxT)
    exact mem_iUnion.2 ⟨i, ⟨hi, hxA⟩, hxJ⟩
  refine measure_mono_null (fun x ⟨hxA, hxJ⟩ ↦ ?_) (measure_union_null hG hP)
  by_cases hxT : x ∈ T
  · exact Or.inl ⟨⟨hxA, hxT⟩, hxJ⟩
  · exact Or.inr ⟨hxA, hxT⟩

/-- **`Θ_u` is covered by Lipschitz graphs**, up to an `ℋ^{n-1}`-null set, for `u ∈ BD(Ω)`. -/
theorem InBD.exists_isGraphRectifiable_densitySet (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBD Ω u) :
    ∃ T, BV.IsGraphRectifiable T ∧ μH[(n : ℝ) - 1] (densitySet Ω u \ T) = 0 := by
  have hε : ∀ k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := fun k ↦ ENNReal.inv_ne_zero.2 (by simp)
  choose T hT hnull using fun k : ℕ ↦ hu.exists_isGraphRectifiable_densitySetEps hn hΩ (hε k)
  refine ⟨⋃ k, T k, BV.IsGraphRectifiable.iUnion hT, ?_⟩
  rw [densitySet_eq_iUnion, iUnion_sdiff]
  exact measure_iUnion_null fun k ↦
    measure_mono_null (sdiff_subset_sdiff_right (subset_iUnion T k)) (hnull k)

/-- Reduction from `BD_loc(Ω)` to `BD` on countably many balls, for statements of the form
`ℋ^{n-1}(Θ_u ∖ T) = 0` that improve when `T` grows. -/
theorem InBDloc.hausdorffMeasure_densitySet_diff_of_ball (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    (T : Set (E n) → Set (E n)) (hT : ∀ z r, closedBall z r ⊆ Ω → T (ball z r) ⊆ T Ω)
    (h : ∀ z r, closedBall z r ⊆ Ω → μH[(n : ℝ) - 1] (densitySet (ball z r) u \ T (ball z r)) = 0) :
    μH[(n : ℝ) - 1] (densitySet Ω u \ T Ω) = 0 := by
  obtain ⟨t, r, htc, ht, hcov⟩ := exists_countable_balls hΩ
  have sub : densitySet Ω u \ T Ω ⊆
      ⋃ y ∈ t, densitySet (ball y (r y)) u \ T (ball y (r y)) := by
    rintro x ⟨hx, hxT⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx.1)
    exact mem_iUnion₂.mpr ⟨y, hy, hu.densitySet_inter_subset hΩ isOpen_ball
      (ball_subset_closedBall.trans (ht y hy).2) ⟨hx, hxy⟩, fun h ↦ hxT (hT _ _ (ht y hy).2 h)⟩
  exact measure_mono_null sub ((measure_biUnion_null_iff htc).mpr fun y hy ↦ h _ _ (ht y hy).2)

/-- **[ACD, Proposition 3.5] for `BD_loc(Ω)`**: `ℋ^{n-1}(Θ_u ∖ J_u) = 0`. -/
theorem InBDloc.hausdorffMeasure_densitySet_diff_jumpSet (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) : μH[(n : ℝ) - 1] (densitySet Ω u \ jumpSetL1 Ω u) = 0 :=
  hu.hausdorffMeasure_densitySet_diff_of_ball hΩ (fun B ↦ jumpSetL1 B u)
    (fun _ _ h _ hx ↦ ⟨ball_subset_closedBall.trans h hx.1, hx.2⟩)
    fun _ _ h ↦ (hu.inBD_ball hΩ h).hausdorffMeasure_densitySet_diff_jumpSet hn isOpen_ball

/-- **`Θ_u` is covered by countably many Lipschitz graphs**, up to an `ℋ^{n-1}`-null set, for
`u ∈ BD_loc(Ω)`. -/
theorem InBDloc.exists_isGraphRectifiable_densitySet (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) :
    ∃ T, BV.IsGraphRectifiable T ∧ μH[(n : ℝ) - 1] (densitySet Ω u \ T) = 0 := by
  obtain ⟨t, r, htc, ht, hcov⟩ := exists_countable_balls hΩ
  choose! T hT hnull using fun y (hy : y ∈ t) ↦
    (hu.inBD_ball hΩ (ht y hy).2).exists_isGraphRectifiable_densitySet hn isOpen_ball
  refine ⟨⋃ y ∈ t, T y, BV.IsGraphRectifiable.biUnion (by simp; omega) htc hT, ?_⟩
  have sub : densitySet Ω u \ ⋃ y ∈ t, T y ⊆ ⋃ y ∈ t, densitySet (ball y (r y)) u \ T y := by
    rintro x ⟨hx, hxT⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx.1)
    exact mem_iUnion₂.mpr ⟨y, hy, hu.densitySet_inter_subset hΩ isOpen_ball
      (ball_subset_closedBall.trans (ht y hy).2) ⟨hx, hxy⟩, fun h ↦ hxT (mem_iUnion₂.2 ⟨y, hy, h⟩)⟩
  exact measure_mono_null sub ((measure_biUnion_null_iff htc).mpr hnull)

/-- **W1, explicit form**: countably many Lipschitz graphs `lipGraph (e i) (g i)` cover `Θ_u` up to
an `ℋ^{n-1}`-null set. -/
theorem InBDloc.exists_lipGraph_cover_densitySet (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) :
    ∃ (e : ℕ → E n) (g : ℕ → E n → ℝ) (L : ℕ → ℝ≥0), (∀ i, ‖e i‖ = 1) ∧
      (∀ i, LipschitzWith (L i) (g i)) ∧
      μH[(n : ℝ) - 1] (densitySet Ω u \ ⋃ i, BV.lipGraph (e i) (g i)) = 0 := by
  obtain ⟨T, ⟨e, g, L, he, hg, hT⟩, h0⟩ := hu.exists_isGraphRectifiable_densitySet hn hΩ
  exact ⟨e, g, L, he, hg, measure_mono_null (sdiff_subset_sdiff_right hT) h0⟩

/-- **`Θ_u` is countably `(n-1)`-rectifiable**, up to an `ℋ^{n-1}`-null set. -/
theorem InBDloc.exists_isCountablyRectifiable_densitySet (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) :
    ∃ R, BV.IsCountablyRectifiable R ∧ μH[(n : ℝ) - 1] (densitySet Ω u \ R) = 0 := by
  obtain ⟨T, hT, h0⟩ := hu.exists_isGraphRectifiable_densitySet hn hΩ
  exact ⟨T, hT.isCountablyRectifiable, h0⟩

end BD
