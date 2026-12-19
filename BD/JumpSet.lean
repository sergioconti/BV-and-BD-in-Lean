/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Density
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

* `volume_lipGraph`: Lipschitz graphs are Lebesgue null.
* `exists_linearIndependent_fin_subset`, `span_eq_top_of_subset_closure`: bases in spanning sets.
* `InBD.hausdorffMeasure_lipGraph_inter_densitySetEps_diff_jumpSet`: the part on one graph.
* `InBD.hausdorffMeasure_densitySet_diff_jumpSet`: [ACD, Proposition 3.5].
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n}

theorem isOpen_setOf_isTransversal (e : E n) (L : ℝ≥0) :
    IsOpen {ξ : E n | BV.IsTransversal e L ξ} :=
  isOpen_lt (continuous_const.mul (BV.projOrth e).continuous.norm)
    (continuous_const.inner continuous_id)

theorem isTransversal_smul {e : E n} {L : ℝ≥0} {ξ : E n} (h : BV.IsTransversal e L ξ) {c : ℝ}
    (hc : 0 < c) : BV.IsTransversal e L (c • ξ) := by
  unfold BV.IsTransversal at *
  rw [map_smul, norm_smul, inner_smul_right, Real.norm_of_nonneg hc.le]
  nlinarith

theorem IsTransversal.ne_zero {e : E n} {L : ℝ≥0} {ξ : E n} (h : BV.IsTransversal e L ξ) :
    ξ ≠ 0 := by
  rintro rfl
  simp [BV.IsTransversal] at h

/-- A spanning set contains `n` linearly independent vectors. -/
theorem exists_linearIndependent_fin_subset {D : Set (E n)}
    (hD : Submodule.span ℝ D = ⊤) : ∃ b : Fin n → E n, LinearIndependent ℝ b ∧ ∀ i, b i ∈ D := by
  obtain ⟨B, hBD, hspan, hli⟩ := exists_linearIndependent ℝ D
  let bs : Basis B ℝ (E n) := Basis.mk hli (by rw [Subtype.range_coe, hspan, hD])
  let : Fintype B := FiniteDimensional.fintypeBasisIndex bs
  have hcard : Fintype.card B = n := by
    rw [← Module.finrank_eq_card_basis bs, finrank_euclideanSpace_fin]
  let eqv := Fintype.equivFinOfCardEq hcard
  exact ⟨fun i ↦ (eqv.symm i : E n), hli.comp _ eqv.symm.injective, fun i ↦ hBD (eqv.symm i).2⟩

/-- A set whose closure contains a nonempty open set spans. -/
theorem span_eq_top_of_subset_closure {D U : Set (E n)} (hU : IsOpen U) (hne : U.Nonempty)
    (hDU : U ⊆ closure D) : Submodule.span ℝ D = ⊤ := by
  refine Submodule.eq_top_of_nonempty_interior' _ (hne.mono (interior_maximal ?_ hU))
  exact hDU.trans (closure_minimal Submodule.subset_span
    (Submodule.span ℝ D).isClosed_of_finiteDimensional)

/-- A Lipschitz graph is Lebesgue null. -/
theorem volume_lipGraph (hn : 1 ≤ n) {e : E n} (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) : volume (BV.lipGraph e g) = 0 := by
  obtain ⟨J, hJ⟩ := BV.exists_isometry_orthogonal he (m := n - 1)
    (by rw [finrank_euclideanSpace_fin]; omega)
  have htr : BV.IsTransversal e L e := by
    simp [BV.IsTransversal, BV.projOrth_self, he]
  obtain ⟨Ψ, C, -, hΨ, -, hsign, -⟩ := BV.exists_graphChart he hg he htr J hJ
    (by rw [finrank_euclideanSpace, Fintype.card_fin, finrank_euclideanSpace_fin]; omega)
  rw [← hΨ.measure_preimage (BV.isClosed_lipGraph e hg.continuous).measurableSet.nullMeasurableSet]
  refine measure_mono_null (t := univ ×ˢ {0}) (fun p hp ↦ ?_) ?_
  · have h0 : BV.graphHeight e g (Ψ p) = 0 := hp
    have h1 := hsign p
    refine ⟨mem_univ _, ?_⟩
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact absurd (h1.2.2 h) (by rw [h0]; exact lt_irrefl 0)
    · exact h
    · exact absurd (h1.1.2 h) (by rw [h0]; exact lt_irrefl 0)
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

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
  -- transversal directions: a countable dense set `D` and its normalization `Du`
  set C := {ξ : E n | BV.IsTransversal e L ξ}
  have hC : IsOpen C := isOpen_setOf_isTransversal e L
  have heC : e ∈ C := by
    simp [C, BV.IsTransversal, BV.projOrth_self, he]
  set D := C ∩ range (TopologicalSpace.denseSeq (E n))
  have hCD : C ⊆ closure D :=
    (TopologicalSpace.denseRange_denseSeq (E n)).open_subset_closure_inter hC
  set Du := (fun ξ : E n ↦ ‖ξ‖⁻¹ • ξ) '' D
  have hDuc : Du.Countable := ((countable_range _).mono inter_subset_right).image _
  have hDu : ∀ ξ ∈ Du, ‖ξ‖ = 1 ∧ BV.IsTransversal e L ξ := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have h0 : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 (IsTransversal.ne_zero hξ.1)
    refine ⟨?_, isTransversal_smul hξ.1 (by positivity)⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have hDDu : ∀ ξ ∈ D, ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ) := fun ξ hξ ↦ by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (IsTransversal.ne_zero hξ.1)), one_smul]
  have hspan : Submodule.span ℝ Du = ⊤ := by
    refine eq_top_iff.2 ((span_eq_top_of_subset_closure hC ⟨e, heC⟩ hCD).symm.le.trans ?_)
    refine Submodule.span_le.2 fun ξ hξ ↦ ?_
    rw [hDDu ξ hξ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ξ, hξ, rfl⟩)
  obtain ⟨b, hbli, hbD⟩ := exists_linearIndependent_fin_subset hspan
  have hdir := fun ξ (hξ : ξ ∈ Du) ↦
    h.sideLimit_inner hn hΩ hloc he hg (hDu ξ hξ).1 (hDu ξ hξ).2
  -- the exceptional sets
  set N₀ := ⋃ ξ ∈ Du, {x₀ ∈ Γ ∩ Ω | ¬ ∃ a b : ℝ,
      SideLimit (fun x ↦ ⟪u x, ξ⟫) Sp x₀ a ∧ SideLimit (fun x ↦ ⟪u x, ξ⟫) Sm x₀ b}
  have hN₀ : μH[(n : ℝ) - 1] N₀ = 0 := (measure_biUnion_null_iff hDuc).2 fun ξ hξ ↦ (hdir ξ hξ).1
  set N₁ := {x ∈ Γ | ¬ DifferentiableAt ℝ (BV.graphHeight e g) x}
  have hN₁ : μH[(n : ℝ) - 1] N₁ = 0 := by
    have := BV.hausdorffMeasure_lipGraph_not_differentiableAt (m := n - 1)
      (by rw [finrank_euclideanSpace_fin]; omega) he hg
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  set B := {x ∈ Γ ∩ Ω | ∃ a, SideLimit u Sp x a ∧ SideLimit u Sm x a}
  have hB : m B = 0 := by
    have h1 : ∀ᵐ x ∂m, ∀ ξ ∈ Du, x ∈ Γ → x ∈ Ω → ∀ a b : ℝ,
        SideLimit (fun x ↦ ⟪u x, ξ⟫) Sp x a → SideLimit (fun x ↦ ⟪u x, ξ⟫) Sm x b → a = b →
        quad (σ x) ξ = 0 := (ae_ball_iff hDuc).2 fun ξ hξ ↦ (hdir ξ hξ).2
    have h3 : ∀ᵐ x ∂m, ∀ i j, x ∈ Ω → σ x (i, j) = σ x (j, i) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ h.symm hΩ i j
    refine measure_mono_null ?_ (ae_iff.1 (h1.and (h.norm_eq_one.and h3)))
    intro x hx hP
    obtain ⟨⟨hxΓ, hxΩ⟩, a, ha, hb⟩ := hx
    obtain ⟨hq, hσ1, hsym⟩ := hP
    have hDu0 : ∀ ξ ∈ Du, quad (σ x) ξ = 0 := fun ξ hξ ↦
      hq ξ hξ hxΓ hxΩ _ _ (ha.inner ξ) (hb.inner ξ) rfl
    have hD0 : D ⊆ {ξ | quad (σ x) ξ = 0} := fun ξ hξ ↦ by
      have := hDu0 _ ⟨ξ, hξ, rfl⟩
      rw [mem_ofPred_eq, hDDu ξ hξ, quad_smul, this, mul_zero]
    have hC0 : ∀ ξ ∈ C, quad (σ x) ξ = 0 := fun ξ hξ ↦
      closure_minimal hD0 (isClosed_eq (continuous_quad _) continuous_const) (hCD hξ)
    have := quad_eq_zero_of_isOpen (fun i j ↦ hsym i j hxΩ) hC ⟨e, heC⟩ hC0
    rw [this, norm_zero] at hσ1
    exact zero_ne_one hσ1
  have hBA : μH[(n : ℝ) - 1] (B ∩ densitySetEps Ω u ε) = 0 := by
    have := hausdorffMeasure_le_of_subset_densitySetEps (by omega) hu
      (inter_subset_right : B ∩ densitySetEps Ω u ε ⊆ _)
    rw [measure_mono_null inter_subset_left hB, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hε
  have hnullΓ : volume (Sp ∪ Sm)ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (volume_lipGraph (by omega) he hg)
    simp only [Sp, Sm, compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
    exact le_antisymm hx.1 hx.2
  -- every other point is a jump point
  refine measure_mono_null (t := N₀ ∪ N₁ ∪ (B ∩ densitySetEps Ω u ε)) ?_
    (measure_union_null (measure_union_null hN₀ hN₁) hBA)
  rintro x ⟨⟨hxΓ, hxA⟩, hxJ⟩
  have hxΩ : x ∈ Ω := hxA.1
  by_contra hx
  simp only [mem_union, not_or] at hx
  obtain ⟨⟨hx0, hx1⟩, hxB⟩ := hx
  have hsc : ∀ ξ ∈ Du, ∃ a b : ℝ,
      SideLimit (fun x ↦ ⟪u x, ξ⟫) Sp x a ∧ SideLimit (fun x ↦ ⟪u x, ξ⟫) Sm x b := by
    intro ξ hξ
    by_contra hc
    exact hx0 (mem_biUnion hξ ⟨⟨hxΓ, hxΩ⟩, hc⟩)
  choose! ap bm hap hbm using hsc
  have hmeas : ∀ S : Set (E n), ∀ᶠ r in 𝓝[>] 0,
      AEStronglyMeasurable u (volume.restrict (ball x r ∩ S)) := fun S ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact hloc.aestronglyMeasurable.mono_measure (Measure.restrict_mono
      (inter_subset_left.trans ((ball_subset_ball hr.2.le).trans hball)) le_rfl)
  obtain ⟨ap', ha⟩ :=
    exists_sideLimit_of_linearIndependent (hmeas Sp) hbli fun i ↦ hap (b i) (hbD i)
  obtain ⟨bm', hb⟩ :=
    exists_sideLimit_of_linearIndependent (hmeas Sm) hbli fun i ↦ hbm (b i) (hbD i)
  have hd : DifferentiableAt ℝ (BV.graphHeight e g) x := by
    by_contra hd
    exact hx1 ⟨hxΓ, hd⟩
  obtain ⟨ν, hν, hflat⟩ := BV.exists_normal_of_differentiableAt he hd hxΓ
  have hmean := SideLimit.meanLimit_halfBall hν hnullΓ hflat ha hb
  by_cases hab : ap' = bm'
  · exact hxB ⟨⟨⟨hxΓ, hxΩ⟩, ap', ha, hab ▸ hb⟩, hxA⟩
  · exact hxJ ⟨hxΩ, ν, ap', bm', hν, hab, hmean.1, hmean.2⟩

/-- **[ACD, Proposition 3.5]**: `ℋ^{n-1}`-almost every point where `|Eu|` has positive upper
`(n-1)`-dimensional density is a jump point of `u`. -/
theorem InBD.hausdorffMeasure_densitySet_diff_jumpSet (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBD Ω u) : μH[(n : ℝ) - 1] (densitySet Ω u \ jumpSetL1 Ω u) = 0 := by
  rw [densitySet_eq_iUnion, iUnion_sdiff]
  refine measure_iUnion_null fun k ↦ ?_
  set ε : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹
  have hε : ε ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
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
  -- the purely unrectifiable part is null
  have hP : μH[(n : ℝ) - 1] (A \ T) = 0 := by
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

end BD
