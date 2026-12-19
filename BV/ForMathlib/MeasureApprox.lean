/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Order.Disjointed
import Mathlib.Topology.Separation.Hausdorff

/-!
# Elementary approximation lemmas for finite measures

Auxiliary results used to compare the total variation measure `|Df|` with the variation
`V(f, Ω)`.

## Main declarations

* `exists_pairwise_disjoint_isOpen`: finitely many pairwise disjoint compact sets in a Hausdorff
  space have pairwise disjoint open neighbourhoods.
* `exists_partition_small`: a compact set in a pseudometric space is covered by finitely many
  pairwise disjoint measurable sets of small size.
* `abs_integral_sub_measureReal_le`: if `1_K ≤ χ ≤ 1_U`, then `∫ χ dμ` is close to `μ(A)` for
  any `A ⊇ K`.
* `abs_integral_sub_sum_le`: an integral is close to a Riemann-type sum over a partition on
  whose pieces the integrand oscillates little.
-/

open MeasureTheory Set Metric Function

noncomputable section

namespace BV

section Separation

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Finitely many pairwise disjoint compact sets in a Hausdorff space have pairwise disjoint open
neighbourhoods. -/
theorem exists_pairwise_disjoint_isOpen {ι : Type*} [Finite ι] {K : ι → Set X}
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise (Disjoint on K)) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, K i ⊆ V i) ∧ Pairwise (Disjoint on V) := by
  have H : ∀ i j, i ≠ j → ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ K i ⊆ U ∧ K j ⊆ W ∧
      Disjoint U W := fun i j h ↦ SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd h)
  choose U W hU hW hKU hKW hUW using H
  refine ⟨fun i ↦ ⋂ (j) (h : i ≠ j), U i j h ∩ W j i (Ne.symm h), fun i ↦ ?_, fun i ↦ ?_,
    fun i j h ↦ ?_⟩
  · exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun h ↦
      (hU i j h).inter (hW j i (Ne.symm h))
  · exact subset_iInter fun j ↦ subset_iInter fun h ↦ subset_inter (hKU i j h) (hKW j i _)
  · refine (hUW i j h).mono ?_ ?_
    · exact (iInter_subset _ j).trans ((iInter_subset _ h).trans inter_subset_left)
    · exact (iInter_subset _ i).trans ((iInter_subset _ (Ne.symm h)).trans inter_subset_right)

end Separation

section Partition

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A compact set in a pseudometric space can be covered by finitely many pairwise disjoint
measurable sets, each contained in a ball of radius `δ` around a given point. -/
theorem exists_partition_small {K : Set X} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (A : Fin m → Set X) (y : Fin m → X), (∀ j, MeasurableSet (A j)) ∧
      Pairwise (Disjoint on A) ∧ K ⊆ ⋃ j, A j ∧ ∀ j, A j ⊆ ball (y j) δ := by
  classical
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact hK hδ
  set u := htf.toFinset
  let e := u.equivFin
  let y : Fin u.card → X := fun j ↦ (e.symm j : X)
  let B : Fin u.card → Set X := fun j ↦ ball (y j) δ
  refine ⟨u.card, disjointed B, y, fun j ↦ ?_, disjoint_disjointed B, ?_,
    fun j ↦ disjointed_le B j⟩
  · rw [disjointed_apply]
    refine measurableSet_ball.diff ?_
    rw [Finset.sup_set_eq_biUnion]
    exact Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_ball
  · rw [iUnion_disjointed]
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov hx)
    have hpu : p ∈ u := htf.mem_toFinset.2 hp
    refine mem_iUnion.2 ⟨e ⟨p, hpu⟩, ?_⟩
    simpa [B, y] using hxp

end Partition

section Integrals

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- If `1_K ≤ χ ≤ 1_U` and `K ⊆ A`, then `|∫ χ dμ - μ(A)| ≤ μ(U \ K) + μ(A \ K)`. -/
theorem abs_integral_sub_measureReal_le {χ : X → ℝ} (hχ : Integrable χ μ) {K U A : Set X}
    (hKm : MeasurableSet K) (hUm : MeasurableSet U) (hKU : K ⊆ U) (hKA : K ⊆ A)
    (hK : ∀ x, K.indicator 1 x ≤ χ x) (hU : ∀ x, χ x ≤ U.indicator 1 x) :
    |∫ x, χ x ∂μ - μ.real A| ≤ μ.real (U \ K) + μ.real (A \ K) := by
  have h1 : μ.real K ≤ ∫ x, χ x ∂μ := by
    rw [← integral_indicator_one hKm]
    exact integral_mono ((integrable_const 1).indicator hKm) hχ hK
  have h2 : ∫ x, χ x ∂μ ≤ μ.real U := by
    rw [← integral_indicator_one hUm]
    exact integral_mono hχ ((integrable_const 1).indicator hUm) hU
  have h3 : μ.real U = μ.real K + μ.real (U \ K) := by
    rw [measureReal_sdiff hKU hKm, add_sub_cancel]
  have h4 : μ.real A ≤ μ.real K + μ.real (A \ K) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le K (A \ K))
    rw [union_sdiff_self]
    exact subset_union_right
  have h5 : μ.real K ≤ μ.real A := measureReal_mono hKA
  have h6 : 0 ≤ μ.real (U \ K) := measureReal_nonneg
  have h7 : 0 ≤ μ.real (A \ K) := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

/-- **Riemann-type sums.** Let `A j` be finitely many pairwise disjoint measurable sets, such that
`φ` vanishes outside their union and `|φ - c j| ≤ ε` on `A j`. Then
`|∫ φ dμ - ∑ j, c j μ(A j)| ≤ ε μ(X)`. -/
theorem abs_integral_sub_sum_le {ι : Type*} [Fintype ι] {φ : X → ℝ} (hφ : Integrable φ μ)
    {A : ι → Set X} (hAm : ∀ j, MeasurableSet (A j)) (hAd : Pairwise (Disjoint on A))
    {c : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h0 : ∀ x ∉ ⋃ j, A j, φ x = 0)
    (hc : ∀ j, ∀ x ∈ A j, |φ x - c j| ≤ ε) :
    |∫ x, φ x ∂μ - ∑ j, c j * μ.real (A j)| ≤ ε * μ.real univ := by
  have hU : ∫ x, φ x ∂μ = ∑ j, ∫ x in A j, φ x ∂μ := by
    rw [← integral_iUnion_fintype hAm hAd fun _ ↦ hφ.integrableOn,
      setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have hj (j : ι) : |∫ x in A j, φ x ∂μ - c j * μ.real (A j)| ≤ ε * μ.real (A j) := by
    rw [← Real.norm_eq_abs, mul_comm, ← smul_eq_mul, ← setIntegral_const (c j),
      ← integral_sub hφ.integrableOn
      (integrableOn_const (measure_ne_top _ _))]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hc j x hx
  have hsum : ∑ j, μ.real (A j) ≤ μ.real univ := by
    rw [← measureReal_iUnion_fintype hAd hAm]
    exact measureReal_mono (subset_univ _)
  rw [hU, ← Finset.sum_sub_distrib]
  calc |∑ j, (∫ x in A j, φ x ∂μ - c j * μ.real (A j))|
      ≤ ∑ j, |∫ x in A j, φ x ∂μ - c j * μ.real (A j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ε * μ.real (A j) := Finset.sum_le_sum fun j _ ↦ hj j
    _ = ε * ∑ j, μ.real (A j) := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * μ.real univ := mul_le_mul_of_nonneg_left hsum hε

end Integrals

end BV
