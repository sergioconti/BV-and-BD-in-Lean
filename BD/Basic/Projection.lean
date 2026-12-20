/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.NullSets
import BV.GMT.BesicovitchFederer.Cone

/-!
# `|Eu|` vanishes on sets with null projections

If the orthogonal projections of a measurable set `P` onto `ξ^⊥` are `ℋ^{n-1}`-null for all `ξ` in
a dense set, then `|Eu|(P) = 0` ([ACD, Remark 3.3]). The proof is the one of
`BD/Basic/NullSets.lean`: the cylinder `K + ℝ ξ` over a compact `K ⊆ P` is Lebesgue null, so
`⟨σ ξ, ξ⟩ = 0` on `K`.

## Main declarations

* `exists_cylinder_of_projection`: the cylinder of `exists_cylinder` for a compact set with null
  projection onto `ξ^⊥`.
* `IsStrain.quad_eq_zero_of_cylinder`, `IsStrain.quad_eq_zero_of_projection`: `⟨σ ξ, ξ⟩ = 0` on
  such cylinders and sets.
* `continuous_quad`, `quad_add_add_quad_sub`, `quad_smul`: properties of `quad`.
* `quad_eq_zero_of_isOpen`: a symmetric matrix whose quadratic form vanishes on a nonempty open
  set is zero.
* `InBDloc.strainMeasure_eq_zero_of_projection`.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-! ## Cylinders over sets with null projection -/

/-- The cylinder of `exists_cylinder` for a compact set whose projection onto `ξ^⊥` is
`ℋ^{n-1}`-null. -/
theorem exists_cylinder_of_projection (hn : 2 ≤ n) {K : Set (E n)} (hK : IsCompact K) {ξ : E n}
    (hξ : ξ ≠ 0) (h0 : μH[(n : ℝ) - 1] (BV.projOrth ξ '' K) = 0) :
    ∃ (F : Set (E n)) (η : ℕ → E n → ℝ), IsClosed F ∧ K ⊆ F ∧ volume F = 0 ∧
      (∀ k, ContDiff ℝ ∞ (η k)) ∧ (∀ k x, |η k x| ≤ 1) ∧ (∀ k x, fderiv ℝ (η k) x ξ = 0) ∧
      ∀ x, Tendsto (fun k ↦ η k x) atTop (𝓝 (F.indicator 1 x)) := by
  obtain ⟨F, η, hF, hKF, hF0, hη, hη1, hηξ, hlim⟩ :=
    exists_cylinder hn (hK.image (BV.projOrth ξ).continuous) h0 hξ
  -- `η k` is constant along `ξ`
  have hconst : ∀ k x (t : ℝ), η k (x + t • ξ) = η k x := fun k x t ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • ξ) ξ s := fun s ↦ by
      simpa using ((hasDerivAt_id s).smul_const ξ).const_add x
    have hdη : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ η k (x + s • ξ)) 0 s := fun s ↦ by
      have := ((hη k).differentiable (by simp) (x + s • ξ)).hasFDerivAt.comp_hasDerivAt s (hd s)
      rwa [hηξ] at this
    simpa using is_const_of_deriv_eq_zero (fun s ↦ (hdη s).differentiableAt)
      (fun s ↦ (hdη s).deriv) t 0
  -- hence `F` is invariant under translations along `ξ`
  have hF' : ∀ x (t : ℝ), x + t • ξ ∈ F → x ∈ F := fun x t hx ↦ by
    have e : F.indicator (1 : E n → ℝ) (x + t • ξ) = F.indicator 1 x :=
      tendsto_nhds_unique (hlim _) ((hlim x).congr fun k ↦ (hconst k x t).symm)
    by_contra hxF
    rw [indicator_of_mem hx, indicator_of_notMem hxF] at e
    simp at e
  refine ⟨F, η, hF, fun x hx ↦ hF' x (-(⟪ξ, x⟫ / ‖ξ‖ ^ 2)) (hKF ?_), hF0, hη, hη1, hηξ, hlim⟩
  rw [neg_smul, ← sub_eq_add_neg, ← BV.projOrth_apply]
  exact mem_image_of_mem _ hx

/-- `⟨σ ξ, ξ⟩ = 0` on a closed Lebesgue null set `F` whose indicator function is the limit of
smooth functions that are constant in direction `ξ`. -/
theorem IsStrain.quad_eq_zero_of_cylinder (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {ξ : E n} {F : Set (E n)} {η : ℕ → E n → ℝ} (hF : IsClosed F)
    (hF0 : volume F = 0) (hη : ∀ k, ContDiff ℝ ∞ (η k)) (hη1 : ∀ k x, |η k x| ≤ 1)
    (hηξ : ∀ k x, fderiv ℝ (η k) x ξ = 0)
    (hlim : ∀ x, Tendsto (fun k ↦ η k x) atTop (𝓝 (F.indicator 1 x))) :
    ∀ᵐ x ∂m, x ∈ F → x ∈ Ω → quad (σ x) ξ = 0 := by
  have hqi : ∀ K ⊆ Ω, IsCompact K → IntegrableOn (fun x ↦ quad (σ x) ξ) K m := fun K hK hKc ↦
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (h.integrableOn_entry (i, j) K hK hKc).const_mul _
  have key : ∀ᵐ x ∂(m.restrict F), x ∈ Ω → quad (σ x) ξ = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hK hKc ↦ ?_) fun φ hφ hs hsupp ↦ ?_
    · have := hqi K hK hKc
      rw [IntegrableOn, Measure.restrict_restrict hKc.measurableSet]
      exact Integrable.mono_measure this (Measure.restrict_mono inter_subset_left le_rfl)
    have hφq : Integrable (fun x ↦ φ x * quad (σ x) ξ) m :=
      integrable_test_smul hqi hφ.continuous hs hsupp
    have hud : Integrable fun x ↦ ⟪u x, ξ⟫ * fderiv ℝ φ x ξ := by
      have e : (fun x ↦ ⟪u x, ξ⟫ * fderiv ℝ φ x ξ) =
          fun x ↦ ∑ i, ∑ j, ξ i * ξ j * (u x i * pderiv j φ x) := by
        funext x
        rw [fderiv_apply_eq_sum, PiLp.inner_apply, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp; ring
      rw [e]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (integrable_coord_mul_pderiv hu hφ hs hsupp i j).const_mul _
    -- the equation for `η_k φ`
    have eq : ∀ k, ∫ x, η k x * (⟪u x, ξ⟫ * fderiv ℝ φ x ξ) =
        - ∫ x, η k x * (φ x * quad (σ x) ξ) ∂m := fun k ↦ by
      have := h.integral_direction hu ξ (φ := fun x ↦ η k x * φ x) ((hη k).mul hφ)
        (hs.mul_left (f := η k)) ((tsupport_mul_subset_right (f := η k)).trans hsupp)
      have d : ∀ x, fderiv ℝ (fun x ↦ η k x * φ x) x ξ = η k x * fderiv ℝ φ x ξ := fun x ↦ by
        rw [fderiv_fun_mul ((hη k).differentiable (by simp) x) (hφ.differentiable (by simp) x)]
        simp [hηξ k x]
      simp only [d] at this
      refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
        (this.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))))
      · beta_reduce; ring
      · beta_reduce; ring
    have dct : ∀ {μ : Measure (E n)} {f : E n → ℝ}, Integrable f μ →
        Tendsto (fun k ↦ ∫ x, η k x * f x ∂μ) atTop (𝓝 (∫ x, F.indicator 1 x * f x ∂μ)) := by
      intro μ f hf
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun k ↦ (hη k).continuous.aestronglyMeasurable.mul hf.1) hf.norm
        (fun k ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ (hlim x).mul_const _)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hη1 k x)
    have l1 := dct hud
    have l2 := (dct hφq).neg
    simp only [← eq] at l2
    have e := tendsto_nhds_unique l1 l2
    have z : ∫ x, F.indicator 1 x * (⟪u x, ξ⟫ * fderiv ℝ φ x ξ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      have : ∀ᵐ x : E n, x ∉ F := measure_eq_zero_iff_ae_notMem.1 hF0
      filter_upwards [this] with x hx
      simp [hx]
    rw [z, eq_comm, neg_eq_zero] at e
    rw [← integral_indicator hF.measurableSet, ← e]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ F <;> simp [hx]
  rwa [ae_restrict_iff' hF.measurableSet] at key

/-- `⟨σ ξ, ξ⟩ = 0` on a compact set whose projection onto `ξ^⊥` is `ℋ^{n-1}`-null. -/
theorem IsStrain.quad_eq_zero_of_projection (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {K : Set (E n)} (hK : IsCompact K) {ξ : E n}
    (h0 : μH[(n : ℝ) - 1] (BV.projOrth ξ '' K) = 0) :
    ∀ᵐ x ∂m, x ∈ K → x ∈ Ω → quad (σ x) ξ = 0 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact Eventually.of_forall fun x _ _ ↦ by simp [quad]
  obtain ⟨F, η, hF, hKF, hF0, hη, hη1, hηξ, hlim⟩ := exists_cylinder_of_projection hn hK hξ h0
  filter_upwards [h.quad_eq_zero_of_cylinder hΩ hu hF hF0 hη hη1 hηξ hlim] with x hx hxK
    using hx (hKF hxK)

/-! ## The quadratic form -/

/-- `⟨M ξ, ξ⟩` is the Frobenius product of `M` with `ξ ⊗ ξ`. -/
theorem quad_eq_inner (M : Mat n) (ξ : E n) :
    quad M ξ = ⟪M, WithLp.toLp 2 fun p : Fin n × Fin n ↦ ξ p.1 * ξ p.2⟫ := by
  rw [quad, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

theorem continuous_quad (M : Mat n) : Continuous (quad M) := by
  unfold quad
  fun_prop

/-- The parallelogram law for `quad`. -/
theorem quad_add_add_quad_sub (M : Mat n) (a b : E n) :
    quad M (a + b) + quad M (a - b) = 2 * quad M a + 2 * quad M b := by
  simp only [quad, PiLp.add_apply, PiLp.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem quad_smul (M : Mat n) (c : ℝ) (a : E n) : quad M (c • a) = c ^ 2 * quad M a := by
  simp only [quad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- A symmetric matrix whose quadratic form vanishes on a nonempty open set is zero. -/
theorem quad_eq_zero_of_isOpen {M : Mat n} (hM : ∀ i j, M (i, j) = M (j, i)) {U : Set (E n)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ ξ ∈ U, quad M ξ = 0) : M = 0 := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hq : ∀ η, quad M η = 0 := fun η ↦ by
    have hf : Continuous fun s : ℝ ↦ ξ₀ + s • η := by fun_prop
    have hg : Continuous fun s : ℝ ↦ ξ₀ - s • η := by fun_prop
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ξ₀ + s • η ∈ U ∧ ξ₀ - s • η ∈ U :=
      ((hf.tendsto' 0 ξ₀ (by simp)).eventually (hU.mem_nhds hξ₀)).and
        ((hg.tendsto' 0 ξ₀ (by simp)).eventually (hU.mem_nhds hξ₀))
    obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
      ((h1.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := {0}ᶜ))).exists
    have e := quad_add_add_quad_sub M ξ₀ (s • η)
    rw [h _ hs1, h _ hs2, h _ hξ₀, quad_smul] at e
    have : s ^ 2 * quad M η = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 (by simpa using hs0))
  set e : Fin n → E n := fun i ↦ EuclideanSpace.single i 1 with he
  have d : ∀ i, quad M (e i) = M (i, i) := fun i ↦ by
    simp [quad, he]
  have s : ∀ i j, quad M (e i + e j) = M (i, i) + M (i, j) + M (j, i) + M (j, j) :=
    fun i j ↦ by
      simp only [quad, he, PiLp.add_apply, PiLp.single_apply, add_mul, mul_add,
        Finset.sum_add_distrib]
      simp
      ring
  ext ⟨i, j⟩
  have a := hq (e i + e j)
  have b := hq (e i)
  have b' := hq (e j)
  have c := hM i j
  rw [s] at a
  rw [d] at b b'
  simp only [PiLp.zero_apply]
  linarith

/-! ## Sets with null projections -/

/-- **`|Eu|(P) = 0` if the projections of `P` onto `ξ^⊥` are null for a dense set of `ξ`.** -/
theorem InBDloc.strainMeasure_eq_zero_of_projection (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) {P : Set (E n)} (hP : MeasurableSet P) {D : Set (E n)} (hD : Dense D)
    (h : ∀ ξ ∈ D, μH[(n : ℝ) - 1] (BV.projOrth ξ '' P) = 0) : strainMeasure Ω u P = 0 := by
  obtain ⟨σ, hσ⟩ := hu.exists_density hΩ
  set m := strainMeasure Ω u
  obtain ⟨D', hD'D, hD'c, hD'⟩ := hD.exists_countable_dense_subset
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let C : ℕ → Set (E n) := fun k ↦ Subtype.val '' (compactCovering Ω k)
  have hC : ∀ k, IsCompact (C k) := fun k ↦
    (isCompact_compactCovering Ω k).image continuous_subtype_val
  have hCΩ : ∀ k, C k ⊆ Ω := by rintro k _ ⟨x, _, rfl⟩; exact x.2
  have hcov : P ⊆ (⋃ k, P ∩ C k) ∪ Ωᶜ := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (iUnion_compactCovering Ω ▸ mem_univ (⟨x, hxΩ⟩ : Ω))
      exact Or.inl (mem_iUnion.mpr ⟨k, hx, _, hk, rfl⟩)
    · exact Or.inr hxΩ
  refine measure_mono_null hcov
    (measure_union_null (measure_iUnion_null fun k ↦ ?_) hσ.null_compl)
  have hfin : IsFiniteMeasure (m.restrict (C k)) :=
    ⟨by simpa using hσ.finite_on_compacts _ (hCΩ k) (hC k)⟩
  rw [← Measure.restrict_apply hP, hP.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K hKP hK
  rw [Measure.restrict_apply hK.measurableSet]
  have hq : ∀ᵐ x ∂m, ∀ ξ ∈ D', x ∈ K ∩ C k → x ∈ Ω → quad (σ x) ξ = 0 := by
    rw [ae_ball_iff hD'c]
    exact fun ξ hξ ↦ hσ.quad_eq_zero_of_projection hn hΩ hu.1 (hK.inter (hC k))
      (measure_mono_null (image_mono (inter_subset_left.trans hKP)) (h ξ (hD'D hξ)))
  have hs : ∀ᵐ x ∂m, ∀ i j, x ∈ Ω → σ x (i, j) = σ x (j, i) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; exact hσ.symm hΩ i
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hq, hs, hσ.norm_eq_one] with x hx hxs hx1 hxK
  have hxΩ := hCΩ k hxK.2
  have z : quad (σ x) = fun _ ↦ 0 :=
    Continuous.ext_on hD' (continuous_quad _) continuous_const fun ξ hξ ↦ hx ξ hξ hxK hxΩ
  rw [quad_eq_zero_of_isOpen (fun i j ↦ hxs i j hxΩ) isOpen_univ univ_nonempty
    fun ξ _ ↦ congrFun z ξ, norm_zero] at hx1
  exact zero_ne_one hx1

end BD
