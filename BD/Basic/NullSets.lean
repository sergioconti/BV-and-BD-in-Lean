/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.Operations
import BV.Slicing.Direction

/-!
# `|Eu|` vanishes on `ℋ^{n-1}`-null sets

The usual proof uses one-dimensional slices. Here is a direct argument. Let `K ⊆ Ω` be compact with
`ℋ^{n-1}(K) = 0`, let `ξ ≠ 0`, and let `F = K + ℝξ`. The projection of `K` along `ξ` is a null set,
so `F` is a Lebesgue null set. There are smooth functions `η_k → 1_F` that do not depend on the
direction `ξ`. Therefore `∂_ξ(η_k φ) = η_k ∂_ξ φ`, and
`∫ η_k φ ⟨σ ξ, ξ⟩ d|Eu| = - ∫ (u·ξ) η_k ∂_ξ φ dx → 0`. It follows that `⟨σ ξ, ξ⟩ = 0` on `F`. For
enough directions `ξ` this gives `σ = 0` on `K`, but `|σ| = 1`.

## Main declarations

* `IsStrain.integral_direction`: the equation `∂_ξ (u·ξ) = ⟨Eu ξ, ξ⟩`.
* `IsStrain.symm`: the density of `Eu` is symmetric.
* `InBDloc.strainMeasure_eq_zero_of_hausdorff`: `ℋ^{n-1}(N) = 0` implies `|Eu|(N) = 0`.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-- The quadratic form `⟨M ξ, ξ⟩`. -/
def quad (M : Mat n) (ξ : E n) : ℝ := ∑ i, ∑ j, ξ i * ξ j * M (i, j)

/-- `|⟨M ξ, ξ⟩| ≤ ‖M‖ ‖ξ‖²` (Frobenius norm). -/
theorem abs_quad_le (M : Mat n) (ξ : E n) : |quad M ξ| ≤ ‖M‖ * ‖ξ‖ ^ 2 := by
  have h1 : quad M ξ = ⟪symProd ξ ξ, M⟫ := by
    rw [quad, PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [symProd]; ring
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm, sq]
  gcongr
  exact norm_symProd_le ξ ξ

theorem fderiv_apply_eq_sum (φ : E n → ℝ) (x ξ : E n) :
    fderiv ℝ φ x ξ = ∑ j, ξ j * pderiv j φ x := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ξ]
  simp [pderiv]

/-- **The equation `∂_ξ (u·ξ) = ⟨Eu ξ, ξ⟩`.** -/
theorem IsStrain.integral_direction (h : IsStrain Ω u m σ) (hu : LocallyIntegrableOn u Ω)
    (ξ : E n) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ω) :
    ∫ x, ⟪u x, ξ⟫ * fderiv ℝ φ x ξ = - ∫ x, φ x * quad (σ x) ξ ∂m := by
  have h1 : ∀ x, ⟪u x, ξ⟫ * fderiv ℝ φ x ξ =
      ∑ i, ∑ j, ξ i * ξ j * ((u x i * pderiv j φ x + u x j * pderiv i φ x) / 2) := fun x ↦ by
    have a : ⟪u x, ξ⟫ * fderiv ℝ φ x ξ = ∑ i, ∑ j, ξ i * ξ j * (u x i * pderiv j φ x) := by
      rw [fderiv_apply_eq_sum, PiLp.inner_apply, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp; ring
    have b : ⟪u x, ξ⟫ * fderiv ℝ φ x ξ = ∑ i, ∑ j, ξ i * ξ j * (u x j * pderiv i φ x) := by
      rw [a, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have c : ⟪u x, ξ⟫ * fderiv ℝ φ x ξ =
        (⟪u x, ξ⟫ * fderiv ℝ φ x ξ + ⟪u x, ξ⟫ * fderiv ℝ φ x ξ) / 2 := by ring
    rw [c]
    nth_rw 1 [a]
    rw [b, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have i1 := fun i j ↦ (integrable_strain_pairing hu hφ hs hsupp i j).const_mul (ξ i * ξ j)
  have i2 := fun i j ↦ (integrable_entry_mul h.integrableOn hφ.continuous hs hsupp
    (i, j)).const_mul (ξ i * ξ j)
  have h2 : ∀ x, φ x * quad (σ x) ξ = ∑ i, ∑ j, ξ i * ξ j * (φ x * σ x (i, j)) := fun x ↦ by
    rw [quad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [h1, h2]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ i1 i j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ i2 i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ i1 i j, integral_finsetSum _ fun j _ ↦ i2 i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, h.integral_eq φ hφ hs hsupp i j]
  ring

theorem IsStrain.integrableOn_entry (h : IsStrain Ω u m σ) (p : Fin n × Fin n) :
    ∀ K ⊆ Ω, IsCompact K → IntegrableOn (fun x ↦ σ x p) K m := fun K hK hKc ↦
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n × Fin n) p).integrable_comp (h.integrableOn K hK hKc)

/-- The density of `Eu` is symmetric. -/
theorem IsStrain.symm (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ) (i j : Fin n) :
    ∀ᵐ x ∂m, x ∈ Ω → σ x (i, j) = σ x (j, i) := by
  have := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := m)
    (f := fun x ↦ σ x (i, j) - σ x (j, i))
    ((locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hK hKc ↦
      (h.integrableOn_entry _ K hK hKc).sub (h.integrableOn_entry _ K hK hKc))
    fun φ hφ hs hsupp ↦ by
      have e : ∫ x, (u x i * pderiv j φ x + u x j * pderiv i φ x) / 2 =
          ∫ x, (u x j * pderiv i φ x + u x i * pderiv j φ x) / 2 :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [add_comm])
      rw [h.integral_eq φ hφ hs hsupp i j, h.integral_eq φ hφ hs hsupp j i, neg_inj] at e
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub (integrable_entry_mul h.integrableOn hφ.continuous hs hsupp _)
        (integrable_entry_mul h.integrableOn hφ.continuous hs hsupp _), e, sub_self]
  filter_upwards [this] with x hx hxΩ
  exact sub_eq_zero.1 (hx hxΩ)

/-! ## Cylinders -/

/-- A compact set with `ℋ^{n-1}(K) = 0` is contained in a closed Lebesgue null set whose indicator
function is the limit of smooth functions that are constant in direction `ξ`. -/
theorem exists_cylinder (hn : 2 ≤ n) {K : Set (E n)} (hK : IsCompact K)
    (h0 : μH[(n : ℝ) - 1] K = 0) {ξ : E n} (hξ : ξ ≠ 0) :
    ∃ (F : Set (E n)) (η : ℕ → E n → ℝ), IsClosed F ∧ K ⊆ F ∧ volume F = 0 ∧
      (∀ k, ContDiff ℝ ∞ (η k)) ∧ (∀ k x, |η k x| ≤ 1) ∧ (∀ k x, fderiv ℝ (η k) x ξ = 0) ∧
      ∀ x, Tendsto (fun k ↦ η k x) atTop (𝓝 (F.indicator 1 x)) := by
  set v : E n := ‖ξ‖⁻¹ • ξ with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
  have hdim : n - 1 + 1 = finrank ℝ (E n) := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨J, hJ⟩ := BV.exists_isometry_orthogonal hv1 hdim
  set W := EuclideanSpace ℝ (Fin (n - 1))
  have hdim' : finrank ℝ W + 1 = finrank ℝ (E n) := by rw [finrank_euclideanSpace_fin]; exact hdim
  set Φ := BV.dirEquiv J hv1 hJ hdim' with hΦ
  have hmp : MeasurePreserving Φ (volume : Measure (W × ℝ)) volume :=
    BV.measurePreserving_dirEquiv J hv1 hJ hdim'
  -- the projection along `ξ`
  set p : E n →L[ℝ] W :=
    (ContinuousLinearMap.fst ℝ W ℝ).comp (Φ.symm : E n →L[ℝ] W × ℝ) with hp
  have hpξ : p ξ = 0 := by
    have h1 : Φ (0, ‖ξ‖) = ξ := by
      rw [hΦ, BV.dirEquiv_apply, map_zero, zero_add, hv, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hξ), one_smul]
    have h2 : Φ.symm ξ = (0, ‖ξ‖) := by rw [← h1, Φ.symm_apply_apply, h1]
    simp [hp, h2]
  have hP : IsCompact (p '' K) := hK.image p.continuous
  have hP0 : volume (p '' K) = 0 := by
    have h1 : μH[(n : ℝ) - 1] (p '' K) = 0 := by
      refine le_antisymm (((p.lipschitzWith.lipschitzOnWith (s := K)).hausdorffMeasure_image_le
        (d := (n : ℝ) - 1) (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith)).trans ?_) bot_le
      rw [h0, mul_zero]
    have h2 : (μH[(finrank ℝ W : ℕ)] : Measure W) (p '' K) = 0 := by
      rw [finrank_euclideanSpace_fin, Nat.cast_sub (by omega), Nat.cast_one]; exact h1
    exact Measure.absolutelyContinuous_isAddHaarMeasure volume (μH[(finrank ℝ W : ℕ)]) h2
  -- smooth cutoffs on `W`
  have hg : ∀ k : ℕ, ∃ g : W → ℝ, ContDiff ℝ ∞ g ∧ range g ⊆ Icc 0 1 ∧
      (∀ y ∈ p '' K, g y = 1) ∧ ∀ y, y ∉ thickening (1 / ((k : ℝ) + 1)) (p '' K) → g y = 0 := by
    intro k
    obtain ⟨g, h1, h2, h3, h4⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
      (isOpen_thickening (δ := 1 / ((k : ℝ) + 1)) (E := p '' K)).isClosed_compl hP.isClosed
      (disjoint_compl_left_iff_subset.2 (self_subset_thickening (by positivity) _))
    exact ⟨g, h1, h2, fun y hy ↦ (h4 y).1 hy, fun y hy ↦ (h3 y).1 hy⟩
  choose g hg1 hg2 hg3 hg4 using hg
  have hgt : ∀ y, Tendsto (fun k ↦ g k y) atTop (𝓝 ((p '' K).indicator 1 y)) := fun y ↦ by
    by_cases hy : y ∈ p '' K
    · simp [hg3 _ y hy, hy]
    · rw [indicator_of_notMem hy]
      refine tendsto_const_nhds.congr' ?_
      have hy' : y ∉ closure (p '' K) := by rwa [hP.isClosed.closure_eq]
      obtain ⟨δ, hδ, hyδ⟩ : ∃ δ > 0, y ∉ thickening δ (p '' K) := by
        by_contra hcon
        push Not at hcon
        refine hy' ?_
        rw [closure_eq_iInter_thickening]
        exact mem_iInter₂.2 fun δ hδ ↦ hcon δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      filter_upwards [eventually_ge_atTop N] with k hk
      refine (hg4 k y fun hyk ↦ hyδ (thickening_mono ?_ _ hyk)).symm
      exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hN.le
  refine ⟨p ⁻¹' (p '' K), fun k ↦ g k ∘ p, hP.isClosed.preimage p.continuous,
    subset_preimage_image _ _, ?_, fun k ↦ (hg1 k).comp p.contDiff, fun k x ↦ ?_, fun k x ↦ ?_,
    fun x ↦ ?_⟩
  · rw [← hmp.measure_preimage (hP.isClosed.preimage p.continuous).measurableSet.nullMeasurableSet]
    have : Φ ⁻¹' (p ⁻¹' (p '' K)) = (p '' K) ×ˢ univ := by
      ext z; simp [hp]
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, hP0, zero_mul]
  · have := hg2 k (mem_range_self (p x))
    change |g k (p x)| ≤ 1
    rw [abs_of_nonneg this.1]; exact this.2
  · rw [fderiv_comp x ((hg1 k).differentiable (by simp) _) p.differentiableAt]
    simp [hpξ]
  · exact hgt (p x)

/-- `⟨σ ξ, ξ⟩ = 0` on the cylinder `F`. -/
theorem IsStrain.quad_eq_zero (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {K : Set (E n)} (hK : IsCompact K)
    (h0 : μH[(n : ℝ) - 1] K = 0) (ξ : E n) :
    ∀ᵐ x ∂m, x ∈ K → x ∈ Ω → quad (σ x) ξ = 0 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact Eventually.of_forall fun x _ _ ↦ by simp [quad]
  obtain ⟨F, η, hF, hKF, hF0, hη, hη1, hηξ, hlim⟩ := exists_cylinder hn hK h0 hξ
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
  rw [ae_restrict_iff' hF.measurableSet] at key
  filter_upwards [key] with x hx hxK hxΩ using hx (hKF hxK) hxΩ

/-- `|Eu|(K) = 0` for compact `K ⊆ Ω` with `ℋ^{n-1}(K) = 0`. -/
theorem IsStrain.measure_compact_eq_zero (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {K : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (h0 : μH[(n : ℝ) - 1] K = 0) : m K = 0 := by
  have hq := fun ξ ↦ h.quad_eq_zero hn hΩ hu hK h0 ξ
  set e : Fin n → E n := fun i ↦ EuclideanSpace.single i 1 with he
  have h1 : ∀ᵐ x ∂m, ∀ i j, (x ∈ K → x ∈ Ω → quad (σ x) (e i + e j) = 0) ∧
      (x ∈ K → x ∈ Ω → quad (σ x) (e i) = 0) ∧ (x ∈ Ω → σ x (i, j) = σ x (j, i)) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    filter_upwards [hq (e i + e j), hq (e i), h.symm hΩ i j] with x a b c using ⟨a, b, c⟩
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1, h.norm_eq_one] with x hx hx1 hxK
  have d : ∀ i, quad (σ x) (e i) = σ x (i, i) := fun i ↦ by
    simp [quad, he]
  have s : ∀ i j, quad (σ x) (e i + e j) = σ x (i, i) + σ x (i, j) + σ x (j, i) + σ x (j, j) :=
    fun i j ↦ by
      simp only [quad, he, PiLp.add_apply, PiLp.single_apply, add_mul, mul_add,
        Finset.sum_add_distrib]
      simp
      ring
  have z : σ x = 0 := by
    ext ⟨i, j⟩
    have a := (hx i j).1 hxK (hKΩ hxK)
    have b := (hx i j).2.1 hxK (hKΩ hxK)
    have b' := (hx j i).2.1 hxK (hKΩ hxK)
    have c := (hx i j).2.2 (hKΩ hxK)
    rw [s] at a
    rw [d] at b b'
    simp only [PiLp.zero_apply]
    linarith
  rw [z, norm_zero] at hx1
  exact zero_ne_one hx1

/-- **`|Eu|` vanishes on `ℋ^{n-1}`-null sets.** -/
theorem InBDloc.strainMeasure_eq_zero_of_hausdorff (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) {N : Set (E n)} (hN : μH[(n : ℝ) - 1] N = 0) : strainMeasure Ω u N = 0 := by
  obtain ⟨σ, h⟩ := hu.exists_density hΩ
  set m := strainMeasure Ω u
  obtain ⟨B, hNB, hB, hB0⟩ := exists_measurable_superset_of_null hN
  refine measure_mono_null hNB ?_
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let C : ℕ → Set (E n) := fun k ↦ Subtype.val '' (compactCovering Ω k)
  have hC : ∀ k, IsCompact (C k) := fun k ↦
    (isCompact_compactCovering Ω k).image continuous_subtype_val
  have hCΩ : ∀ k, C k ⊆ Ω := by rintro k _ ⟨x, _, rfl⟩; exact x.2
  have hcov : B ⊆ (⋃ k, B ∩ C k) ∪ Ωᶜ := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (iUnion_compactCovering Ω ▸ mem_univ (⟨x, hxΩ⟩ : Ω))
      exact Or.inl (mem_iUnion.mpr ⟨k, hx, _, hk, rfl⟩)
    · exact Or.inr hxΩ
  refine measure_mono_null hcov (measure_union_null (measure_iUnion_null fun k ↦ ?_) h.null_compl)
  have hfin : IsFiniteMeasure (m.restrict (C k)) :=
    ⟨by simpa using h.finite_on_compacts _ (hCΩ k) (hC k)⟩
  rw [← Measure.restrict_apply hB, hB.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K hKB hK
  rw [Measure.restrict_apply hK.measurableSet]
  exact h.measure_compact_eq_zero hn hΩ hu.1 (hK.inter (hC k)) (inter_subset_right.trans (hCΩ k))
    (measure_mono_null (inter_subset_left.trans hKB) hB0)

end BD
