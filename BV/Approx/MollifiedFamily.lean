/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Approx.Mollification
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Mollifications of an `L¹`-bounded family

For a fixed smooth bump `ρ`, the mollifications `f ⋆ ρ` of integrable functions with
`∫ |f| ≤ M` are uniformly bounded and uniformly Lipschitz. By Arzelà–Ascoli, their restrictions to a
compact set `K` form a totally bounded subset of `L¹(K)`.

## Main results

* `abs_mollifyFun_sub_le`: `|f ⋆ ρ (x) - f ⋆ ρ (x')| ≤ L ‖x - x'‖ ‖f‖₁`.
* `totallyBounded_mollifyFun`: the set of classes in `L¹(K)` of `f ⋆ ρ`, with `‖f‖₁ ≤ M`, is
  totally bounded.
-/

open MeasureTheory Set Metric Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

section Estimates

variable (ρ : ContDiffBump (0 : E))

theorem exists_bound_normed : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |ρ.normed volume y| ≤ B := by
  obtain ⟨B, hB⟩ := (ρ.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous
    ρ.continuous_normed
  exact ⟨max B 0, le_max_right _ _, fun y ↦ (Real.norm_eq_abs _ ▸ hB y).trans (le_max_left _ _)⟩

theorem exists_lipschitz_normed : ∃ L : ℝ≥0, LipschitzWith L (ρ.normed (volume : Measure E)) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (ρ.hasCompactSupport_normed (μ := volume))
    (ρ.contDiff_normed (n := (⊤ : ℕ∞))) (by simp)

theorem integrable_normed_mul {f : E → ℝ} (hf : Integrable f) (x : E) :
    Integrable (fun y ↦ ρ.normed volume (x - y) * f y) := by
  obtain ⟨B, -, hB⟩ := exists_bound_normed ρ
  refine hf.bdd_mul (c := B) ?_ (Eventually.of_forall fun y ↦ ?_)
  · exact (ρ.continuous_normed.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · simpa using hB (x - y)

theorem mollifyFun_eq_integral (f : E → ℝ) (x : E) :
    mollifyFun ρ volume f x = ∫ y, ρ.normed volume (x - y) * f y := by
  rw [mollifyFun_apply']
  rfl

theorem abs_mollifyFun_le {f : E → ℝ} (hf : Integrable f) {B : ℝ}
    (hB : ∀ y, |ρ.normed volume y| ≤ B) (x : E) :
    |mollifyFun ρ volume f x| ≤ B * ∫ y, |f y| := by
  rw [mollifyFun_eq_integral, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_of_norm_le (hf.abs.const_mul B) (Eventually.of_forall fun y ↦ ?_))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)

theorem abs_mollifyFun_sub_le {f : E → ℝ} (hf : Integrable f) {L : ℝ≥0}
    (hL : LipschitzWith L (ρ.normed (volume : Measure E))) (x x' : E) :
    |mollifyFun ρ volume f x - mollifyFun ρ volume f x'| ≤ L * dist x x' * ∫ y, |f y| := by
  rw [mollifyFun_eq_integral, mollifyFun_eq_integral,
    ← integral_sub (integrable_normed_mul ρ hf x) (integrable_normed_mul ρ hf x'),
    ← Real.norm_eq_abs, show (L : ℝ) * dist x x' * ∫ y, |f y| =
      ∫ y, (L * dist x x') * |f y| from (integral_const_mul _ _).symm]
  refine norm_integral_le_of_norm_le (hf.abs.const_mul _) (Eventually.of_forall fun y ↦ ?_)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |ρ.normed volume (x - y) - ρ.normed volume (x' - y)| ≤ L * dist x x' := by
    have := hL.dist_le_mul (x - y) (x' - y)
    rwa [Real.dist_eq, dist_sub_right] at this
  calc _ ≤ (L * dist x x') * |f y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = _ := by ring

theorem continuous_mollifyFun {f : E → ℝ} (hf : Integrable f) :
    Continuous (mollifyFun ρ volume f) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_normed ρ
  refine (LipschitzWith.of_dist_le_mul (K := L * (∫ y, |f y|).toNNReal) fun x x' ↦ ?_).continuous
  rw [Real.dist_eq]
  refine (abs_mollifyFun_sub_le ρ hf hL x x').trans ?_
  have : (∫ y, |f y|) ≤ ((∫ y, |f y|).toNNReal : ℝ) := Real.le_coe_toNNReal _
  push_cast
  calc _ ≤ (L : ℝ) * dist x x' * ((∫ y, |f y|).toNNReal : ℝ) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end Estimates

variable {K : Set E}

/-- **Mollifications of an `L¹`-bounded family are totally bounded in `L¹(K)`.** -/
theorem totallyBounded_mollifyFun (hK : IsCompact K) (ρ : ContDiffBump (0 : E)) (M : ℝ) :
    TotallyBounded {u : Lp ℝ 1 (volume.restrict K) | ∃ f : E → ℝ, Integrable f ∧ ∫ x, |f x| ≤ M ∧
      u =ᵐ[volume.restrict K] mollifyFun ρ volume f} := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨B, hB0, hB⟩ := exists_bound_normed ρ
  obtain ⟨L, hL⟩ := exists_lipschitz_normed ρ
  -- the family of mollifications as bounded continuous functions on `K`
  let G : {f : E → ℝ // Integrable f ∧ ∫ x, |f x| ≤ M} → (K →ᵇ ℝ) := fun f ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ mollifyFun ρ volume f.1 x,
        (continuous_mollifyFun ρ f.2.1).comp continuous_subtype_val⟩
  have hG : ∀ f x, G f x = mollifyFun ρ volume f.1 x := fun f x ↦ rfl
  have hGlip : ∀ f, LipschitzWith (L * M.toNNReal) (G f) := fun f ↦ by
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    rw [hG, hG, Real.dist_eq, Subtype.dist_eq]
    refine (abs_mollifyFun_sub_le ρ f.2.1 hL x x').trans ?_
    have : (∫ y, |f.1 y|) ≤ (M.toNNReal : ℝ) := f.2.2.trans (Real.le_coe_toNNReal _)
    push_cast
    calc _ ≤ (L : ℝ) * dist (x : E) x' * (M.toNNReal : ℝ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  set A : Set (K →ᵇ ℝ) := range G with hA
  have hAtb : TotallyBounded A := by
    have hc : IsCompact (closure A) := by
      refine BoundedContinuousFunction.arzela_ascoli (Icc (-(B * M)) (B * M)) isCompact_Icc A
        ?_ ?_
      · rintro g x ⟨f, rfl⟩
        rw [hG]
        have := abs_mollifyFun_le ρ f.2.1 hB x
        have h2 : B * ∫ y, |f.1 y| ≤ B * M := mul_le_mul_of_nonneg_left f.2.2 hB0
        exact abs_le.1 (this.trans h2)
      · refine (Metric.uniformEquicontinuous_of_continuity_modulus
          (fun r ↦ ((L * M.toNNReal : ℝ≥0) : ℝ) * r) ?_ (fun g : A ↦ (g : K → ℝ))
          fun x y g ↦ ?_).equicontinuous
        · exact (continuous_const.mul continuous_id : Continuous
            fun r : ℝ ↦ ((L * M.toNNReal : ℝ≥0) : ℝ) * r).tendsto' 0 0 (by simp)
        · obtain ⟨g, f, rfl⟩ := g
          exact (hGlip f).dist_le_mul x y
    exact hc.totallyBounded.subset subset_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set m := (volume.restrict K).real univ with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  set δ := ε / (m + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by linarith)
  obtain ⟨t, htA, htfin, hcov⟩ := EMetric.totallyBounded_iff'.1 hAtb (ENNReal.ofReal δ)
    (by simpa using hδ0)
  -- `L¹` representatives of the centres
  have hrep : ∀ g : t, ∃ f : {f : E → ℝ // Integrable f ∧ ∫ x, |f x| ≤ M}, G f = g :=
    fun g ↦ htA g.2
  choose F hF using hrep
  have hmem : ∀ g : t, MemLp (mollifyFun ρ volume (F g).1) 1 (volume.restrict K) := by
    intro g
    obtain ⟨C, hC⟩ : ∃ C, ∀ x, |mollifyFun ρ volume (F g).1 x| ≤ C :=
      ⟨_, abs_mollifyFun_le ρ (F g).2.1 hB⟩
    exact MemLp.of_bound (continuous_mollifyFun ρ (F g).2.1).aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa using hC x)
  have := htfin.to_subtype
  refine ⟨Set.range fun g : t ↦ (hmem g).toLp _, Set.finite_range _, ?_⟩
  rintro u ⟨f, hf, hfM, huf⟩
  obtain ⟨g, hgt, hg⟩ := Set.mem_iUnion₂.1 (hcov (mem_range_self (f := G) ⟨f, hf, hfM⟩))
  let g' : t := ⟨g, hgt⟩
  refine Set.mem_iUnion₂.2 ⟨(hmem g').toLp _, ⟨g', rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, L1.norm_eq_integral_norm]
  have hae : ∀ᵐ x ∂(volume.restrict K), ‖(u - (hmem g').toLp _ : Lp ℝ 1 _) x‖ ≤ δ := by
    filter_upwards [Lp.coeFn_sub u ((hmem g').toLp _), (hmem g').coeFn_toLp, huf,
      ae_restrict_mem hK.measurableSet] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs]
    have := BoundedContinuousFunction.dist_coe_le_dist (f := G ⟨f, hf, hfM⟩) (g := g)
      (⟨x, h4⟩ : K)
    rw [Real.dist_eq, hG] at this
    have h5 : g (⟨x, h4⟩ : K) = mollifyFun ρ volume (F g').1 x := by
      have h6 := hF g'
      change G (F g') = g at h6
      rw [← h6, hG]
    rw [h5] at this
    exact this.trans (le_of_lt (by simpa [edist_lt_ofReal] using hg))
  calc ∫ x, ‖(u - (hmem g').toLp _ : Lp ℝ 1 _) x‖ ∂(volume.restrict K)
      ≤ ∫ _x, δ ∂(volume.restrict K) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) hae
    _ = δ * m := by rw [integral_const, smul_eq_mul, mul_comm]
    _ < ε := by
        rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

end BV
