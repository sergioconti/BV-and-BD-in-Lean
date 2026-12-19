/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Space.BanachSpace
import BV.Space.DualNorm
import BV.Approx.MollifyEstimate
import BV.Approx.MollifiedFamily

/-!
# Compactness in `BV`

## Main declarations

* `integral_norm_mollifyFun_sub_le`: `‖f ⋆ ρ - f‖_{L¹(Ω')} ≤ ρ.rOut · V(f, Ω)` (from the dual
  form of the translation estimate and `L¹`-duality).
* `totallyBounded_bvBall`: the unit ball of `BV(Ω)` restricted to a compact `K ⊆ Ω` is totally
  bounded in `L¹(K)`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- **Mollification error in `L¹`**: `‖f ⋆ ρ - f‖_{L¹(Ω')} ≤ ρ.rOut · V(f, Ω)` if every ball
`closedBall x ρ.rOut` with `x ∈ Ω'` lies in `Ω` (`f` is extended by zero). -/
theorem integral_norm_mollifyFun_sub_le {f : E → ℝ} (hf : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) (ρ : ContDiffBump (0 : E)) {Ω' : Opens E}
    (h : ∀ x ∈ Ω', closedBall x ρ.rOut ⊆ Ω) :
    ∫ x in Ω', |mollifyFun ρ volume ((Ω : Set E).indicator f) x - (Ω : Set E).indicator f x| ≤
      ρ.rOut * (variation Ω f).toReal := by
  have hf0 : Integrable ((Ω : Set E).indicator f) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf
  refine TestFunction.integral_norm_le_of_forall_integral_mul_le
    (g := fun x ↦ mollifyFun ρ volume ((Ω : Set E).indicator f) x - (Ω : Set E).indicator f x)
    ((integrable_mollifyFun volume ρ hf0).sub hf0).integrableOn fun ψ hψ ↦ ?_
  exact (le_abs_self _).trans (abs_integral_mollifyFun_sub_mul_le hf hV ρ h ψ hψ)

theorem totallyBounded_of_forall_exists_close {α : Type*} [PseudoMetricSpace α] {S : Set α}
    (h : ∀ ε > 0, ∃ T : Set α, TotallyBounded T ∧ ∀ u ∈ S, ∃ v ∈ T, dist u v < ε) :
    TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨T, hT, hST⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨t, htfin, hTt⟩ := Metric.totallyBounded_iff.1 hT (ε / 2) (half_pos hε)
  refine ⟨t, htfin, fun u hu ↦ ?_⟩
  obtain ⟨v, hv, huv⟩ := hST u hu
  obtain ⟨y, hy, hvy⟩ := Set.mem_iUnion₂.1 (hTt hv)
  exact Set.mem_iUnion₂.2 ⟨y, hy, by
    rw [mem_ball] at hvy ⊢; linarith [dist_triangle u v y]⟩

/-- **The unit ball of `BV(Ω)` is totally bounded in `L¹(K)`** for every compact `K ⊆ Ω`. -/
theorem totallyBounded_bvBall {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (M : ℝ) :
    TotallyBounded {u : Lp ℝ 1 (volume.restrict K) |
      ∃ f : BVSpace Ω, ‖f‖ ≤ M ∧ u =ᵐ[volume.restrict K] ⇑(BVSpace.toLp f)} := by
  refine totallyBounded_of_forall_exists_close fun ε hε ↦ ?_
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_thickening_subset_open Ω.isOpen hKΩ
  set η : ℝ := min (r / 2) (ε / (2 * (|M| + 1))) with hη
  have hηpos : 0 < η := lt_min (half_pos hr) (by positivity)
  let ρ : ContDiffBump (0 : E) := ⟨η / 2, η, half_pos hηpos, half_lt_self hηpos⟩
  have hρ : ρ.rOut = η := rfl
  refine ⟨_, totallyBounded_mollifyFun hK ρ M, fun u hu ↦ ?_⟩
  obtain ⟨f, hfM, hu⟩ := hu
  set F : E → ℝ := ⇑(BVSpace.toLp f) with hF
  set f0 := (Ω : Set E).indicator F with hf0def
  have hF1 : IntegrableOn F Ω := integrableOn_lp _
  have hf0 : Integrable f0 := (integrable_indicator_iff Ω.isOpen.measurableSet).2 hF1
  have hmem : MemLp (mollifyFun ρ volume f0) 1 (volume.restrict K) :=
    memLp_one_iff_integrable.2 (integrable_mollifyFun volume ρ hf0).integrableOn
  have hVtop : variation Ω F ≠ ∞ := (BVSpace.varLp_toLp_lt_top f).ne
  have hVM : (variation Ω F).toReal ≤ M := (BVSpace.var_le_norm f).trans hfM
  have hV0 : 0 ≤ (variation Ω F).toReal := ENNReal.toReal_nonneg
  refine ⟨hmem.toLp _, ⟨f0, hf0, ?_, hmem.coeFn_toLp⟩, ?_⟩
  · have h1 : ∫ x, |f0 x| = ‖BVSpace.toLp f‖ := by
      rw [L1.norm_eq_integral_norm, ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set E)
      · simp [f0, indicator, hx]; rfl
      · simp [f0, indicator, hx]
    rw [h1]
    exact (BVSpace.norm_toLp_le f).trans hfM
  · -- the `L¹(K)` distance is at most `∫_{Ω'} |f ⋆ ρ - f|`
    let Ω' : Opens E := ⟨thickening (r / 2) K, isOpen_thickening⟩
    have hball : ∀ x ∈ Ω', closedBall x ρ.rOut ⊆ Ω := by
      intro x hx y hy
      obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hx
      refine hrΩ (Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩)
      have : dist y x ≤ η := hy
      have : η ≤ r / 2 := min_le_left _ _
      linarith [dist_triangle y x z]
    have hKΩ' : K ⊆ (Ω' : Set E) := self_subset_thickening (half_pos hr) K
    have hest := integral_norm_mollifyFun_sub_le hF1 hVtop ρ hball
    have hdist : dist u (hmem.toLp _) = ∫ x in K, |mollifyFun ρ volume f0 x - f0 x| := by
      rw [dist_eq_norm, L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u (hmem.toLp _), hu, hmem.coeFn_toLp,
        ae_restrict_mem hK.measurableSet] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs, abs_sub_comm]
      have : f0 x = F x := indicator_of_mem (hKΩ h4) _
      rw [this]
    rw [hdist]
    have hmono : ∫ x in K, |mollifyFun ρ volume f0 x - f0 x| ≤
        ∫ x in Ω', |mollifyFun ρ volume f0 x - f0 x| :=
      setIntegral_mono_set
        (((integrable_mollifyFun volume ρ hf0).sub hf0).abs.integrableOn)
        (Eventually.of_forall fun x ↦ abs_nonneg _) (Eventually.of_forall hKΩ')
    have h2 : η * (variation Ω F).toReal ≤ ε / (2 * (|M| + 1)) * |M| :=
      mul_le_mul (min_le_right _ _) (hVM.trans (le_abs_self M)) hV0 (by positivity)
    have h3 : ε / (2 * (|M| + 1)) * |M| ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg M]
    calc _ ≤ _ := hmono
      _ ≤ ρ.rOut * (variation Ω F).toReal := hest
      _ < ε := by rw [hρ]; linarith

end BV
