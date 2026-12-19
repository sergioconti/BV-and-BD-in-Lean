/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Decomposition.LebesgueDecomposition

/-!
# `W^{1,1} ⊆ BV` with absolutely continuous derivative

A function `f ∈ L¹(Ω)` with weak directional derivatives in `L¹(Ω)` is of bounded variation, its
derivative measure is absolutely continuous (`D_v f = g_v dx`), so `D^s f = 0`. (`IsW11.isSBV`,
i.e. `W^{1,1} ⊆ SBV`, is in `BV.Decomposition.CantorPart`.)

## Main declarations

* `IsW11 Ω f`: `f ∈ W^{1,1}(Ω)`; `isW11_iff_integral`: in terms of integrals.
* `IsW11.memBV`, `IsW11.derivSing_eq_zero`.
-/

open MeasureTheory Distribution TopologicalSpace Set LineDeriv
open scoped Distributions ENNReal
open TestFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

variable (Ω) in
/-- `f ∈ W^{1,1}(Ω)`: `f` and all its weak directional derivatives are integrable on `Ω`. -/
def IsW11 (f : E → ℝ) : Prop :=
  IntegrableOn f Ω ∧ ∀ v : E, ∃ g : E → ℝ, IntegrableOn g Ω ∧ HasWeakLineDeriv Ω f v g

section Divergence

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- Integration by parts for a field `Φ`, given weak derivatives along the basis. -/
theorem integral_mul_divCLM_eq_of_hasWeakLineDeriv {f : E → ℝ}
    {g : Fin (Module.finrank ℝ E) → E → ℝ} (hf : LocallyIntegrableOn f Ω)
    (hg : ∀ i, HasWeakLineDeriv Ω f (Module.finBasis ℝ E i) (g i)) (Φ : 𝓓(Ω, E)) :
    ∫ x, f x * divCLM Φ x = -∑ i, ∫ x, finBasisCoord E i (Φ x) * g i x := by
  set φ : Fin (Module.finrank ℝ E) → 𝓓(Ω, ℝ) := fun i ↦ postcompCLM (finBasisCoord E i) Φ with hφ
  have hdiv (x : E) : divCLM Φ x = ∑ i, (∂_{Module.finBasis ℝ E i} (φ i)) x := by
    conv_lhs => rw [Φ.eq_sum_finBasis]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ divCLM_postcompCLM_toSpanSingleton (φ i) _ x
  have hint (i) : Integrable (fun x ↦ (∂_{Module.finBasis ℝ E i} (φ i)) x * f x) := by
    simpa only [smul_eq_mul] using (∂_{Module.finBasis ℝ E i} (φ i)).integrable_smul hf
  simp_rw [hdiv, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ by simpa [mul_comm] using hint i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := ((hasWeakLineDeriv_iff.1 (hg i)).2.2) (φ i)
  simp only [smul_eq_mul] at this
  simp_rw [mul_comm (f _)]
  rw [this]
  simp [hφ]

end Divergence

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- **`W^{1,1}(Ω) ⊆ BV(Ω)`.** -/
theorem IsW11.memBV {f : E → ℝ} (hf : IsW11 Ω f) : MemBV Ω f := by
  choose g hgi hgw using hf.2
  refine ⟨hf.1, ?_⟩
  set C : ℝ := ∑ i, ‖finBasisCoord E i‖ * ∫ x in Ω, |g (Module.finBasis ℝ E i) x| with hC
  have hbound : ∀ Φ : 𝓓(Ω, E), (∀ x, ‖Φ x‖ ≤ 1) → ∫ x, f x * divCLM Φ x ≤ C := by
    intro Φ hΦ
    rw [integral_mul_divCLM_eq_of_hasWeakLineDeriv hf.1.locallyIntegrableOn
      (fun i ↦ hgw (Module.finBasis ℝ E i)) Φ]
    refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E))
      (fun x hx ↦ by simp [Φ.zero_on_compl hx]), ← Real.norm_eq_abs]
    calc ‖∫ x in Ω, finBasisCoord E i (Φ x) * g (Module.finBasis ℝ E i) x‖
        ≤ ∫ x in Ω, ‖finBasisCoord E i‖ * |g (Module.finBasis ℝ E i) x| :=
          norm_integral_le_of_norm_le ((hgi _).abs.const_mul _) (ae_of_all _ fun x ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            calc |finBasisCoord E i (Φ x)| * |g (Module.finBasis ℝ E i) x|
                ≤ ‖finBasisCoord E i‖ * |g (Module.finBasis ℝ E i) x| := by
                  gcongr
                  rw [← Real.norm_eq_abs]
                  exact ((finBasisCoord E i).le_opNorm (Φ x)).trans
                    (by simpa using mul_le_mul_of_nonneg_left (hΦ x) (norm_nonneg _))
              _ = _ := rfl)
      _ = _ := integral_const_mul _ _
  exact (variation_le_iff.2 fun Φ hΦ ↦ ENNReal.ofReal_le_ofReal (hbound Φ hΦ)).trans_lt
    ENNReal.ofReal_lt_top

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  in
/-- Integrating a bounded continuous function against the positive and negative parts of a
density. -/
theorem integral_withDensity_ofReal_sub {α : Type*} [MeasurableSpace α] {m : Measure α}
    {G ψ : α → ℝ} (hG : Integrable G m) (hψm : AEStronglyMeasurable ψ m) {C : ℝ}
    (hψ : ∀ x, ‖ψ x‖ ≤ C) :
    ∫ x, ψ x ∂(m.withDensity fun x ↦ ENNReal.ofReal (G x)) -
      ∫ x, ψ x ∂(m.withDensity fun x ↦ ENNReal.ofReal (-G x)) = ∫ x, G x * ψ x ∂m := by
  have hm1 : AEMeasurable (fun x ↦ ENNReal.ofReal (G x)) m := hG.aemeasurable.ennreal_ofReal
  have hm2 : AEMeasurable (fun x ↦ ENNReal.ofReal (-G x)) m :=
    hG.neg.aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm1
      (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hm2
      (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
  have h1 : Integrable (fun x ↦ (ENNReal.ofReal (G x)).toReal • ψ x) m := by
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    exact (hG.pos_part).mul_bdd hψm (ae_of_all _ hψ)
  have h2 : Integrable (fun x ↦ (ENNReal.ofReal (-G x)).toReal • ψ x) m := by
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    exact (hG.neg.pos_part).mul_bdd hψm (ae_of_all _ hψ)
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal', smul_eq_mul, ← sub_mul]
  rcases le_total 0 (G x) with h | h
  · simp [h]
  · simp [h]

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- **For Sobolev functions `D_v f = g_v dx`.** -/
theorem IsW11.lineDerivMeasure_eq_withDensityᵥ {f : E → ℝ} (hf : IsW11 Ω f) {g : E → ℝ}
    (hgi : IntegrableOn g Ω) {v : E} (hg : HasWeakLineDeriv Ω f v g) :
    lineDerivMeasure Ω f v = (Opens.leb Ω).withDensityᵥ (fun x : Ω ↦ g x) := by
  have hG : Integrable (fun x : Ω ↦ g x) (Opens.leb Ω) :=
    (integrableOn_iff_comap_subtypeVal Ω.isOpen.measurableSet).1 hgi
  have := isFiniteMeasure_withDensity_ofReal hG.2
  have := isFiniteMeasure_withDensity_ofReal hG.neg.2
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hG]
  refine hf.memBV.lineDerivMeasure_eq v fun φ ↦ ?_
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  rw [hg.eq_ofFun, ofFun_apply hg.locallyIntegrableOn_deriv,
    integral_withDensity_ofReal_sub (ψ := fun x : Ω ↦ φ x) hG
      ((φ.continuous.comp continuous_subtype_val).aestronglyMeasurable) (fun x ↦ hC x)]
  have := integral_subtype_comap (μ := (volume : Measure E)) Ω.isOpen.measurableSet
    (fun x ↦ g x * φ x)
  refine Eq.trans ?_ this.symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E)) (fun x hx ↦ by
    simp [φ.zero_on_compl hx])]
  exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by simp [mul_comm]

/-- **The singular part of the derivative of a Sobolev function vanishes**: `D^s f = 0`. -/
theorem IsW11.derivSing_eq_zero {f : E → ℝ} (hf : IsW11 Ω f) : derivSing Ω f = 0 := by
  refine VectorMeasure.ext fun A hA ↦ ?_
  refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ E).ext fun i ↦ ?_)
  obtain ⟨g, hgi, hg⟩ := hf.2 (Module.finBasis ℝ E i)
  change derivSing Ω f A (Module.finBasis ℝ E i) = 0
  rw [derivSing_apply_apply f hA]
  have h := hf.lineDerivMeasure_eq_withDensityᵥ hgi hg
  have := SignedMeasure.eq_singularPart (0 : SignedMeasure Ω) (fun x : Ω ↦ g x)
    (μ := Opens.leb Ω) (s := lineDerivMeasure Ω f (Module.finBasis ℝ E i))
    VectorMeasure.MutuallySingular.zero_left (by rw [zero_add]; exact h)
  rw [← this]
  rfl

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- **`W^{1,1}(Ω)` in terms of integrals**: `f ∈ L¹(Ω)` and for each `v` there is `g ∈ L¹(Ω)`
with `∫ f ∂_v ψ = -∫ g ψ` for all test functions `ψ`. -/
theorem isW11_iff_integral (f : E → ℝ) :
    IsW11 Ω f ↔ IntegrableOn f Ω ∧ ∀ v : E, ∃ g : E → ℝ, IntegrableOn g Ω ∧
      ∀ ψ : 𝓓(Ω, ℝ), ∫ x, f x * lineDeriv ℝ ψ x v = -∫ x, g x * ψ x := by
  refine and_congr_right fun hf ↦ forall_congr' fun v ↦ exists_congr fun g ↦
    and_congr_right fun hg ↦ ?_
  rw [hasWeakLineDeriv_iff]
  simp only [hf.locallyIntegrableOn, hg.locallyIntegrableOn, true_and, smul_eq_mul,
    TestFunction.lineDerivOp_apply_eq_lineDeriv, mul_comm (f _), mul_comm (g _)]

end BV
