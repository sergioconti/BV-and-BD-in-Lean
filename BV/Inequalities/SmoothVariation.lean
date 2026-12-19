/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Inequalities.SobolevInequality

/-!
# The variation of a smooth function dominates the integral of its gradient

If `u` is smooth on `E` and `K ⊆ Ω` is compact, then `∫_{int K} ‖∇u‖ ≤ V(u, Ω)`.

## Main declarations

* `lintegral_enorm_fderiv_le_variation_of_contDiff`: the inequality above.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

theorem lintegral_enorm_fderiv_le_variation_of_contDiff {u : E → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) {Ω : Opens E} {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∫⁻ x in interior K, ‖fderiv ℝ u x‖ₑ ≤ variation Ω u := by
  obtain ⟨χ, -, hχ1, hχt⟩ := exists_cutoff (Ω := Ω) hK Ω.isOpen hKΩ le_rfl
  let θ : 𝓓(Ω, ℝ) := ⟨fun x ↦ χ x * u x, χ.contDiff.mul hu,
    χ.hasCompactSupport.mul_right, (tsupport_mul_subset_left).trans χ.tsupport_subset⟩
  set U : Opens E := ⟨interior K, isOpen_interior⟩ with hU
  have hUΩ : U ≤ Ω := fun x hx ↦ hKΩ (interior_subset hx)
  have hθu : ∀ x ∈ interior K, θ x = u x := fun x hx ↦ by
    change χ x * u x = u x
    rw [hχ1 x (interior_subset hx), one_mul]
  have hθ := (TestFunction.isW11 θ).memBV
  have h0 : MemBV Ω (0 : E → ℝ) := by simpa using hθ.sub hθ
  have h := h0.variation_sub_testFunction_eq θ hUΩ
  rw [zero_sub, variation_neg] at h
  have e1 : ∫⁻ x in interior K, ‖fderiv ℝ u x‖ₑ ≤
      ∫⁻ x in Subtype.val ⁻¹' ((U : Opens E) : Set E),
        ‖derivDensity Ω (0 : E → ℝ) x - fderiv ℝ θ x‖ₑ ∂(Opens.leb Ω) := by
    have hd : ∀ x ∈ interior K, fderiv ℝ u x = fderiv ℝ θ x := fun x hx ↦
      (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
        fun y hy ↦ (hθu y hy).symm))
    have hm : MeasurableSet (Subtype.val ⁻¹' (interior K) : Set Ω) :=
      measurable_subtype_coe isOpen_interior.measurableSet
    have hae : ∀ᵐ x ∂(Opens.leb Ω), x ∈ (Subtype.val ⁻¹' (interior K) : Set Ω) →
        ‖fderiv ℝ u x‖ₑ = ‖derivDensity Ω (0 : E → ℝ) x - fderiv ℝ θ x‖ₑ := by
      filter_upwards [derivDensity_zero Ω] with x hx hxK
      simp only [hx, zero_sub, eNorm_neg]
      rw [hd x hxK]
    change _ ≤ ∫⁻ x in Subtype.val ⁻¹' (interior K), _ ∂(Opens.leb Ω)
    rw [← setLIntegral_congr_fun_ae hm hae, ← lintegral_indicator hm]
    have h2 : ∫⁻ x : Ω, (interior K).indicator (fun x ↦ ‖fderiv ℝ u x‖ₑ) x.val ∂(Opens.leb Ω) =
        ∫⁻ x in (Ω : Set E), (interior K).indicator (fun x ↦ ‖fderiv ℝ u x‖ₑ) x :=
      lintegral_subtype_comap (μ := (volume : Measure E)) Ω.isOpen.measurableSet
        ((interior K).indicator fun x ↦ ‖fderiv ℝ u x‖ₑ)
    have h3 : (fun x : Ω ↦ (Subtype.val ⁻¹' (interior K) : Set Ω).indicator
        (fun x : Ω ↦ ‖fderiv ℝ u x.val‖ₑ) x) =
        fun x : Ω ↦ (interior K).indicator (fun x ↦ ‖fderiv ℝ u x‖ₑ) x.val := by
      ext x
      by_cases hx : x.val ∈ interior K <;> simp [Set.indicator, hx]
    rw [h3, h2, lintegral_indicator isOpen_interior.measurableSet,
      Measure.restrict_restrict isOpen_interior.measurableSet,
      inter_eq_left.2 ((interior_subset).trans hKΩ)]
  have e2 : variation U (⇑θ) = variation U u :=
    variation_congr_ae ((ae_restrict_iff' U.isOpen.measurableSet).2
      (Eventually.of_forall hθu))
  calc ∫⁻ x in interior K, ‖fderiv ℝ u x‖ₑ ≤ variation U (⇑θ) := by
        rw [h]
        exact e1.trans le_self_add
    _ = variation U u := e2
    _ ≤ variation Ω u := variation_mono hUΩ u

end BV
