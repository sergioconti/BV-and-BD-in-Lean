/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Inequalities.SobolevPoincareBall

/-!
# Sets of finite perimeter and the relative isoperimetric inequality

The *perimeter* of a set `A` in the open set `Ω` is the total variation of its indicator function,
`P(A, Ω) = V(1_A, Ω)`. A measurable set has finite perimeter in `Ω` if `P(A, Ω) < ∞`.

## Main declarations

* `perimeter Ω A`, `HasFinitePerimeter Ω A`.
* `perimeter_compl`: `P(Aᶜ, Ω) = P(A, Ω)`.
* `relative_isoperimetric`: for `n = dim E ≥ 2`, `p = n/(n-1)` and a ball `B`,
  `min (|A ∩ B|, |B \ A|)^{1/p} ≤ C P(A, B)`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

variable (Ω : Opens E) in
/-- The perimeter of `A` in `Ω`: the total variation of the indicator function of `A`. -/
def perimeter (A : Set E) : ℝ≥0∞ := variation Ω (A.indicator fun _ ↦ (1 : ℝ))

variable (Ω : Opens E) in
/-- `A` has finite perimeter in `Ω`: it is measurable and `P(A, Ω) < ∞`. -/
def HasFinitePerimeter (A : Set E) : Prop := MeasurableSet A ∧ perimeter Ω A < ∞

theorem perimeter_mono {Ω Ω' : Opens E} (h : Ω' ≤ Ω) (A : Set E) :
    perimeter Ω' A ≤ perimeter Ω A :=
  variation_mono h _

theorem HasFinitePerimeter.mono {Ω Ω' : Opens E} {A : Set E} (hA : HasFinitePerimeter Ω A)
    (h : Ω' ≤ Ω) : HasFinitePerimeter Ω' A :=
  ⟨hA.1, (perimeter_mono h A).trans_lt hA.2⟩

theorem indicator_compl_eq (A : Set E) :
    Aᶜ.indicator (fun _ : E ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) + -(A.indicator fun _ ↦ (1 : ℝ)) := by
  ext x
  by_cases hx : x ∈ A <;> simp [hx]

theorem perimeter_compl_le {A : Set E} (hA : MeasurableSet A) (Ω : Opens E) :
    perimeter Ω Aᶜ ≤ perimeter Ω A := by
  have hi : LocallyIntegrableOn (A.indicator fun _ : E ↦ (1 : ℝ)) Ω :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hA).locallyIntegrableOn _
  unfold perimeter
  rw [indicator_compl_eq]
  refine (variation_add_le (locallyIntegrableOn_const _) hi.neg).trans ?_
  rw [variation_neg]
  have := variation_const Ω (1 : ℝ)
  simp only [this, zero_add, le_refl]

/-- The perimeter of the complement equals the perimeter. -/
theorem perimeter_compl {A : Set E} (hA : MeasurableSet A) (Ω : Opens E) :
    perimeter Ω Aᶜ = perimeter Ω A :=
  le_antisymm (perimeter_compl_le hA Ω) (by
    simpa using perimeter_compl_le hA.compl Ω)

theorem HasFinitePerimeter.compl {Ω : Opens E} {A : Set E} (hA : HasFinitePerimeter Ω A) :
    HasFinitePerimeter Ω Aᶜ :=
  ⟨hA.1.compl, by rw [perimeter_compl hA.1]; exact hA.2⟩

/-- Lower bound for the `L^p` norm of a function which is at least `1/2` in absolute value on a
set `S`. -/
theorem two_inv_mul_volume_rpow_le_eLpNorm {g : E → ℝ}
    {S : Set E} (hS : MeasurableSet S) (hpt : ∀ y ∈ S, 1 / 2 ≤ |g y|) {p : ℝ≥0} (hp0 : p ≠ 0) :
    2⁻¹ * volume S ^ (1 / (p : ℝ)) ≤ eLpNorm g p volume := by
  have h1 := eLpNorm_indicator_const (μ := volume) hS.nullMeasurableSet (p := (p : ℝ≥0∞))
    (c := (1 / 2 : ℝ)) (by exact_mod_cast hp0) ENNReal.coe_ne_top
  have h2 : eLpNorm (S.indicator fun _ ↦ (1 / 2 : ℝ)) p volume ≤ eLpNorm g p volume := by
    refine eLpNorm_mono_ae (aestronglyMeasurable_const.indicator hS)
      (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      exact hpt y hy
    · rw [indicator_of_notMem hy]; simp
  refine le_trans (le_of_eq ?_) h2
  rw [h1]
  have h3 : ‖(1 / 2 : ℝ)‖ₑ = 2⁻¹ := by
    rw [Real.eNorm_eq_ofReal (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [h3]
  simp [ENNReal.toReal]

/-- **Relative isoperimetric inequality.** Let `n = dim E ≥ 2`, `p = n/(n-1)`. There is `C`,
depending only on `E`, such that for every measurable `A` and every ball `B = B_r(x)`,
`min (|A ∩ B|, |B \ A|)^{1/p} ≤ C P(A, B)`. -/
theorem relative_isoperimetric {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {A : Set E}, MeasurableSet A → ∀ (x : E) {r : ℝ}, 0 < r →
      min (volume (A ∩ ball x r)) (volume (ball x r \ A)) ^ (1 / (p : ℝ)) ≤
        C * perimeter (⟨ball x r, isOpen_ball⟩ : Opens E) A := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_eLpNorm_sub_setAverage_ball_le (E := E) hp
  refine ⟨2 * (C₀ + 1), ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hC₀, by simp⟩),
    fun {A} hA x {r} hr ↦ ?_⟩
  set U : Opens E := ⟨ball x r, isOpen_ball⟩ with hU
  by_cases htop : perimeter U A = ∞
  · rw [htop, ENNReal.mul_top (by simp)]; exact le_top
  set f : E → ℝ := A.indicator fun _ ↦ (1 : ℝ) with hf
  have hfBV : MemBV U f := by
    refine ⟨?_, lt_top_iff_ne_top.2 htop⟩
    exact (integrableOn_const measure_ball_lt_top.ne).indicator hA
  have h := hC hfBV hr (subset_refl _)
  set θ : ℝ := ⨍ z in ball x r, f z with hθ
  have hp0 : p ≠ 0 := hp.symm.ne_zero
  set g : E → ℝ := (ball x r).indicator fun y ↦ f y - θ with hg
  have step : ∀ S : Set E, MeasurableSet S → (volume S ≥ min (volume (A ∩ ball x r))
      (volume (ball x r \ A))) → (∀ y ∈ S, 1 / 2 ≤ |g y|) →
      min (volume (A ∩ ball x r)) (volume (ball x r \ A)) ^ (1 / (p : ℝ)) ≤
        2 * (C₀ + 1) * perimeter U A := by
    intro S hS hvol hpt
    have h1 := two_inv_mul_volume_rpow_le_eLpNorm hS hpt hp0
    have h2 : min (volume (A ∩ ball x r)) (volume (ball x r \ A)) ^ (1 / (p : ℝ)) ≤
        volume S ^ (1 / (p : ℝ)) :=
      ENNReal.rpow_le_rpow hvol (by positivity)
    calc _ ≤ volume S ^ (1 / (p : ℝ)) := h2
      _ = 2 * (2⁻¹ * volume S ^ (1 / (p : ℝ))) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      _ ≤ 2 * (C₀ * perimeter U A) := by gcongr 2 * ?_; exact h1.trans h
      _ ≤ 2 * (C₀ + 1) * perimeter U A := by
          rw [mul_assoc]; gcongr; exact le_self_add
  by_cases hθ : θ ≤ 1 / 2
  · refine step (A ∩ ball x r) (hA.inter isOpen_ball.measurableSet) (min_le_left _ _) ?_
    intro y hy
    have : g y = 1 - θ := by
      simp only [hg, indicator_of_mem hy.2, hf, indicator_of_mem hy.1]
    rw [this, abs_of_nonneg (by linarith)]
    linarith
  · refine step (ball x r \ A) (isOpen_ball.measurableSet.diff hA) (min_le_right _ _) ?_
    intro y hy
    have : g y = -θ := by
      simp only [hg, indicator_of_mem hy.1, hf, indicator_of_notMem hy.2]
      ring
    rw [this, abs_neg, abs_of_nonneg (by linarith)]
    linarith

end BV
