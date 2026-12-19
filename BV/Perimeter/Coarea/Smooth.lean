/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Perimeter.FinitePerimeter
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The coarea inequality for smooth functions

For `u` smooth on `Ω`, `∫ P({u > t}, Ω) dt ≤ ∫_Ω ‖∇u‖`. The proof avoids Hausdorff measure: we
approximate `1_{u>t}` by `H_ε(u - t)` with `H_ε` a smooth ramp of width `ε`, use lower
semicontinuity of the variation, `V(H_ε(u-t), Ω) ≤ ∫_Ω H_ε'(u-t) ‖∇u‖`, and Tonelli:
`∫ H_ε'(u(x) - t) dt = 1`.

## Main declarations

* `ramp ε`: the smooth ramp `H_ε`.
* `exists_measurable_perimeter_superlevel_le`: the coarea inequality, with a measurable majorant of
  `t ↦ P({u > t}, Ω)`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

section Ramp

/-- A smooth ramp of width `ε`: `0` on `(-∞, 0]`, `1` on `[ε, ∞)`, monotone. -/
def ramp (ε s : ℝ) : ℝ := Real.smoothTransition (s / ε)

variable {ε : ℝ}

theorem contDiff_ramp (_hε : 0 < ε) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ramp ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)

theorem ramp_nonneg (s : ℝ) : 0 ≤ ramp ε s := Real.smoothTransition.nonneg _

theorem ramp_le_one (s : ℝ) : ramp ε s ≤ 1 := Real.smoothTransition.le_one _

theorem ramp_of_nonpos (hε : 0 < ε) {s : ℝ} (hs : s ≤ 0) : ramp ε s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hε.le)

theorem ramp_of_ge (hε : 0 < ε) {s : ℝ} (hs : ε ≤ s) : ramp ε s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hε).2 hs)

theorem monotone_ramp (hε : 0 < ε) : Monotone (ramp ε) := fun _ _ hab ↦
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hε.le)

theorem deriv_ramp_nonneg (hε : 0 < ε) (s : ℝ) : 0 ≤ deriv (ramp ε) s :=
  (monotone_ramp hε).deriv_nonneg

theorem hasDerivAt_ramp (hε : 0 < ε) (s : ℝ) : HasDerivAt (ramp ε) (deriv (ramp ε) s) s :=
  ((contDiff_ramp hε).differentiable (by simp) s).hasDerivAt

theorem continuous_deriv_ramp (hε : 0 < ε) : Continuous (deriv (ramp ε)) :=
  (contDiff_ramp hε).continuous_deriv (by simp)

theorem deriv_ramp_eq_zero_of_not_mem (hε : 0 < ε) {s : ℝ} (hs : s ∉ Icc 0 ε) :
    deriv (ramp ε) s = 0 := by
  rcases not_and_or.1 hs with h | h
  · have : (ramp ε) =ᶠ[nhds s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy using ramp_of_nonpos hε hy.le
    rw [this.deriv_eq]; simp
  · have : (ramp ε) =ᶠ[nhds s] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy using ramp_of_ge hε hy.le
    rw [this.deriv_eq]; simp

theorem integrable_deriv_ramp (hε : 0 < ε) : Integrable (deriv (ramp ε)) := by
  refine (continuous_deriv_ramp hε).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := ε)) fun s hs ↦ ?_
  exact deriv_ramp_eq_zero_of_not_mem hε hs

theorem integral_deriv_ramp (hε : 0 < ε) : ∫ s, deriv (ramp ε) s = 1 := by
  have h0 : Filter.Tendsto (ramp ε) Filter.atBot (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_le_atBot 0] with y hy using (ramp_of_nonpos hε hy).symm)
  have h1 : Filter.Tendsto (ramp ε) Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop ε] with y hy using (ramp_of_ge hε hy).symm)
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_ramp hε) (integrable_deriv_ramp hε) h0 h1]
  norm_num

theorem lintegral_deriv_ramp_sub (hε : 0 < ε) (a : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (deriv (ramp ε) (a - t)) = 1 := by
  have hm : Measurable fun s ↦ ENNReal.ofReal (deriv (ramp ε) s) :=
    (continuous_deriv_ramp hε).measurable.ennreal_ofReal
  rw [(Measure.measurePreserving_sub_left volume a).lintegral_comp hm,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_deriv_ramp hε)
      (Eventually.of_forall (deriv_ramp_nonneg hε)), integral_deriv_ramp hε]
  simp

end Ramp

section Main

variable {u : E → ℝ} {Ω : Opens E}

theorem variation_ramp_comp_le {ε : ℝ} (hε : 0 < ε)
    (hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u Ω) (t : ℝ) :
    variation Ω (fun x ↦ ramp ε (u x - t)) ≤
      ∫⁻ x in Ω, ENNReal.ofReal (deriv (ramp ε) (u x - t)) * ‖fderiv ℝ u x‖ₑ := by
  have hc : ContDiffOn ℝ 1 (fun x ↦ ramp ε (u x - t)) Ω :=
    ((contDiff_ramp hε).of_le (by simp)).comp_contDiffOn
      ((hu.of_le (by simp)).sub contDiffOn_const)
  refine (variation_le_lintegral_enorm_fderiv_of_contDiffOn hc).trans (le_of_eq ?_)
  refine setLIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
  have hux : HasFDerivAt u (fderiv ℝ u x) x :=
    ((hu.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h := (hasDerivAt_ramp hε (u x - t)).comp_hasFDerivAt x (hux.sub_const t)
  rw [show fderiv ℝ (fun x ↦ ramp ε (u x - t)) x = _ from h.fderiv, eNorm_smul,
    Real.eNorm_eq_ofReal (deriv_ramp_nonneg hε _)]

theorem tendsto_ramp_sub {t : ℝ} {x : E} (hx : u x ≠ t) :
    Filter.Tendsto (fun j : ℕ ↦ ramp (1 / ((j : ℝ) + 1)) (u x - t)) Filter.atTop
      (nhds ({y | t < u y}.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  have hpos (j : ℕ) : 0 < 1 / ((j : ℝ) + 1) := by positivity
  rcases lt_or_gt_of_ne hx with h | h
  · have : x ∉ {y | t < u y} := by
      simp only [mem_ofPred_eq, not_lt]; exact h.le
    rw [indicator_of_notMem this]
    exact tendsto_const_nhds.congr fun j ↦ (ramp_of_nonpos (hpos j) (by linarith)).symm
  · have : x ∈ {y | t < u y} := h
    rw [indicator_of_mem this]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n] with j hj
    refine (ramp_of_ge (hpos j) ?_).symm
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
    linarith

theorem perimeter_superlevel_le_liminf (hum : Measurable u)
    (hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u Ω) {t : ℝ}
    (ht : volume ({x | u x = t} ∩ (Ω : Set E)) = 0) :
    perimeter Ω {x | t < u x} ≤ liminf (fun j : ℕ ↦ ∫⁻ x in Ω,
      ENNReal.ofReal (deriv (ramp (1 / ((j : ℝ) + 1))) (u x - t)) * ‖fderiv ℝ u x‖ₑ)
        Filter.atTop := by
  have hpos (j : ℕ) : 0 < 1 / ((j : ℝ) + 1) := by positivity
  refine le_trans ?_ (liminf_le_liminf (Eventually.of_forall fun j ↦
    variation_ramp_comp_le (hpos j) hu t))
  refine variation_le_liminf (l := Filter.atTop)
    (fk := fun (j : ℕ) x ↦ ramp (1 / ((j : ℝ) + 1)) (u x - t)) fun ψ ↦ ?_
  have hae : ∀ᵐ x, x ∉ {x | u x = t} ∩ (Ω : Set E) := measure_eq_zero_iff_ae_notMem.1 ht
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ x‖) (fun j ↦ ?_)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm (fun j ↦ ?_) ?_
  · exact ((((contDiff_ramp (hpos j)).continuous.measurable.comp (hum.sub_const t)).mul
      ψ.continuous.measurable)).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_of_nonneg (ramp_nonneg _)]; exact ramp_le_one _)
  · filter_upwards [hae] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · have hne : u x ≠ t := fun h ↦ hx ⟨h, hxΩ⟩
      exact (tendsto_ramp_sub hne).mul_const (ψ x)
    · rw [show ψ x = 0 from ψ.zero_on_compl hxΩ]
      simp only [mul_zero]
      exact tendsto_const_nhds

/-- The slice integrals `W_ε(t) = ∫_Ω H_ε'(u - t) ‖∇u‖` are measurable in `t`. -/
theorem measurable_lintegral_ramp (hum : Measurable u) {ε : ℝ} (hε : 0 < ε) :
    Measurable fun t : ℝ ↦ ∫⁻ x in Ω,
      ENNReal.ofReal (deriv (ramp ε) (u x - t)) * ‖fderiv ℝ u x‖ₑ := by
  refine Measurable.lintegral_prod_right'
    (f := fun p : ℝ × E ↦ ENNReal.ofReal (deriv (ramp ε) (u p.2 - p.1)) * ‖fderiv ℝ u p.2‖ₑ) ?_
  exact (((continuous_deriv_ramp hε).measurable.comp
    ((hum.comp measurable_snd).sub measurable_fst)).ennreal_ofReal).mul
      ((measurable_fderiv ℝ u).comp measurable_snd).eNorm

theorem lintegral_lintegral_ramp (hum : Measurable u) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ t : ℝ, ∫⁻ x in Ω, ENNReal.ofReal (deriv (ramp ε) (u x - t)) * ‖fderiv ℝ u x‖ₑ =
      ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ := by
  have hF : Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦
      ENNReal.ofReal (deriv (ramp ε) (u x - t)) * ‖fderiv ℝ u x‖ₑ) :=
    (((continuous_deriv_ramp hε).measurable.comp
      ((hum.comp measurable_snd).sub measurable_fst)).ennreal_ofReal).mul
        ((measurable_fderiv ℝ u).comp measurable_snd).eNorm
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (deriv (ramp ε) (u x - t)) :=
    ((continuous_deriv_ramp hε).measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [lintegral_mul_const _ hm, lintegral_deriv_ramp_sub hε, one_mul]

end Main

/-- **Coarea inequality for smooth functions**, in a form that allows Fatou's lemma: there is a
measurable majorant `Q` of `t ↦ P({u > t}, Ω)` (a.e.) with `∫ Q ≤ ∫_Ω ‖∇u‖`. -/
theorem exists_measurable_perimeter_superlevel_le {u : E → ℝ} {Ω : Opens E} (hum : Measurable u)
    (hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u Ω) :
    ∃ Q : ℝ → ℝ≥0∞, Measurable Q ∧ (∀ᵐ t : ℝ, perimeter Ω {x | t < u x} ≤ Q t) ∧
      ∫⁻ t, Q t ≤ ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ := by
  have hpos (j : ℕ) : 0 < 1 / ((j : ℝ) + 1) := by positivity
  set W : ℕ → ℝ → ℝ≥0∞ := fun j t ↦ ∫⁻ x in Ω,
    ENNReal.ofReal (deriv (ramp (1 / ((j : ℝ) + 1))) (u x - t)) * ‖fderiv ℝ u x‖ₑ with hW
  have hWm : ∀ j, Measurable (W j) := fun j ↦ measurable_lintegral_ramp hum (hpos j)
  refine ⟨fun t ↦ liminf (fun j ↦ W j t) Filter.atTop, Measurable.liminf hWm, ?_, ?_⟩
  · have hcount := Measure.countable_meas_level_set_pos (μ := volume.restrict (Ω : Set E)) hum
    filter_upwards [hcount.ae_notMem (volume : Measure ℝ)] with t ht
    refine perimeter_superlevel_le_liminf hum hu ?_
    have : (volume.restrict (Ω : Set E)) {a | u a = t} = 0 := by
      simpa using ht
    rwa [show {a | u a = t} = u ⁻¹' {t} from rfl,
      Measure.restrict_apply (hum (measurableSet_singleton t))] at this
  · refine (lintegral_liminf_le hWm).trans (le_of_eq ?_)
    have : (fun j : ℕ ↦ ∫⁻ t, W j t) = fun _ ↦ ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ :=
      funext fun j ↦ lintegral_lintegral_ramp hum (hpos j)
    rw [this, Filter.liminf_const]

end BV
