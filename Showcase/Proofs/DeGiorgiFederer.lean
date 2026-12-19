/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Showcase.Bridge

/-!
# Showcase: De Giorgi's structure theorem, Federer's theorem, Gauss–Green

Proof of `Showcase.DeGiorgiFedererStatement` from the library `BV`.

## Main declarations

* `Showcase.mem_densityHalf_iff`: the points of density `1/2` (ratio in `ℝ≥0∞`) are those where
  the library's `BV.HasDensity (1 / 2)` (ratio in `ℝ`) holds.
* `Showcase.deGiorgiFedererStatement`
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal Distributions

noncomputable section

namespace Showcase

variable {n : ℕ}

/-- The points of density `1/2` of `Showcase.densityHalf` (ratio of measures in `ℝ≥0∞`) are
those of the library's `BV.HasDensity (1 / 2)` (ratio of the real parts). -/
theorem mem_densityHalf_iff (E : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ densityHalf E ↔ BV.HasDensity (1 / 2) E x := by
  set g : ℝ → ℝ≥0∞ := fun r ↦ volume (E ∩ ball x r) / volume (ball x r) with hg
  have hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ), g r ≠ ∞ := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ENNReal.div_ne_top ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
      (measure_ball_pos _ _ hr).ne'
  have hreal : ∀ᶠ r in 𝓝[>] (0 : ℝ), (g r).toReal = BV.volRatio E x r := by
    filter_upwards with r
    rw [hg, ENNReal.toReal_div]; rfl
  have half : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
  constructor
  · intro h
    have := (ENNReal.tendsto_toReal (by simp)).comp h
    rw [half] at this
    exact this.congr' hreal
  · intro h
    have := ENNReal.tendsto_ofReal (h : Tendsto (BV.volRatio E x) _ _)
    rw [show ENNReal.ofReal (1 / 2) = 1 / 2 by simp] at this
    refine this.congr' ?_
    filter_upwards [hfin, hreal] with r h1 h2
    rw [← h2, ENNReal.ofReal_toReal h1]

theorem deGiorgiFedererStatement : DeGiorgiFedererStatement := by
  intro n Ω E hn hΩ hE hvol hper
  set U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩ with hU
  set f : EuclideanSpace ℝ (Fin n) → ℝ := E.indicator fun _ ↦ 1 with hf
  have hfm : Measurable f := measurable_const.indicator hE
  have hBV : BV.MemBV U f := by
    refine (isBV_iff hΩ f).1 ⟨?_, hper⟩
    refine (integrable_indicator_iff hE).2 ?_
    refine integrableOn_const ?_
    rw [Measure.restrict_apply hE]
    exact hvol.ne
  obtain ⟨⟨ν, -, -, hνm, hν1, hνφ⟩, hmass⟩ := exists_isDerivMeasure (by omega) hΩ hfm hBV
  obtain ⟨hsub, hnull⟩ := BV.Euclidean.federer hn hE hBV
  have hS : {x | x ∈ (U : Set (EuclideanSpace ℝ (Fin n))) ∧ BV.HasDensity (1 / 2) E x} =
      Ω ∩ densityHalf E := by
    ext x; simp [mem_densityHalf_iff, hU]
  rw [hS] at hsub hnull
  have hae : (Ω ∩ densityHalf E : Set _) =ᵐ[(BV.normalizedHausdorff _ (n - 1))]
      BV.reducedBoundary U f :=
    (ae_subset.2 hnull).antisymm hsub.eventuallySubset
  have hpush := BV.Euclidean.varPush_eq_restrict hn hE hBV
  rw [euclideanHausdorffMeasure_eq]
  refine ⟨?_, fun x ↦ -ν x, hνm.neg, fun x ↦ by rw [norm_neg, hν1], fun φ hφ ↦ ?_⟩
  · rw [measure_congr hae, perimeter_eq hΩ, BV.perimeter, ← hmass, hpush,
      Measure.restrict_apply_univ]
  · have h := hνφ φ hφ
    rw [hpush] at h
    rw [setIntegral_congr_set hae]
    simp only [inner_neg_right, integral_neg]
    rw [← h, ← integral_indicator hE]
    congr 1 with x
    by_cases hx : x ∈ E <;> simp [hf, hx]

end Showcase
