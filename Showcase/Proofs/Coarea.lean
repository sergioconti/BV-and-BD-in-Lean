/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Showcase.Bridge

/-!
# Showcase: coarea formula and relative isoperimetric inequality

Proofs of `Showcase.CoareaStatement` and `Showcase.RelativeIsoperimetricStatement` from the
library `BV`.

## Main declarations

* `Showcase.coareaStatement`
* `Showcase.relativeIsoperimetricStatement`
* `Showcase.one_div_conjExponent`: `1 / p' = (n - 1) / n`.
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal Distributions

noncomputable section

namespace Showcase

/-- **Coarea formula** in plain Mathlib, from
`BV.Euclidean.variation_eq_lintegral_perimeter_superlevel`. -/
theorem coareaStatement : CoareaStatement := by
  intro n Ω f hΩ hf hfi
  rw [totalVariation_eq_variation hΩ]
  simp_rw [perimeter_eq hΩ]
  exact BV.Euclidean.variation_eq_lintegral_perimeter_superlevel (Ω := ⟨Ω, hΩ⟩) hf hfi

/-- `1 / p' = (n - 1) / n` for the Sobolev exponent `p' = n / (n - 1)`. -/
theorem one_div_conjExponent {n : ℕ} (hn : 2 ≤ n) :
    1 / ((NNReal.conjExponent n : NNReal) : ℝ) = ((n : ℝ) - 1) / n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : NNReal) ≤ (n : NNReal) := by exact_mod_cast (by omega : 1 ≤ n)
  rw [NNReal.conjExponent, NNReal.coe_div, NNReal.coe_sub h1]
  push_cast
  rw [one_div_div]

/-- **Relative isoperimetric inequality** in plain Mathlib, from
`BV.Euclidean.relative_isoperimetric`. -/
theorem relativeIsoperimetricStatement : RelativeIsoperimetricStatement := by
  intro n hn
  obtain ⟨C, hC, h⟩ := BV.Euclidean.relative_isoperimetric hn
  refine ⟨C, hC.lt_top, fun E x r hE hr ↦ ?_⟩
  rw [perimeter_eq isOpen_ball, ← one_div_conjExponent hn]
  exact h hE x hr


end Showcase
