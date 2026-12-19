/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Federer

/-!
# The lower and upper approximate levels `α`, `β`

For `T ⊆ ℝ` and `f : E → ℝ`, `levelAlpha T f x` is the supremum of the levels `t ∈ T` for which
`{f > t}` has density `1` at `x`, and `levelBeta T f x` is the infimum of those with density `0`.

## Main declarations

* `levelAlpha`, `levelBeta`: the levels `α`, `β`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

/-- `sup {t ∈ T : {f > t} has density 1 at x}`. -/
def levelAlpha (T : Set ℝ) (f : E → ℝ) (x : E) : ℝ :=
  sSup {t | t ∈ T ∧ HasDensity 1 {y | t < f y} x}

/-- `inf {t ∈ T : {f > t} has density 0 at x}`. -/
def levelBeta (T : Set ℝ) (f : E → ℝ) (x : E) : ℝ :=
  sInf {t | t ∈ T ∧ HasDensity 0 {y | t < f y} x}

end BV
