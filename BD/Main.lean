/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.KornPoincare
import BD.Semicontinuity
import BD.JumpSet

/-!
# Main results of the library `BD`

Functions of bounded deformation on `ℝⁿ = E n = EuclideanSpace ℝ (Fin n)`. For `u : ℝⁿ → ℝⁿ` and an
open set `Ω`, `strainMeasure Ω u` is the total variation `|Eu|` (Frobenius norm) of the symmetrized
distributional derivative `Eu = (Du + Duᵀ)/2` in `Ω`, as a measure on `ℝⁿ` vanishing outside `Ω`;
`InBD Ω u` means `u ∈ L¹(Ω; ℝⁿ)` and `|Eu|(Ω) < ∞`, and `InBDloc Ω u` is the local version. The
definitions are in `BD/Defs.lean`. Hausdorff measure is Mathlib's `μH[n - 1]` (not normalized; only
null sets and estimates up to constants occur).

This file restates the headline theorems, as a list for libraries that use this one; the proofs are
references to the files where they are proved.

## Main declarations

* `BD.Main.korn_poincare`: Korn–Poincaré inequality on balls.
* `BD.Main.lowerSemicontinuous`: lower semicontinuity of `|Eu|` under `L¹` convergence.
* `BD.Main.strainMeasure_eq_zero_of_hausdorff`: `|Eu|` vanishes on `ℋ^{n-1}`-null sets.
* `BD.Main.strainMeasure_eq_zero_of_projection`: `|Eu|` vanishes on sets whose projections onto
  `ξ^⊥` are `ℋ^{n-1}`-null for a dense set of directions `ξ`.
* `BD.Main.hausdorffMeasure_le_strainMeasure`: `ε ℋ^{n-1}(Z) ≤ 8^{n-1} |Eu|(Z)` where the upper
  `(n-1)`-density of `|Eu|` exceeds `ε`.
* `BD.Main.hausdorffMeasure_densitySet_diff_jumpSet`: `ℋ^{n-1}(Θ_u ∖ J_u) = 0` (Kohn; Ambrosio,
  Coscia and Dal Maso, Proposition 3.5).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace BD.Main

/-- **Korn–Poincaré inequality on balls**: there is an infinitesimal rigid motion `ρ` with
`∫_{B_t(z)} |u - ρ| dx ≤ C t |Eu|(B_t(z))`, `C` depending only on `n`. The proof is direct: no
compactness argument and no Korn inequality in `L^p` (`BD/KornPoincare.lean`). -/
theorem korn_poincare (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ≥0, ∀ (z : E n) (t : ℝ), 0 < t → ∀ u : E n → E n, InBD (ball z t) u →
      ∃ ρ : E n → E n, IsRigid ρ ∧
        ∫⁻ y in ball z t, ‖u y - ρ y‖ₑ ≤
          C * ENNReal.ofReal t * strainMeasure (ball z t) u univ :=
  BD.korn_poincare n (by omega)

variable {n : ℕ} {Ω : Set (E n)}

/-- **Lower semicontinuity**: if `u_k → v` in `L¹(Ω)` and `liminf |Eu_k|(Ω) < ∞`, then
`v ∈ BD(Ω)` and `|Ev|(U) ≤ liminf |Eu_k|(U)` for every open set `U`. -/
theorem lowerSemicontinuous {u : ℕ → E n → E n} {v : E n → E n} (hΩ : IsOpen Ω)
    (hu : ∀ k, InBD Ω (u k)) (hv : IntegrableOn v Ω)
    (hlim : Tendsto (fun k ↦ ∫⁻ x in Ω, ‖u k x - v x‖ₑ) atTop (𝓝 0))
    (hb : liminf (fun k ↦ strainMeasure Ω (u k) univ) atTop < ⊤) :
    InBD Ω v ∧ ∀ U, IsOpen U →
      strainMeasure Ω v U ≤ liminf (fun k ↦ strainMeasure Ω (u k) U) atTop :=
  lowerSemicontinuous_strainMeasure hΩ hu hv hlim hb

/-- **`|Eu|` vanishes on `ℋ^{n-1}`-null sets.** -/
theorem strainMeasure_eq_zero_of_hausdorff (hn : 2 ≤ n) {u : E n → E n} (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) {N : Set (E n)} (hN : μH[(n : ℝ) - 1] N = 0) :
    strainMeasure Ω u N = 0 :=
  hu.strainMeasure_eq_zero_of_hausdorff hn hΩ hN

/-- **`|Eu|` vanishes on sets with null projections**: if the orthogonal projections of a Borel set
`P` onto `ξ^⊥` are `ℋ^{n-1}`-null for all `ξ` in a dense set, then `|Eu|(P) = 0`. -/
theorem strainMeasure_eq_zero_of_projection (hn : 2 ≤ n) {u : E n → E n} (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) {P : Set (E n)} (hP : MeasurableSet P) {D : Set (E n)} (hD : Dense D)
    (h : ∀ ξ ∈ D, μH[(n : ℝ) - 1] ((fun x ↦ x - (inner ℝ ξ x / ‖ξ‖ ^ 2) • ξ) '' P) = 0) :
    strainMeasure Ω u P = 0 := by
  refine hu.strainMeasure_eq_zero_of_projection hn hΩ hP hD fun ξ hξ ↦ ?_
  convert h ξ hξ using 3
  ext x
  rw [BV.projOrth_apply]

/-- **Density estimate**: on a set `Z` of points of `Ω` where the upper `(n-1)`-density
`limsup_{r ↓ 0} |Eu|(B_r(x)) / r^{n-1}` exceeds `ε`, `ε ℋ^{n-1}(Z) ≤ 8^{n-1} |Eu|(Z)`. -/
theorem hausdorffMeasure_le_strainMeasure (hn : 1 ≤ n) {u : E n → E n} (hu : InBD Ω u)
    {ε : ℝ≥0∞} {Z : Set (E n)}
    (hZ : Z ⊆ {x ∈ Ω | ε < limsup (fun r : ℝ ↦ strainMeasure Ω u (ball x r) /
      ENNReal.ofReal (r ^ (n - 1))) (𝓝[>] 0)}) :
    ε * μH[(n : ℝ) - 1] Z ≤ 8 ^ (n - 1) * strainMeasure Ω u Z :=
  hausdorffMeasure_le_of_subset_densitySetEps hn hu hZ

/-- **Kohn; Ambrosio, Coscia and Dal Maso, Proposition 3.5**: `ℋ^{n-1}`-almost every point of the
set `Θ_u` where `|Eu|` has positive upper `(n-1)`-density is a jump point of `u`:
`ℋ^{n-1}(Θ_u ∖ J_u) = 0` for `u ∈ BD(Ω)`. Here `J_u` (`jumpSetL1`) is the set of `x ∈ Ω` with a unit
vector `ν` and one-sided limits `a ≠ b` in the `L¹` sense on the half balls. -/
theorem hausdorffMeasure_densitySet_diff_jumpSet (hn : 2 ≤ n) {u : E n → E n} (hΩ : IsOpen Ω)
    (hu : InBD Ω u) : μH[(n : ℝ) - 1] (densitySet Ω u \ jumpSetL1 Ω u) = 0 :=
  hu.hausdorffMeasure_densitySet_diff_jumpSet hn hΩ

end BD.Main
