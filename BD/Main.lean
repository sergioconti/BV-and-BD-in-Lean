/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Jump.Flatness
import BD.Jump.Averages
import BD.SBD.Basic
import BD.Slicing.Fine
import BD.Slicing.Converse

/-!
# Main results of the library `BD`

Functions of bounded deformation on `ℝⁿ = E n = EuclideanSpace ℝ (Fin n)`. For `u : ℝⁿ → ℝⁿ` and an
open set `Ω`, `strainMeasure Ω u` is the total variation `|Eu|` (Frobenius norm) of the symmetrized
distributional derivative `Eu = (Du + Duᵀ)/2` in `Ω`, as a measure on `ℝⁿ` vanishing outside `Ω`;
`InBD Ω u` means `u ∈ L¹(Ω; ℝⁿ)` and `|Eu|(Ω) < ∞`, and `InBDloc Ω u` is the local version. The
definitions are in `BD/Defs.lean`. Null sets and estimates up to constants use Mathlib's
`μH[n - 1]` (not normalized); identities between measures use the normalized `𝓗[n - 1]`.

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
  Coscia and Dal Maso, Proposition 3.5); `hausdorffMeasure_densitySet_diff_jumpSet_loc` for
  `BD_loc`.
* `BD.Main.jumpSetL1_subset_densitySet`: jump points have positive density, `J_u ⊆ Θ_u`.
* `BD.Main.exists_lipGraph_cover_densitySet`, `BD.Main.exists_isCountablyRectifiable_jumpSetL1`:
  `Θ_u` and `J_u` are covered by countably many Lipschitz graphs up to an `ℋ^{n-1}`-null set.
* `BD.Main.integral_twoValued`, `BD.Main.isStrain_twoValued`: the field `w = a` above a Lipschitz
  graph `Γ`, `b` below it, is in `BD_loc(ℝⁿ)` with `Ew = (a - b) ⊙ ν_Γ 𝓗^{n-1} ⌞ Γ`.
* `BD.Main.sideLimit_sideTrace`, `BD.Main.exists_stronglyMeasurable_sideTrace`: the traces `γ^±` of
  `u ∈ BD_loc(Ω)` on the two sides of a Lipschitz graph `Γ`.
* `BD.Main.restrict_lipGraph`, `BD.Main.ae_eq_jump`, `BD.Main.setIntegral_lipGraph`: the jump
  formula `Eu ⌞ Γ = (γ⁺ - γ⁻) ⊙ ν_Γ 𝓗^{n-1} ⌞ Γ` on `Ω`; `BD.Main.integrableOn_graphJump`,
  `BD.Main.integrableOn_sideTrace_sub`: local integrability of the jump.
* `BD.Main.ae_jump_triple_eq`: on a Lipschitz graph, the jump data are the traces and the normal.
* `BD.Main.jumpTensor_eq`, `BD.Main.measure_eq_lintegral_jumpTensor`, `BD.Main.restrict_densitySet`,
  `BD.Main.ae_eq_jumpTensor`, `BD.Main.setIntegral_jumpTensor`: the jump part of `Eu`,
  `Eu ⌞ Θ_u = (u⁺ - u⁻) ⊙ ν_u 𝓗^{n-1} ⌞ Θ_u` (and `J_u` in place of `Θ_u`).
* `BD.Main.strainMeasure_sub_twoValued`: `|E(u - w)|` for a two-valued field `w`, with
  cancellation on the graph; `BD.Main.flat_jump`: flatness of the strain at jump points.
* `BD.Main.tendsto_setAverage_ball_of_notMem`, `BD.Main.tendsto_setAverage_ball_of_jump`: limits of
  the ball averages outside `D(u)` and at jump points.
* `BD.Main.strainMeasure_eq_add_add`, `BD.Main.strainCantor_eq_zero_of_sigmaFinite`: the
  decomposition `|Eu| = |e(u)| dx + |Eu| ⌞ J_u + |E^c u|`; the Cantor part does not charge
  `ℋ^{n-1}`-σ-finite sets.
* `BD.Main.strainMeasure_eq_of_isSBD`, `BD.Main.isSBD_of_concentrated`, `BD.Main.isSBDp_twoValued`:
  `SBD` and `SBD^p`.
* `BD.Main.ae_memBV_slice`, `BD.Main.integral_slice_deriv`, `BD.Main.lintegral_varPush_slice`,
  `BD.Main.lintegral_variation_slice_le`: slicing, `⟨Eu ξ, ξ⟩(B) = ∫ Du^ξ_y(B^ξ_y) dy` and
  `|⟨Eu ξ, ξ⟩|(B) = ∫ |Du^ξ_y|(B^ξ_y) dy`; `BD.Main.ae_derivDensity_slice`:
  `∇u^ξ_y(t) = ⟨e(u) ξ, ξ⟩` along the slice; `BD.Main.ae_isSBV_slice`: slices of `SBD` fields are
  `SBV`; `BD.Main.exists_slice_jump`: slices of the jump part; `BD.Main.inBD_of_slices`: the
  characterization of `BD` by slices.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff BV RealInnerProductSpace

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

/-- **[ACD, Proposition 3.5] for `BD_loc(Ω)`**: `ℋ^{n-1}(Θ_u ∖ J_u) = 0`. -/
theorem hausdorffMeasure_densitySet_diff_jumpSet_loc (hn : 2 ≤ n) {u : E n → E n}
    (hΩ : IsOpen Ω) (hu : InBDloc Ω u) : μH[(n : ℝ) - 1] (densitySet Ω u \ jumpSetL1 Ω u) = 0 :=
  hu.hausdorffMeasure_densitySet_diff_jumpSet hn hΩ

/-- **Jump points have positive density**: at every `x ∈ J_u`,
`liminf_{r ↓ 0} |Eu|(B_r(x)) / r^{n-1} > 0`; in particular `J_u ⊆ Θ_u`. -/
theorem jumpSetL1_subset_densitySet (hn : 1 ≤ n) {u : E n → E n} (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) :
    (∀ x ∈ jumpSetL1 Ω u, 0 < liminf (fun r : ℝ ↦ strainMeasure Ω u (ball x r) /
      ENNReal.ofReal (r ^ (n - 1))) (𝓝[>] 0)) ∧ jumpSetL1 Ω u ⊆ densitySet Ω u :=
  ⟨fun _ hx ↦ hu.liminf_pos_of_mem_jumpSetL1 hn hΩ hx, hu.jumpSetL1_subset_densitySet hn hΩ⟩

/-- **`Θ_u` is covered by countably many Lipschitz graphs** `lipGraph (e i) (g i)` over the
hyperplanes `(e i)^⊥`, up to an `ℋ^{n-1}`-null set. -/
theorem exists_lipGraph_cover_densitySet (hn : 2 ≤ n) {u : E n → E n} (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) :
    ∃ (e : ℕ → E n) (g : ℕ → E n → ℝ) (L : ℕ → ℝ≥0), (∀ i, ‖e i‖ = 1) ∧
      (∀ i, LipschitzWith (L i) (g i)) ∧
      μH[(n : ℝ) - 1] (densitySet Ω u \ ⋃ i, BV.lipGraph (e i) (g i)) = 0 :=
  hu.exists_lipGraph_cover_densitySet hn hΩ

/-- **`Θ_u` and `J_u` are countably `(n-1)`-rectifiable**, up to `ℋ^{n-1}`-null sets. -/
theorem exists_isCountablyRectifiable_jumpSetL1 (hn : 2 ≤ n) {u : E n → E n} (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) :
    ∃ R, BV.IsCountablyRectifiable R ∧ μH[(n : ℝ) - 1] (densitySet Ω u \ R) = 0 ∧
      μH[(n : ℝ) - 1] (jumpSetL1 Ω u \ R) = 0 := by
  obtain ⟨R, hR, h0⟩ := hu.exists_isCountablyRectifiable_densitySet hn hΩ
  exact ⟨R, hR, h0, measure_mono_null
    (sdiff_subset_sdiff_left (hu.jumpSetL1_subset_densitySet (by omega) hΩ)) h0⟩

/-- **The strain of a two-valued field across a Lipschitz graph**: for `w = a` above
`Γ = lipGraph e g` and `w = b` below it, `Ew = (a - b) ⊙ ν_Γ 𝓗^{n-1} ⌞ Γ` in the sense of
distributions, where `ν_Γ = graphNormal e g` is the unit normal pointing upwards. -/
theorem integral_twoValued (hn : 2 ≤ n) {e : E n} (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (a b : E n) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (i j : Fin n) :
    ∫ x, (twoValued e g a b x i * pderiv j φ x + twoValued e g a b x j * pderiv i φ x) / 2 =
      -∫ x in BV.lipGraph e g, φ x * symProd (a - b) (BV.graphNormal e g x) (i, j) ∂𝓗[n - 1] := by
  rw [← graphMeasure_eq hn]
  exact BD.integral_twoValued hn he hg a b hφ hφc i j

/-- **The two-valued field is in `BD_loc(ℝⁿ)`**, with `|Ew| = |(a - b) ⊙ ν_Γ| 𝓗^{n-1} ⌞ Γ` and
polar density `(a - b) ⊙ ν_Γ / |(a - b) ⊙ ν_Γ|`. -/
theorem isStrain_twoValued (hn : 2 ≤ n) {e : E n} (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (a b : E n) :
    InBDloc univ (twoValued e g a b) ∧
    IsStrain univ (twoValued e g a b)
      (((𝓗[n - 1] : Measure (E n)).restrict (BV.lipGraph e g)).withDensity
        fun x ↦ ‖symProd (a - b) (BV.graphNormal e g x)‖ₑ)
      fun x ↦ ‖symProd (a - b) (BV.graphNormal e g x)‖⁻¹ •
        symProd (a - b) (BV.graphNormal e g x) := by
  rw [← graphMeasure_eq hn]
  exact ⟨inBDloc_twoValued hn he hg a b, BD.isStrain_twoValued hn he hg a b⟩

/-! ### Traces and the jump formula on a Lipschitz graph

`Γ = lipGraph e g`, `U⁺ = {graphHeight e g > 0}`, `U⁻ = {graphHeight e g < 0}`; `sideTrace u U^±`
are the traces `γ^±` (limits of averages over `B_r(x) ∩ U^±`), and
`graphJump u e g = (γ⁺ - γ⁻) ⊙ ν_Γ`. -/

section Jump

variable {u : E n → E n} {e : E n} {g : E n → ℝ} {L : ℝ≥0}

/-- **Traces on a Lipschitz graph**: for `u ∈ BD_loc(Ω)`, at `ℋ^{n-1}`-a.e. `x ∈ Γ ∩ Ω`, the traces
`γ^±(x)` are the limits in mean of `u` on `U^± ∩ B_r(x)` and on the half balls with normals
`±ν_Γ(x)`. -/
theorem sideLimit_sideTrace (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g → x ∈ Ω →
      SideLimit u {y | 0 < BV.graphHeight e g y} x
        (sideTrace u {y | 0 < BV.graphHeight e g y} x) ∧
      SideLimit u {y | BV.graphHeight e g y < 0} x
        (sideTrace u {y | BV.graphHeight e g y < 0} x) ∧
      MeanLimit u (halfBall x (BV.graphNormal e g x))
        (sideTrace u {y | 0 < BV.graphHeight e g y} x) ∧
      MeanLimit u (halfBall x (-BV.graphNormal e g x))
        (sideTrace u {y | BV.graphHeight e g y < 0} x) :=
  hu.ae_sideLimit_sideTrace hn hΩ he hg

/-- **Measurability of the traces**: on `Ω`, `γ^±` agree with strongly measurable functions. -/
theorem exists_stronglyMeasurable_sideTrace (hΩ : IsOpen Ω) (hu : InBDloc Ω u) {S : Set (E n)}
    (hS : MeasurableSet S) :
    ∃ F : E n → E n, StronglyMeasurable F ∧ EqOn (sideTrace u S) F Ω :=
  BD.exists_stronglyMeasurable_sideTrace hΩ hu.1.aestronglyMeasurable hS

variable {m : Measure (E n)} {σ : E n → Mat n}

/-- **The jump formula on a Lipschitz graph, measure form**:
`|Eu| ⌞ (Γ ∩ Ω) = |(γ⁺ - γ⁻) ⊙ ν_Γ| 𝓗^{n-1} ⌞ (Γ ∩ Ω)`. -/
theorem restrict_lipGraph (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    m.restrict (BV.lipGraph e g ∩ Ω) =
      ((𝓗[n - 1] : Measure (E n)).restrict (BV.lipGraph e g ∩ Ω)).withDensity
        fun x ↦ ‖graphJump u e g x‖ₑ := by
  rw [← smul_hausdorffMeasure_eq hn, Measure.restrict_smul]
  exact h.restrict_lipGraph hn hΩ hu he hg

/-- **The jump formula, polar form**: `σ = (γ⁺ - γ⁻) ⊙ ν_Γ / |(γ⁺ - γ⁻) ⊙ ν_Γ|` `|Eu|`-a.e. on `Γ`.
-/
theorem ae_eq_jump (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    ∀ᵐ x ∂m, x ∈ BV.lipGraph e g → σ x = ‖graphJump u e g x‖⁻¹ • graphJump u e g x :=
  h.ae_eq_jump hn hΩ hu he hg

/-- **The jump formula, integral form**: `∫_B σ d|Eu| = ∫_B (γ⁺ - γ⁻) ⊙ ν_Γ d𝓗^{n-1}` for
measurable `B ⊆ Γ ∩ Ω`. -/
theorem setIntegral_lipGraph (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {B : Set (E n)}
    (hB : MeasurableSet B) (hBΓ : B ⊆ BV.lipGraph e g ∩ Ω) :
    ∫ x in B, σ x ∂m = ∫ x in B, graphJump u e g x ∂𝓗[n - 1] := by
  have : NeZero n := ⟨by omega⟩
  rw [← smul_hausdorffMeasure_eq hn, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal BV.gaussGreenConst_pos.le]
  exact h.setIntegral_lipGraph hn hΩ hu he hg hB hBΓ

/-- **Local integrability of the jump** on measurable `B ⊆ Γ ∩ Ω` with `|Eu|(B) < ∞`. -/
theorem integrableOn_graphJump (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {B : Set (E n)}
    (hB : MeasurableSet B) (hBΓ : B ⊆ BV.lipGraph e g ∩ Ω) (hmB : m B ≠ ⊤) :
    IntegrableOn (graphJump u e g) B 𝓗[n - 1] := by
  rw [← smul_hausdorffMeasure_eq hn, IntegrableOn, Measure.restrict_smul]
  exact (h.integrableOn_graphJump hn hΩ hu he hg hB hBΓ hmB).smul_measure ENNReal.ofReal_ne_top

/-- **Local integrability of `γ⁺ - γ⁻`** on measurable `B ⊆ Γ ∩ Ω` with `|Eu|(B) < ∞`. -/
theorem integrableOn_sideTrace_sub (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {B : Set (E n)}
    (hB : MeasurableSet B) (hBΓ : B ⊆ BV.lipGraph e g ∩ Ω) (hmB : m B ≠ ⊤) :
    IntegrableOn (fun x ↦ sideTrace u {y | 0 < BV.graphHeight e g y} x -
      sideTrace u {y | BV.graphHeight e g y < 0} x) B 𝓗[n - 1] := by
  rw [← smul_hausdorffMeasure_eq hn, IntegrableOn, Measure.restrict_smul]
  exact (h.integrableOn_sideTrace_sub hn hΩ hu he hg hB hBΓ hmB).smul_measure
    ENNReal.ofReal_ne_top

end Jump

/-! ### The jump part of `Eu`

`jumpTensor u x = (a - b) ⊙ ν` for any jump triple `(ν, a, b)` of `u` at `x` (`0` if there is none).
-/

section JumpPart

variable {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-- **The jump `(u⁺ - u⁻) ⊙ ν_u` is well defined**: at `x ∈ J_u`, `(a - b) ⊙ ν` is the same for
every jump triple `(ν, a, b)`; the triple itself is unique up to the change to `(b, a, -ν)`. -/
theorem jumpTensor_eq (hΩ : IsOpen Ω) (hu : InBDloc Ω u) {x ν a b : E n} (hx : x ∈ Ω)
    (hν : ‖ν‖ = 1) (hab : a ≠ b) (ha : MeanLimit u (halfBall x ν) a)
    (hb : MeanLimit u (halfBall x (-ν)) b) : jumpTensor u x = symProd (a - b) ν :=
  BD.jumpTensor_eq (eventually_aestronglyMeasurable_ball hΩ hu.1 hx) hν hab ha hb

/-- **The jump data on a Lipschitz graph**: at `ℋ^{n-1}`-a.e. `x ∈ Γ ∩ Ω`, every jump triple
`(ν, a, b)` of `u` at `x` is `(ν_Γ, γ⁺, γ⁻)` or `(-ν_Γ, γ⁻, γ⁺)`. -/
theorem ae_jump_triple_eq (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) {e : E n}
    (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g → x ∈ Ω → ∀ ν a b : E n, ‖ν‖ = 1 → a ≠ b →
      MeanLimit u (halfBall x ν) a → MeanLimit u (halfBall x (-ν)) b →
      (sideTrace u {y | 0 < BV.graphHeight e g y} x = a ∧
        sideTrace u {y | BV.graphHeight e g y < 0} x = b ∧ BV.graphNormal e g x = ν) ∨
      (sideTrace u {y | 0 < BV.graphHeight e g y} x = b ∧
        sideTrace u {y | BV.graphHeight e g y < 0} x = a ∧ BV.graphNormal e g x = -ν) :=
  hu.ae_jump_triple_eq hn hΩ he hg

/-- **The jump part of `Eu`, measure form**: `|Eu|(B) = ∫_B |(u⁺ - u⁻) ⊙ ν_u| d𝓗^{n-1}` for every
measurable `B ⊆ Θ_u` (for instance `B ⊆ J_u`). -/
theorem measure_eq_lintegral_jumpTensor (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {B : Set (E n)} (hB : MeasurableSet B)
    (hBΘ : B ⊆ densitySet Ω u) :
    m B = ∫⁻ x in B, ‖jumpTensor u x‖ₑ ∂𝓗[n - 1] := by
  rw [← smul_hausdorffMeasure_eq hn, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  exact h.measure_eq_lintegral_jumpTensor hn hΩ hu hB hBΘ

/-- **The jump part of `Eu` as an identity of measures**:
`|Eu| ⌞ B = |(u⁺ - u⁻) ⊙ ν_u| 𝓗^{n-1} ⌞ B` for measurable `B ⊆ Θ_u`. -/
theorem restrict_densitySet (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {B : Set (E n)} (hB : MeasurableSet B)
    (hBΘ : B ⊆ densitySet Ω u) :
    m.restrict B = ((𝓗[n - 1] : Measure (E n)).restrict B).withDensity
      fun x ↦ ‖jumpTensor u x‖ₑ := by
  rw [← smul_hausdorffMeasure_eq hn, Measure.restrict_smul]
  exact h.restrict_densitySet hn hΩ hu hB hBΘ

/-- **The jump part of `Eu`, polar form**: `σ = (u⁺ - u⁻) ⊙ ν_u / |(u⁺ - u⁻) ⊙ ν_u|` `|Eu|`-a.e. on
`Θ_u`. -/
theorem ae_eq_jumpTensor (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) :
    ∀ᵐ x ∂m, x ∈ densitySet Ω u → σ x = ‖jumpTensor u x‖⁻¹ • jumpTensor u x :=
  h.ae_eq_jumpTensor hn hΩ hu

/-- **The jump part of `Eu`, integral form**: `Eu(B) = ∫_B (u⁺ - u⁻) ⊙ ν_u d𝓗^{n-1}` for measurable
`B ⊆ Θ_u`; the right-hand side is integrable if `|Eu|(B) < ∞`. -/
theorem setIntegral_jumpTensor (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {B : Set (E n)} (hB : MeasurableSet B)
    (hBΘ : B ⊆ densitySet Ω u) :
    ∫ x in B, σ x ∂m = ∫ x in B, jumpTensor u x ∂𝓗[n - 1] ∧
      (m B ≠ ⊤ → IntegrableOn (jumpTensor u) B 𝓗[n - 1]) := by
  have : NeZero n := ⟨by omega⟩
  rw [← smul_hausdorffMeasure_eq hn, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal BV.gaussGreenConst_pos.le]
  refine ⟨h.setIntegral_jumpTensor hn hΩ hu hB hBΘ, fun hmB ↦ ?_⟩
  rw [IntegrableOn, Measure.restrict_smul]
  exact (h.integrableOn_jumpTensor hn hΩ hu hB hBΘ hmB).smul_measure ENNReal.ofReal_ne_top

end JumpPart

/-! ### Flatness of the strain at jump points and limits of averages -/

section Flatness

variable {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-- **The strain of `u` minus a two-valued field**: for `w = twoValued e g a b` (`a` above the
Lipschitz graph `Γ`, `b` below it), `u - w ∈ BD_loc(Ω)` and
`|E(u - w)| = |Eu| ⌞ (Ω ∖ Γ) + |(γ⁺ - γ⁻ - (a - b)) ⊙ ν_Γ| 𝓗^{n-1} ⌞ (Γ ∩ Ω)`. -/
theorem strainMeasure_sub_twoValued (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {e : E n} (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (a b : E n) :
    InBDloc Ω (fun x ↦ u x - twoValued e g a b x) ∧
      strainMeasure Ω (fun x ↦ u x - twoValued e g a b x) =
        m.restrict (Ω \ BV.lipGraph e g) +
          ((𝓗[n - 1] : Measure (E n)).restrict (BV.lipGraph e g ∩ Ω)).withDensity
            fun x ↦ ‖graphJump u e g x - symProd (a - b) (BV.graphNormal e g x)‖ₑ := by
  rw [← smul_hausdorffMeasure_eq hn, Measure.restrict_smul]
  exact h.strainMeasure_sub_twoValued hn hΩ hu he hg a b

/-- **Flatness of the strain at jump points**: at `ℋ^{n-1}`-a.e. `x ∈ J_u`, for every jump triple
`(ν, a, b)` at `x` there is a Lipschitz graph `Γ = lipGraph e g` through `x`, differentiable at `x`
with normal `ν_Γ(x) = ν`, such that `r^{1-n} |E(u - twoValued e g a b)|(B_r(x)) → 0`. -/
theorem flat_jump (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ jumpSetL1 Ω u → ∀ ν a b : E n, ‖ν‖ = 1 → a ≠ b →
      MeanLimit u (halfBall x ν) a → MeanLimit u (halfBall x (-ν)) b →
      ∃ (e : E n) (g : E n → ℝ) (L : ℝ≥0), ‖e‖ = 1 ∧ LipschitzWith L g ∧
        x ∈ BV.lipGraph e g ∧ DifferentiableAt ℝ (BV.graphHeight e g) x ∧
        BV.graphNormal e g x = ν ∧
        Tendsto (fun r ↦ strainMeasure Ω (fun y ↦ u y - twoValued e g a b y) (ball x r) /
          ENNReal.ofReal (r ^ (n - 1))) (𝓝[>] 0) (𝓝 0) :=
  hu.ae_flat_jump hn hΩ

/-- **Averages outside `D(u)`**: at `x ∈ Ω ∖ D(u)` there is a Lebesgue value `a`, and
`⨍_{B_r(x)} u → a`. -/
theorem tendsto_setAverage_ball_of_notMem (hΩ : IsOpen Ω) (hu : InBDloc Ω u) {x : E n}
    (hx : x ∈ Ω) (hd : x ∉ discontinuitySet Ω u) :
    ∃ a, Tendsto (fun r : ℝ ↦ ⨍⁻ y in ball x r, ‖u y - a‖ₑ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, u y) (𝓝[>] 0) (𝓝 a) :=
  hu.tendsto_setAverage_ball_of_notMem hΩ hx hd

/-- **Averages at jump points**: if `u → a` in mean on the half balls with normal `ν` and `u → b`
on those with normal `-ν`, then `⨍_{B_r(x)} u → (a + b)/2`. -/
theorem tendsto_setAverage_ball_of_jump (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    {x ν a b : E n} (hx : x ∈ Ω) (hν : ν ≠ 0) (ha : MeanLimit u (halfBall x ν) a)
    (hb : MeanLimit u (halfBall x (-ν)) b) :
    Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, u y) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • (a + b))) :=
  hu.tendsto_setAverage_ball_of_halfBall hn hΩ hx hν ha hb

end Flatness

/-! ### The decomposition of `Eu`; `SBD` and `SBD^p`

`e(u) = strainDensity Ω u`, `|E^j u| = strainJump Ω u = |Eu| ⌞ J_u`,
`|E^c u| = strainCantor Ω u`. -/

section SBD

variable {u : E n → E n}

/-- **The decomposition of `Eu`**: `|Eu| = |e(u)| dx + |Eu| ⌞ J_u + |E^c u|`, where the last two
measures are singular with respect to Lebesgue measure. -/
theorem strainMeasure_eq_add_add (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    strainMeasure Ω u = volume.withDensity (fun x ↦ ‖strainDensity Ω u x‖ₑ) +
        strainJump Ω u + strainCantor Ω u ∧
      strainJump Ω u ⟂ₘ volume ∧ strainCantor Ω u ⟂ₘ volume :=
  ⟨hu.strainMeasure_eq_add_add hn hΩ, hu.strainJump_mutuallySingular hn hΩ,
    strainCantor_mutuallySingular Ω u⟩

/-- **The Cantor part does not charge `ℋ^{n-1}`-σ-finite sets.** -/
theorem strainCantor_eq_zero_of_sigmaFinite (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    {B : Set (E n)} (hB : SigmaFinite (μH[(n : ℝ) - 1].restrict B)) : strainCantor Ω u B = 0 :=
  hu.strainCantor_eq_zero_of_sigmaFinite hn hΩ hB

/-- **The structure of `SBD` fields**: `|Eu| = |e(u)| dx + |Eu| ⌞ J_u`. -/
theorem strainMeasure_eq_of_isSBD (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsSBD Ω u) :
    strainMeasure Ω u = volume.withDensity (fun x ↦ ‖strainDensity Ω u x‖ₑ) + strainJump Ω u :=
  h.strainMeasure_eq hn hΩ

/-- **Criterion for `SBD`**: a field of `BD(Ω)` whose singular part is concentrated on an
`ℋ^{n-1}`-σ-finite set is in `SBD(Ω)`. -/
theorem isSBD_of_concentrated (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBD Ω u) {S : Set (E n)}
    (hS : SigmaFinite (μH[(n : ℝ) - 1].restrict S)) (hsing : strainSing Ω u Sᶜ = 0) :
    IsSBD Ω u :=
  hu.isSBD_of_concentrated hn hΩ hS hsing

/-- **Two-valued fields are in `SBD^p`**: on a bounded open set, the field equal to `a` above a
Lipschitz graph and to `b` below it is in `SBD^p(Ω)` for every `p`. -/
theorem isSBDp_twoValued (hn : 2 ≤ n) {e : E n} (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (a b : E n)
    (p : ℝ≥0∞) : IsSBDp p Ω (twoValued e g a b) :=
  BD.isSBDp_twoValued hn he hg hΩ hb a b p

end SBD

/-! ### Slicing

For a unit vector `ξ` and an isometry `J` of `ℝ^{n-1}` onto `ξ^⊥` (which exists by
`BV.exists_isometry_orthogonal`) the slices of `u` are the functions
`u^ξ_y (t) = ⟨u (J y + t ξ), ξ⟩` on the open sets `Ω^ξ_y = {t | J y + t ξ ∈ Ω}`
(`BV.Euclidean.lineSlice`). `⟨Eu ξ, ξ⟩` is the measure `⟨σ ξ, ξ⟩ |Eu|`, with
`σ = strainPolar Ω u` and `⟨M ξ, ξ⟩ = quad M ξ`. -/

section Slicing

open BV BV.Euclidean

variable {u : E n → E n} {k : ℕ} (hk : k + 1 = n) {ξ : E n} (hξ : ‖ξ‖ = 1)
  (J : E k →ₗᵢ[ℝ] E n) (hJ : ∀ y, ⟪J y, ξ⟫ = 0)

/-- **Almost every slice `t ↦ ⟨u (J y + t ξ), ξ⟩` of `u ∈ BD(Ω)` is a `BV` function of one
variable.** -/
theorem ae_memBV_slice (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u) :
    ∀ᵐ y, MemBV (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) fun t ↦ ⟪u (J y + t • ξ), ξ⟫ := by
  have h := hu.ae_memBV_slice (measurePreserving_dirEquiv J hξ hJ (by simpa using hk)) hΩ hum
  rw [sliceDir_dirEquiv] at h
  exact h

/-- **Disintegration of `⟨Eu ξ, ξ⟩`**: `⟨Eu ξ, ξ⟩(B) = ∫ Du^ξ_y(B^ξ_y) dy` for Borel sets `B`. -/
theorem integral_slice_deriv (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u) {B : Set (E n)}
    (hB : MeasurableSet B) :
    ∫ z in B, quad (strainPolar Ω u z) ξ ∂(strainMeasure Ω u) =
      ∫ y, lineDerivMeasure (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) (fun t ↦ ⟪u (J y + t • ξ), ξ⟫) 1
        (Subtype.val ⁻¹' {t | J y + t • ξ ∈ B}) := by
  have hΦ := measurePreserving_dirEquiv J hξ hJ (by simpa using hk)
  have h := (hu.integral_slice_deriv hΦ hΩ hum hB).2
  have h' := hu.ae_memBV_slice hΦ hΩ hum
  rw [sliceDir_dirEquiv] at h h'
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [h'] with y hy
  exact (hy.lineDerivMeasure_preimage 1 (measurableSet_slicePreimage hB y)).symm

/-- **Disintegration of `|⟨Eu ξ, ξ⟩|`**: `∫_B |⟨σ ξ, ξ⟩| d|Eu| = ∫ |Du^ξ_y|(B^ξ_y) dy`. -/
theorem lintegral_varPush_slice (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u)
    {B : Set (E n)} (hB : MeasurableSet B) :
    ∫⁻ y, varPush (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) (fun t ↦ ⟪u (J y + t • ξ), ξ⟫)
        {t | J y + t • ξ ∈ B} =
      ∫⁻ z in B, ‖quad (strainPolar Ω u z) ξ‖ₑ ∂(strainMeasure Ω u) := by
  have h := (hu.lintegral_sliceVar (measurePreserving_dirEquiv J hξ hJ (by simpa using hk)) hΩ
    hum hB).2
  rw [sliceDir_dirEquiv] at h
  exact h

/-- **The absolutely continuous part of the slices**: `∇u^ξ_y(t) = ⟨e(u)(J y + t ξ) ξ, ξ⟩` for a.e.
`y` and a.e. `t`, where `e(u) = strainDensity Ω u` is the density of the absolutely continuous part
of `Eu`. -/
theorem ae_derivDensity_slice (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u) :
    ∀ᵐ y, ∀ᵐ t : ℝ, derivDensityExt (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y)
        (fun t ↦ ⟪u (J y + t • ξ), ξ⟫) t 1 = quad (strainDensity Ω u (J y + t • ξ)) ξ := by
  have h := hu.ae_derivDensity_slice (measurePreserving_dirEquiv J hξ hJ (by simpa using hk)) hΩ
    hum
  rw [sliceDir_dirEquiv] at h
  exact h

/-- `∫ V(u^ξ_y, Ω^ξ_y) dy = |⟨Eu ξ, ξ⟩|(Ω) ≤ |Eu|(Ω)`. -/
theorem lintegral_variation_slice_le (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u) :
    ∫⁻ y, variation (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) (fun t ↦ ⟪u (J y + t • ξ), ξ⟫) =
        ∫⁻ z, ‖quad (strainPolar Ω u z) ξ‖ₑ ∂(strainMeasure Ω u) ∧
      ∫⁻ y, variation (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) (fun t ↦ ⟪u (J y + t • ξ), ξ⟫) ≤
        strainMeasure Ω u univ := by
  have hΦ := measurePreserving_dirEquiv J hξ hJ (by simpa using hk)
  have h1 := hu.lintegral_variation_slice hΦ hΩ hum
  have h2 := hu.lintegral_variation_slice_le hΦ hΩ hum
  rw [sliceDir_dirEquiv] at h1 h2
  rw [hξ, one_pow, ENNReal.ofReal_one, one_mul] at h2
  exact ⟨h1, h2⟩

/-- **Slices of `SBD` fields are `SBV`**: for `u ∈ SBD(Ω)` the slice `t ↦ ⟨u (J y + t ξ), ξ⟩` is in
`SBV(Ω^ξ_y)` for a.e. `y`. -/
theorem ae_isSBV_slice (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hum : Measurable u) (hu : IsSBD Ω u) :
    ∀ᵐ y, IsSBV (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) fun t ↦ ⟪u (J y + t • ξ), ξ⟫ :=
  hu.ae_isSBV_slice hk hξ J hJ hn hΩ hum

/-- **Slices of the jump part**: there is a Borel set `T`, equal to `J_u` up to a `|Eu|`-null set,
with `⟨E^j u ξ, ξ⟩(B) = ∫ Du^ξ_y((B ∩ T)^ξ_y) dy`, `|⟨E^j u ξ, ξ⟩|(B) = ∫ |Du^ξ_y|((B ∩ T)^ξ_y) dy`,
and, for a.e. `y`, `T^ξ_y` countable and `|Du^ξ_y|(T^ξ_y ∖ S_{u^ξ_y}) = 0`. -/
theorem exists_slice_jump (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u) :
    ∃ T : Set (E n), MeasurableSet T ∧ BV.IsGraphRectifiable T ∧
      jumpSetL1 Ω u =ᵐ[strainMeasure Ω u] T ∧
      (∀ {B : Set (E n)}, MeasurableSet B →
        ∫ z in B, quad (strainPolar Ω u z) ξ ∂(strainJump Ω u) =
          ∫ y, lineDerivMeasure (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) (fun t ↦ ⟪u (J y + t • ξ), ξ⟫) 1
            (Subtype.val ⁻¹' {t | J y + t • ξ ∈ B ∩ T})) ∧
      (∀ {B : Set (E n)}, MeasurableSet B →
        ∫⁻ y, varPush (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) (fun t ↦ ⟪u (J y + t • ξ), ξ⟫)
            {t | J y + t • ξ ∈ B ∩ T} =
          ∫⁻ z in B, ‖quad (strainPolar Ω u z) ξ‖ₑ ∂(strainJump Ω u)) ∧
      ∀ᵐ y, {t : ℝ | J y + t • ξ ∈ T}.Countable ∧
        totalVariation (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) (fun t ↦ ⟪u (J y + t • ξ), ξ⟫)
          (Subtype.val ⁻¹' {t | J y + t • ξ ∈ T} \
            approxDiscSetIn (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) (fun t ↦ ⟪u (J y + t • ξ), ξ⟫)) = 0 :=
  hu.exists_slice_jump hk hξ J hJ hn hΩ hum

omit hξ J hJ in
/-- **Characterization of `BD` by slices**: `u ∈ L¹(Ω)` is in `BD(Ω)` if for every direction `ξ`
there are coordinates `J` on `ξ^⊥` with `∫ V(u^ξ_y, Ω^ξ_y) dy < ∞`. Only the `n(n+1)/2` directions
parallel to `e_i + e_j`, `i ≤ j`, are used. -/
theorem inBD_of_slices (hΩ : IsOpen Ω) (hu : IntegrableOn u Ω)
    (h : ∀ (ξ : E n) (hξ : ‖ξ‖ = 1), ∃ (J : E k →ₗᵢ[ℝ] E n) (hJ : ∀ y, ⟪J y, ξ⟫ = 0),
      ∫⁻ y, variation (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) (fun t ↦ ⟪u (J y + t • ξ), ξ⟫) < ⊤) :
    InBD Ω u := by
  refine BD.inBD_of_slices (W := E k) hΩ hu fun i j ↦ ?_
  set a : E n := EuclideanSpace.single i 1 + EuclideanSpace.single j 1
  have ha : a ≠ 0 := fun h0 ↦ by
    have := congrArg (fun w : E n ↦ w i) h0
    by_cases hij : j = i
    · subst hij; simp [a] at this
    · simp [a, Ne.symm hij] at this
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  set ξ : E n := ‖a‖⁻¹ • a
  have hξ : ‖ξ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨J, hJ, hV⟩ := h ξ hξ
  refine ⟨_, measurePreserving_dirEquiv J hξ hJ (by simpa using hk),
    ⟨‖a‖⁻¹, inv_ne_zero hn.ne', sliceDir_dirEquiv J hξ hJ _⟩, ?_⟩
  rw [sliceDir_dirEquiv]
  exact hV

end Slicing

end BD.Main
