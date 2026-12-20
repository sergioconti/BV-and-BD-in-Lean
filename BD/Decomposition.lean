/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Jump.Formula
import BV.GMT.HausdorffDensityUpper

/-!
# The decomposition of the symmetric gradient

For `u ∈ BD_loc(Ω)` (`n ≥ 2`) the symmetric gradient splits as

  `Eu = e(u) dx + E^j u + E^c u`,   `|Eu| = |e(u)| dx + |Eu| ⌞ J_u + |E^c u|`,

where `e(u) = strainDensity Ω u` is the density of the absolutely continuous part, the jump part
`E^j u = Eu ⌞ J_u` is `(u⁺ - u⁻) ⊙ ν_u 𝓗^{n-1} ⌞ J_u` (`BD/Jump/Formula.lean`), and the Cantor part
`E^c u` is singular with respect to Lebesgue measure and vanishes on every set that is σ-finite
for `ℋ^{n-1}`.

## Proof

The first identity is the Lebesgue decomposition of `|Eu|`. `J_u` agrees `|Eu|`-almost everywhere
with a Borel, Lebesgue-null set `T` covered by countably many Lipschitz graphs
(`InBDloc.exists_ae_eq_jumpSetL1`): `J_u ∖ T` is `ℋ^{n-1}`-null, hence `|Eu|`-null; `T ∖ Θ_u` has
zero upper `(n-1)`-density of `|Eu|` at each of its points and is σ-finite for `ℋ^{n-1}`, hence is
`|Eu|`-null (`BV.measure_eq_zero_of_density_zero`); and `ℋ^{n-1}(Θ_u ∖ J_u) = 0`. The same density
argument shows that the Cantor part, which lives off `Θ_u`, vanishes on `ℋ^{n-1}`-σ-finite sets.

## Main declarations

* `InBDloc.isStrain_strainPolar`: `Eu = σ |Eu|` with `σ = strainPolar Ω u`.
* `InBDloc.strainMeasure_eq_add`: `|Eu| = |e(u)| dx + |E^s u|`;
  `InBDloc.integral_eq_strainDensity_add`: `Eu = e(u) dx + σ |E^s u|` in the sense of distributions.
* `InBDloc.exists_ae_eq_jumpSetL1`: `J_u` and `Θ_u` agree `|Eu|`-a.e. with a Borel, Lebesgue-null,
  graph rectifiable set.
* `InBDloc.strainSing_eq_add`, `InBDloc.strainMeasure_eq_add_add`: `|E^s u| = |E^j u| + |E^c u|` and
  `|Eu| = |e(u)| dx + |E^j u| + |E^c u|`; `InBDloc.strainJump_eq_restrict_densitySet`.
* `strainSing_mutuallySingular`, `InBDloc.strainJump_mutuallySingular`,
  `strainCantor_mutuallySingular`: the singular parts are singular with respect to Lebesgue measure.
* `InBDloc.strainCantor_eq_zero_of_sigmaFinite`: `|E^c u|(B) = 0` if `B` is σ-finite for
  `ℋ^{n-1}`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n}

/-! ### The absolutely continuous part -/

theorem InBDloc.isStrain_strainPolar (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    IsStrain Ω u (strainMeasure Ω u) (strainPolar Ω u) := by
  have h : ∃ σ, IsStrain Ω u (strainMeasure Ω u) σ := hu.exists_density hΩ
  rw [strainPolar, dite_eq_left h]
  exact h.choose_spec

theorem InBDloc.sigmaFinite_strainMeasure (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    SigmaFinite (strainMeasure Ω u) :=
  (hu.isStrain_strainPolar hΩ).sigmaFinite hΩ

theorem measurable_strainDensity (Ω : Set (E n)) (u : E n → E n)
    (hσ : Measurable (strainPolar Ω u)) : Measurable (strainDensity Ω u) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.smul hσ

/-- `|e(u)| = d|Eu|/dx` almost everywhere. -/
theorem InBDloc.ae_eNorm_strainDensity (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    ∀ᵐ x, ‖strainDensity Ω u x‖ₑ = (strainMeasure Ω u).rnDeriv volume x := by
  have h := hu.isStrain_strainPolar hΩ
  have := h.sigmaFinite hΩ
  set m := strainMeasure Ω u
  have h1 : ∀ᵐ x ∂volume.withDensity (m.rnDeriv volume), ‖strainPolar Ω u x‖ = 1 :=
    ae_mono (Measure.withDensity_rnDeriv_le m volume) h.norm_eq_one
  rw [ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at h1
  filter_upwards [h1, Measure.rnDeriv_lt_top m volume] with x hx hlt
  rw [strainDensity, eNorm_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hlt.ne]
  by_cases h0 : m.rnDeriv volume x = 0
  · rw [h0, zero_mul]
  · rw [← ofReal_norm, hx h0, ENNReal.ofReal_one, mul_one]

/-- **Lebesgue decomposition**: `|Eu| = |e(u)| dx + |E^s u|`. -/
theorem InBDloc.strainMeasure_eq_add (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    strainMeasure Ω u =
      volume.withDensity (fun x ↦ ‖strainDensity Ω u x‖ₑ) + strainSing Ω u := by
  have := hu.sigmaFinite_strainMeasure hΩ
  rw [withDensity_congr_ae (hu.ae_eNorm_strainDensity hΩ), strainSing, add_comm]
  exact Measure.haveLebesgueDecomposition_add _ _

theorem strainSing_mutuallySingular (Ω : Set (E n)) (u : E n → E n) :
    strainSing Ω u ⟂ₘ volume :=
  Measure.mutuallySingular_singularPart _ _

theorem strainSing_le (Ω : Set (E n)) (u : E n → E n) : strainSing Ω u ≤ strainMeasure Ω u :=
  Measure.singularPart_le _ _

/-- **The decomposition in the sense of distributions**: `Eu = e(u) dx + σ |E^s u|`. -/
theorem InBDloc.integral_eq_strainDensity_add (hΩ : IsOpen Ω) (hu : InBDloc Ω u) {φ : E n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) (i j : Fin n) :
    ∫ x, (u x i * pderiv j φ x + u x j * pderiv i φ x) / 2 =
      -((∫ x, φ x * strainDensity Ω u x (i, j)) +
        ∫ x, φ x * strainPolar Ω u x (i, j) ∂strainSing Ω u) := by
  have h := hu.isStrain_strainPolar hΩ
  have := h.sigmaFinite hΩ
  set m := strainMeasure Ω u
  have hi := integrable_entry_mul h.integrableOn hφ.continuous hs hsupp (i, j)
  have hdec : m = m.singularPart volume + volume.withDensity (m.rnDeriv volume) :=
    Measure.haveLebesgueDecomposition_add _ _
  have hi₁ : Integrable (fun x ↦ φ x * strainPolar Ω u x (i, j)) (m.singularPart volume) :=
    hi.mono_measure (Measure.singularPart_le _ _)
  have hi₂ : Integrable (fun x ↦ φ x * strainPolar Ω u x (i, j))
      (volume.withDensity (m.rnDeriv volume)) :=
    hi.mono_measure (Measure.withDensity_rnDeriv_le _ _)
  rw [h.integral_eq φ hφ hs hsupp i j, hdec, integral_add_measure hi₁ hi₂,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _), strainSing]
  have e : ∫ x, (m.rnDeriv volume x).toReal • (φ x * strainPolar Ω u x (i, j)) =
      ∫ x, φ x * strainDensity Ω u x (i, j) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [strainDensity, PiLp.smul_apply, smul_eq_mul, m]; ring)
  rw [e, add_comm]

/-! ### The jump set up to `|Eu|`-null sets -/

/-- At a point of `Ω ∖ Θ_u` the `(n-1)`-density of `|Eu|` vanishes. -/
theorem tendsto_of_notMem_densitySet {x : E n} (hx : x ∈ Ω) (hxΘ : x ∉ densitySet Ω u) :
    Tendsto (fun r : ℝ ↦ strainMeasure Ω u (ball x r) / ENNReal.ofReal (r ^ (n - 1)))
      (𝓝[>] 0) (𝓝 0) := by
  have h0 : limsup (fun r : ℝ ↦ strainMeasure Ω u (ball x r) / ENNReal.ofReal (r ^ (n - 1)))
      (𝓝[>] 0) = 0 := by
    by_contra h
    exact hxΘ ⟨hx, pos_iff_ne_zero.2 h⟩
  exact tendsto_of_le_liminf_of_limsup_le bot_le h0.le

/-- `|Eu|` does not charge the part of an `ℋ^{n-1}`-σ-finite set outside `Θ_u`. -/
theorem strainMeasure_diff_densitySet (hn : 2 ≤ n) {S : Set (E n)}
    (hS : SigmaFinite (μH[(n : ℝ) - 1].restrict S)) (hΩ : IsStrain Ω u (strainMeasure Ω u) σ₀) :
    strainMeasure Ω u (S \ densitySet Ω u) = 0 := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hS' : SigmaFinite (μH[((n - 1 : ℕ) : ℝ)].restrict ((S \ densitySet Ω u) ∩ Ω)) := by
    rw [hcast]
    exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono
      (show (S \ densitySet Ω u) ∩ Ω ⊆ S from fun x hx ↦ hx.1.1) le_rfl)
  have h1 := BV.measure_eq_zero_of_density_zero (strainMeasure Ω u) (k := n - 1) (by omega) hS'
    fun x hx ↦ tendsto_of_notMem_densitySet hx.2 hx.1.2
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h1 hΩ.null_compl)
  by_cases hxΩ : x ∈ Ω
  · exact Or.inl ⟨hx, hxΩ⟩
  · exact Or.inr hxΩ

/-- **`J_u` and `Θ_u` agree `|Eu|`-a.e. with a Borel set** `T ⊆ Ω` that is Lebesgue-null and
covered by countably many Lipschitz graphs. -/
theorem InBDloc.exists_ae_eq_jumpSetL1 (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    ∃ T : Set (E n), MeasurableSet T ∧ T ⊆ Ω ∧ volume T = 0 ∧ BV.IsGraphRectifiable T ∧
      jumpSetL1 Ω u =ᵐ[strainMeasure Ω u] T ∧ densitySet Ω u =ᵐ[strainMeasure Ω u] T := by
  have h := hu.isStrain_strainPolar hΩ
  obtain ⟨T₀, ⟨e, g, L, he, hg, hT₀⟩, h0⟩ := hu.exists_isGraphRectifiable_jumpSetL1 hn hΩ
  set G := ⋃ i, BV.lipGraph (e i) (g i)
  set T := G ∩ Ω
  have hGm : MeasurableSet G :=
    MeasurableSet.iUnion fun i ↦ (BV.isClosed_lipGraph (e i) (hg i).continuous).measurableSet
  have hTm : MeasurableSet T := hGm.inter hΩ.measurableSet
  have hJT : strainMeasure Ω u (jumpSetL1 Ω u \ T) = 0 := by
    refine hu.strainMeasure_eq_zero_of_hausdorff hn hΩ (measure_mono_null (fun x hx ↦ ?_) h0)
    refine ⟨hx.1, fun hxT ↦ hx.2 ⟨?_, hx.1.1⟩⟩
    exact mem_iUnion.2 (mem_iUnion.1 (hT₀ hxT))
  have hΘJ : strainMeasure Ω u (densitySet Ω u \ jumpSetL1 Ω u) = 0 :=
    hu.strainMeasure_eq_zero_of_hausdorff hn hΩ (hu.hausdorffMeasure_densitySet_diff_jumpSet hn hΩ)
  have hTΘ : strainMeasure Ω u (T \ densitySet Ω u) = 0 := by
    have : T \ densitySet Ω u ⊆ ⋃ i, BV.lipGraph (e i) (g i) \ densitySet Ω u := fun x hx ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1.1
      exact mem_iUnion.2 ⟨i, hi, hx.2⟩
    refine measure_mono_null this (measure_iUnion_null fun i ↦ ?_)
    exact strainMeasure_diff_densitySet hn (sigmaFinite_lipGraph hn (he i) (hg i)) h
  have hJΘ := hu.jumpSetL1_subset_densitySet (by omega) hΩ
  refine ⟨T, hTm, inter_subset_right, ?_, ⟨e, g, L, he, hg, fun x hx ↦ hx.1⟩, ?_, ?_⟩
  · exact measure_mono_null inter_subset_left
      (measure_iUnion_null fun i ↦ volume_lipGraph (by omega) (he i) (hg i))
  · refine ae_eq_set.2 ⟨hJT, measure_mono_null (fun x hx ↦ ?_) (measure_union_null hTΘ hΘJ)⟩
    by_cases hxΘ : x ∈ densitySet Ω u
    · exact Or.inr ⟨hxΘ, hx.2⟩
    · exact Or.inl ⟨hx.1, hxΘ⟩
  · refine ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ ?_) (measure_union_null hΘJ hJT), hTΘ⟩
    by_cases hxJ : x ∈ jumpSetL1 Ω u
    · exact Or.inr ⟨hxJ, hx.2⟩
    · exact Or.inl ⟨hx.1, hxJ⟩

/-! ### Jump part and Cantor part -/

/-- `|E^s u| = |E^j u| + |E^c u|`, with `|E^j u| = |Eu| ⌞ J_u`. -/
theorem InBDloc.strainSing_eq_add (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    strainSing Ω u = strainJump Ω u + strainCantor Ω u := by
  obtain ⟨T, hTm, -, hT0, -, hJT, -⟩ := hu.exists_ae_eq_jumpSetL1 hn hΩ
  have hac : strainSing Ω u ≪ strainMeasure Ω u :=
    Measure.absolutelyContinuous_of_le (strainSing_le Ω u)
  have hJT' : jumpSetL1 Ω u =ᵐ[strainSing Ω u] T := hac.ae_le hJT
  have hC : strainCantor Ω u = (strainSing Ω u).restrict Tᶜ :=
    Measure.restrict_congr_set hJT'.compl
  have hJ : strainJump Ω u = (strainMeasure Ω u).restrict T := Measure.restrict_congr_set hJT
  have hA : (volume.withDensity fun x ↦ ‖strainDensity Ω u x‖ₑ).restrict T = 0 := by
    rw [Measure.restrict_eq_zero, withDensity_apply _ hTm, Measure.restrict_eq_zero.2 hT0,
      lintegral_zero_measure]
  rw [hC, hJ]
  conv_rhs => rw [hu.strainMeasure_eq_add hΩ, Measure.restrict_add, hA, zero_add]
  exact (Measure.restrict_add_restrict_compl hTm).symm

/-- **The structure of `Eu`**: `|Eu| = |e(u)| dx + |E^j u| + |E^c u|`. -/
theorem InBDloc.strainMeasure_eq_add_add (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    strainMeasure Ω u = volume.withDensity (fun x ↦ ‖strainDensity Ω u x‖ₑ) +
      strainJump Ω u + strainCantor Ω u := by
  rw [add_assoc, ← hu.strainSing_eq_add hn hΩ]
  exact hu.strainMeasure_eq_add hΩ

/-- The jump part is also `|Eu| ⌞ Θ_u`. -/
theorem InBDloc.strainJump_eq_restrict_densitySet (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) : strainJump Ω u = (strainMeasure Ω u).restrict (densitySet Ω u) := by
  obtain ⟨T, -, -, -, -, hJT, hΘT⟩ := hu.exists_ae_eq_jumpSetL1 hn hΩ
  exact Measure.restrict_congr_set (hJT.trans hΘT.symm)

theorem InBDloc.strainJump_mutuallySingular (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    strainJump Ω u ⟂ₘ volume := by
  obtain ⟨T, hTm, -, hT0, -, hJT, -⟩ := hu.exists_ae_eq_jumpSetL1 hn hΩ
  rw [strainJump, Measure.restrict_congr_set hJT]
  refine ⟨Tᶜ, hTm.compl, ?_, by rwa [compl_compl]⟩
  rw [Measure.restrict_apply hTm.compl, compl_inter_self, measure_empty]

theorem strainCantor_le (Ω : Set (E n)) (u : E n → E n) : strainCantor Ω u ≤ strainSing Ω u :=
  Measure.restrict_le_self

theorem strainCantor_mutuallySingular (Ω : Set (E n)) (u : E n → E n) :
    strainCantor Ω u ⟂ₘ volume :=
  (strainSing_mutuallySingular Ω u).restrict _

/-- **The Cantor part does not charge `ℋ^{n-1}`-σ-finite sets.** -/
theorem InBDloc.strainCantor_eq_zero_of_sigmaFinite (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) {B : Set (E n)} (hB : SigmaFinite (μH[(n : ℝ) - 1].restrict B)) :
    strainCantor Ω u B = 0 := by
  obtain ⟨T, hTm, -, -, -, hJT, hΘT⟩ := hu.exists_ae_eq_jumpSetL1 hn hΩ
  have hac : strainSing Ω u ≪ strainMeasure Ω u :=
    Measure.absolutelyContinuous_of_le (strainSing_le Ω u)
  have hJT' : jumpSetL1 Ω u =ᵐ[strainSing Ω u] T := hac.ae_le hJT
  have hC : strainCantor Ω u = (strainSing Ω u).restrict Tᶜ :=
    Measure.restrict_congr_set hJT'.compl
  rw [hC]
  refine le_antisymm ?_ bot_le
  calc (strainSing Ω u).restrict Tᶜ B ≤ (strainMeasure Ω u).restrict Tᶜ B :=
        Measure.restrict_mono subset_rfl (strainSing_le Ω u) B
    _ = strainMeasure Ω u (B ∩ Tᶜ) := Measure.restrict_apply' hTm.compl
    _ ≤ strainMeasure Ω u ((B \ densitySet Ω u) ∪ (densitySet Ω u \ T)) := by
        refine measure_mono fun x hx ↦ ?_
        by_cases hxΘ : x ∈ densitySet Ω u
        · exact Or.inr ⟨hxΘ, hx.2⟩
        · exact Or.inl ⟨hx.1, hxΘ⟩
    _ = 0 := measure_union_null
        (strainMeasure_diff_densitySet hn hB (hu.isStrain_strainPolar hΩ))
        (ae_eq_set.1 hΘT).1

end BD
