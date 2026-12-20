/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Slicing.Basic
import BV.Slicing.Density
import BV.Slicing.Atoms

/-!
# Fine properties of the slices of fields of bounded deformation

With the notation of `BD/Slicing/Basic.lean` (slices `u^ξ_y (t) = ⟨u (Φ (y, t)), ξ⟩`):

* the absolutely continuous part of `Du^ξ_y` has the density `⟨e(u) ξ, ξ⟩` along the slice;
* the jump part of `⟨Eu ξ, ξ⟩` disintegrates into the atoms of `Du^ξ_y` on the countable slices of
  the jump set (for `Φ (y, t) = J y + t ξ`, `|ξ| = 1`);
* almost every slice of an `SBD` field is `SBV`.

## Main declarations

* `InBD.integrable_quad_strainDensity`, `InBD.exists_null_set_quad`: `⟨Eu ξ, ξ⟩ = ⟨e(u) ξ, ξ⟩ dx`
  outside a Lebesgue null set.
* `InBD.ae_derivDensity_slice`: the density of the absolutely continuous part of `Du^ξ_y` is
  `⟨e(u) ξ, ξ⟩` along the slice.
* `ae_countable_slice`: slices of graph-rectifiable sets are countable for a.e. `y`.
* `IsSBD.ae_isSBV_slice`: almost every slice of an `SBD` field is `SBV`.
* `InBD.exists_slice_jump`: slices of the jump part of `⟨Eu ξ, ξ⟩`.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter Topology BV Metric Module
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-- `⟨e(u) ξ, ξ⟩ ∈ L¹`. -/
theorem InBD.integrable_quad_strainDensity (hΩ : IsOpen Ω) (hu : InBD Ω u) (ξ : E n) :
    Integrable fun z ↦ quad (strainDensity Ω u z) ξ := by
  have := hu.isFiniteMeasure
  set m := strainMeasure Ω u
  have hg : Integrable (fun z ↦ quad (strainPolar Ω u z) ξ)
      (volume.withDensity (m.rnDeriv volume)) :=
    (hu.hasDirDeriv hΩ ξ).integrable.mono_measure (Measure.withDensity_rnDeriv_le _ _)
  rw [integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _)] at hg
  refine hg.congr (ae_of_all _ fun z ↦ ?_)
  simp only [strainDensity, quad_smul_left, smul_eq_mul, m]

/-- `⟨Eu ξ, ξ⟩ = ⟨e(u) ξ, ξ⟩ dx` outside of a Lebesgue null set. -/
theorem InBD.exists_null_set_quad (hu : InBD Ω u) (ξ : E n) :
    ∃ N : Set (E n), MeasurableSet N ∧ volume N = 0 ∧ ∀ {B : Set (E n)}, MeasurableSet B →
      ∫ z in B \ N, quad (strainPolar Ω u z) ξ ∂(strainMeasure Ω u) =
        ∫ z in B, quad (strainDensity Ω u z) ξ := by
  have := hu.isFiniteMeasure
  set m := strainMeasure Ω u
  obtain ⟨S, hS, hS0, hSc⟩ := Measure.mutuallySingular_singularPart m volume
  refine ⟨Sᶜ, hS.compl, hSc, fun {B} hB ↦ ?_⟩
  have hA : MeasurableSet (B \ Sᶜ) := hB.diff hS.compl
  have hdec : m = m.singularPart volume + volume.withDensity (m.rnDeriv volume) :=
    Measure.haveLebesgueDecomposition_add _ _
  have h0 : (m.singularPart volume).restrict (B \ Sᶜ) = 0 :=
    Measure.restrict_eq_zero.2 (measure_mono_null (fun x hx ↦ not_not.1 hx.2) hS0)
  calc ∫ z in B \ Sᶜ, quad (strainPolar Ω u z) ξ ∂m
      = ∫ z in B \ Sᶜ, quad (strainPolar Ω u z) ξ ∂(volume.withDensity (m.rnDeriv volume)) := by
        conv_lhs => rw [hdec]
        rw [Measure.restrict_add, h0, zero_add]
    _ = ∫ z in B \ Sᶜ, (m.rnDeriv volume z).toReal • quad (strainPolar Ω u z) ξ := by
        rw [restrict_withDensity hA, integral_withDensity_eq_integral_toReal_smul
          (Measure.measurable_rnDeriv _ _) (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _))]
    _ = ∫ z in B \ Sᶜ, quad (strainDensity Ω u z) ξ :=
        integral_congr_ae (ae_of_all _ fun z ↦ by simp only [strainDensity,
          quad_smul_left, smul_eq_mul, m])
    _ = ∫ z in B, quad (strainDensity Ω u z) ξ := setIntegral_congr_set (sdiff_null_ae_eq_self hSc)
/-! ### The absolutely continuous part of the slices -/

section AbsolutelyContinuous

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [SFinite (volume : Measure W)] {Φ : (W × ℝ) ≃L[ℝ] E n}
  (hΦ : MeasurePreserving Φ (volume : Measure (W × ℝ)) volume)

include hΦ

omit [SFinite (volume : Measure W)] in
/-- **The absolutely continuous part of the slices**: `∇u^ξ_y(t) = ⟨e(u)(Φ(y, t)) ξ, ξ⟩` for a.e.
`y` and a.e. `t`. -/
theorem InBD.ae_derivDensity_slice [SigmaFinite (volume : Measure W)] (hΩ : IsOpen Ω)
    (hum : Measurable u) (hu : InBD Ω u) :
    ∀ᵐ y : W, ∀ᵐ t : ℝ, derivDensityExt (sliceOpens Φ ⟨Ω, hΩ⟩ y)
        (slice Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y) t 1 =
      quad (strainDensity Ω u (Φ (y, t))) (sliceDir Φ) := by
  obtain ⟨N, hN, hN0, hNv⟩ := hu.exists_null_set_quad (sliceDir Φ)
  exact HasDirDeriv.ae_derivDensity_slice (s := fun x ↦ quad (strainPolar Ω u x) (sliceDir Φ))
    (h := fun z ↦ quad (strainDensity Ω u z) (sliceDir Φ)) hΦ (hum.inner measurable_const)
    (hu.hasDirDeriv hΩ _) (hu.integrable_quad_strainDensity hΩ _) hN hN0 hNv

end AbsolutelyContinuous

/-! ### Slices of special fields of bounded deformation -/

section SBV

open BV.Euclidean

variable {k : ℕ} (hk : k + 1 = n) {ξ : E n} (hξ : ‖ξ‖ = 1) (J : E k →ₗᵢ[ℝ] E n)
  (hJ : ∀ y, ⟪J y, ξ⟫ = 0)

include hk hξ hJ in
/-- The slices `{t | J y + t ξ ∈ T}` of a graph-rectifiable set `T` are countable for a.e. `y`. -/
theorem ae_countable_slice (hn : 2 ≤ n) {T : Set (E n)} (hT : BV.IsGraphRectifiable T) :
    ∀ᵐ y : E k, {t : ℝ | J y + t • ξ ∈ T}.Countable := by
  obtain ⟨e, g, L, he, hg, hTsub⟩ := hT
  have hfin : ∀ i j : ℕ, ∀ᵐ y : E k,
      {t : ℝ | J y + t • ξ ∈ BV.lipGraph (e i) (g i) ∩ closedBall 0 j}.Finite := fun i j ↦ by
    refine BV.ae_finite_slice (m := k) (by simpa using hk) hξ J hJ ?_
    have h1 := (isFiniteMeasureOnCompacts_lipGraph hn (he i) (hg i)).lt_top_of_isCompact
      (isCompact_closedBall (0 : E n) j)
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm] at h1
    have hkn : ((k : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [← hk]; push_cast; ring
    rw [hkn]; exact h1.ne
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hfin i j] with y hy
  refine (countable_iUnion fun i ↦ countable_iUnion fun j ↦ (hy i j).countable).mono ?_
  intro t ht
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hTsub ht)
  refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⌈‖J y + t • ξ‖⌉₊, hi, ?_⟩⟩
  rw [mem_closedBall_zero_iff]; exact Nat.le_ceil _

/-- **Slices of `SBD` fields are `SBV`**: for `u ∈ SBD(Ω)`, a unit vector `ξ` and an isometry `J` of
`ℝ^{n-1}` onto `ξ^⊥`, the slice `t ↦ ⟨u (J y + t ξ), ξ⟩` is in `SBV(Ω^ξ_y)` for a.e. `y`. -/
theorem IsSBD.ae_isSBV_slice (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hum : Measurable u) (hu : IsSBD Ω u) :
    ∀ᵐ y, IsSBV (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y) fun t ↦ ⟪u (J y + t • ξ), ξ⟫ := by
  have hdim : finrank ℝ (E k) + 1 = finrank ℝ (E n) := by simpa using hk
  set Φ := dirEquiv J hξ hJ hdim
  have hΦ : MeasurePreserving Φ (volume : Measure (E k × ℝ)) volume :=
    measurePreserving_dirEquiv J hξ hJ hdim
  have hdir : sliceDir Φ = ξ := sliceDir_dirEquiv J hξ hJ hdim
  have hBD := hu.1
  have hD : HasDirDeriv ⟨Ω, hΩ⟩ (fun x ↦ ⟪u x, ξ⟫) (sliceDir Φ) (strainMeasure Ω u)
      (fun x ↦ quad (strainPolar Ω u x) ξ) := by
    rw [hdir]; exact hBD.hasDirDeriv hΩ ξ
  have hfm : Measurable fun x ↦ ⟪u x, ξ⟫ := hum.inner measurable_const
  obtain ⟨N, hN, hN0, hNv⟩ := hBD.exists_null_set_quad ξ
  obtain ⟨T, hTm, -, -, ⟨e, g, L, he, hg, hTsub⟩, hJT, -⟩ :=
    hBD.inBDloc.exists_ae_eq_jumpSetL1 hn hΩ
  -- `|Eu|` does not charge `N ∖ T`
  have hNT : ∫⁻ z in N \ T, ‖quad (strainPolar Ω u z) ξ‖ₑ ∂(strainMeasure Ω u) = 0 := by
    refine setLIntegral_measure_zero _ _ ?_
    rw [hBD.inBDloc.strainMeasure_eq_add_add hn hΩ, hu.2, add_zero, add_apply,
      strainJump, Measure.restrict_congr_set hJT, Measure.restrict_apply (hN.diff hTm),
      sdiff_inter_self, measure_empty, add_zero]
    exact withDensity_absolutelyContinuous _ _ (measure_mono_null sdiff_subset hN0)
  have hsing := hD.ae_derivSing_slice_compl hΦ hfm (hBD.integrable_quad_strainDensity hΩ ξ) hN
    hNv hTm hNT
  filter_upwards [hsing, ae_countable_slice hk hξ J hJ hn ⟨e, g, L, he, hg, hTsub⟩,
    hD.ae_memBV_slice hΦ hfm] with y hy hyc hyBV
  exact hyBV.isSBV_of_countable (hyc.preimage Subtype.val_injective) hy

/-- **Slices of the jump part**: for `u ∈ BD(Ω)` there is a Borel graph-rectifiable set `T`,
equal to the jump set `J_u` up to a `|Eu|`-null set, such that
`⟨E^j u ξ, ξ⟩(B) = ∫ Du^ξ_y((B ∩ T)^ξ_y) dy` and `|⟨E^j u ξ, ξ⟩|(B) = ∫ |Du^ξ_y|((B ∩ T)^ξ_y) dy`
for Borel `B`, and for a.e. `y` the slice `T^ξ_y` is countable and `|Du^ξ_y|` is carried on it by
atoms at approximate discontinuity points of `u^ξ_y`. -/
theorem InBD.exists_slice_jump (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u) :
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
            approxDiscSetIn (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y)
              (fun t ↦ ⟪u (J y + t • ξ), ξ⟫)) = 0 := by
  have hdim : finrank ℝ (E k) + 1 = finrank ℝ (E n) := by simpa using hk
  have hΦ := measurePreserving_dirEquiv J hξ hJ hdim
  have hdir : sliceDir (dirEquiv J hξ hJ hdim) = ξ := sliceDir_dirEquiv J hξ hJ hdim
  obtain ⟨T, hTm, -, -, hTr, hJT, -⟩ := hu.inBDloc.exists_ae_eq_jumpSetL1 hn hΩ
  have hjump : strainJump Ω u = (strainMeasure Ω u).restrict T := by
    rw [strainJump, Measure.restrict_congr_set hJT]
  have hBV := hu.ae_memBV_slice hΦ hΩ hum
  rw [hdir] at hBV
  refine ⟨T, hTm, hTr, hJT, fun {B} hB ↦ ?_, fun {B} hB ↦ ?_, ?_⟩
  · have h := (hu.integral_slice_deriv hΦ hΩ hum (hB.inter hTm)).2
    rw [hdir] at h
    rw [hjump, Measure.restrict_restrict hB, ← h]
    refine integral_congr_ae ?_
    filter_upwards [hBV] with y hy
    exact (hy.lineDerivMeasure_preimage 1 (measurableSet_slicePreimage (hB.inter hTm) y)).symm
  · have h := (hu.lintegral_sliceVar hΦ hΩ hum (hB.inter hTm)).2
    rw [hdir] at h
    rw [hjump, Measure.restrict_restrict hB]
    exact h
  · filter_upwards [ae_countable_slice hk hξ J hJ hn hTr, hBV] with y hyc hy
    refine ⟨hyc, ?_⟩
    have hc : (Subtype.val ⁻¹' {t | J y + t • ξ ∈ T} \
        approxDiscSetIn (lineSlice hk hξ J hJ ⟨Ω, hΩ⟩ y)
          (fun t ↦ ⟪u (J y + t • ξ), ξ⟫)).Countable :=
      (hyc.preimage Subtype.val_injective).mono sdiff_subset
    rw [← biUnion_of_singleton (Subtype.val ⁻¹' _ \ _)]
    exact (measure_biUnion_null_iff hc).2 fun z hz ↦ hy.totalVariation_singleton_eq_zero hz.2

end SBV

end BD
