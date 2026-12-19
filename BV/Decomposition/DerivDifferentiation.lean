/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Decomposition.W11
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Lebesgue points of `f`, `∇f` and the density of `|D^s f|`

For `f ∈ BV(Ω)`, almost every `x ∈ Ω` is simultaneously
* a Lebesgue point of `f`,
* a Lebesgue point of the density `∇f` (extended by zero outside `Ω`), and
* a point where `|D^s f|(B_r(x)) / |B_r(x)| → 0`.

## Main declarations

* `derivDensityExt Ω f`: the extension by zero of `∇f` to `E`; `integrable_derivDensityExt`.
* `lintegral_subtype_derivDensity`: transfer of integrals between the subtype `Ω` and `E`.
* `singMeasure Ω f`: the measure `|D^s f|` pushed forward to `E`; it is singular w.r.t. `volume`.
* `MemBV.ae_tendsto_lebesgue`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

open Classical in
/-- The density `∇f` extended by zero to `E`. -/
def derivDensityExt (Ω : Opens E) (f : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  if h : x ∈ (Ω : Set E) then derivDensity Ω f ⟨x, h⟩ else 0

omit [(volume : Measure E).IsAddHaarMeasure] in
theorem derivDensityExt_of_mem (f : E → ℝ) {x : E} (hx : x ∈ (Ω : Set E)) :
    derivDensityExt Ω f x = derivDensity Ω f ⟨x, hx⟩ := by simp [derivDensityExt, hx]

omit [(volume : Measure E).IsAddHaarMeasure] in
theorem derivDensityExt_of_notMem (f : E → ℝ) {x : E} (hx : x ∉ (Ω : Set E)) :
    derivDensityExt Ω f x = 0 := by simp [derivDensityExt, hx]

omit [(volume : Measure E).IsAddHaarMeasure] in
theorem integrable_derivDensityExt (f : E → ℝ) : Integrable (derivDensityExt Ω f) := by
  have hsupp : Function.support (derivDensityExt Ω f) ⊆ (Ω : Set E) := fun x hx ↦ by
    by_contra h
    exact hx (derivDensityExt_of_notMem f h)
  refine (integrableOn_iff_integrable_of_support_subset (f := derivDensityExt Ω f) hsupp).1
    ((integrableOn_iff_comap_subtypeVal Ω.isOpen.measurableSet).2 ?_)
  refine (integrable_derivDensity (Ω := Ω) f).congr (Eventually.of_forall fun x ↦ ?_)
  simp [derivDensityExt_of_mem f x.2]

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- Transfer of lintegrals of `‖∇f - c‖` between the subtype `Ω` and `E`. -/
theorem lintegral_subtype_derivDensity (f : E → ℝ) (c : E →L[ℝ] ℝ) {A : Set E}
    (hA : MeasurableSet A) :
    ∫⁻ x in Subtype.val ⁻¹' A, ‖derivDensity Ω f x - c‖ₑ ∂(Opens.leb Ω) =
      ∫⁻ y in A ∩ (Ω : Set E), ‖derivDensityExt Ω f y - c‖ₑ := by
  rw [← lintegral_indicator (measurable_subtype_coe hA)]
  have h1 : ∀ x : Ω, (Subtype.val ⁻¹' A : Set Ω).indicator (fun x ↦ ‖derivDensity Ω f x - c‖ₑ) x =
      A.indicator (fun y ↦ ‖derivDensityExt Ω f y - c‖ₑ) (x : E) := fun x ↦ by
    by_cases hx : (x : E) ∈ A
    · simp [Set.indicator, hx, derivDensityExt_of_mem f x.2]
    · simp [Set.indicator, hx]
  simp_rw [h1]
  have := lintegral_subtype_comap (μ := (volume : Measure E)) Ω.isOpen.measurableSet
    (A.indicator (fun y ↦ ‖derivDensityExt Ω f y - c‖ₑ))
  refine this.trans ?_
  rw [setLIntegral_indicator hA, Set.inter_comm]

variable (Ω) in
/-- The singular part `|D^s f|` as a measure on `E` (pushforward from the subtype `Ω`). -/
def singMeasure (f : E → ℝ) : Measure E :=
  ((derivSing Ω f).variation (V := E →L[ℝ] ℝ)).map Subtype.val

omit [(volume : Measure E).IsAddHaarMeasure] in
theorem singMeasure_apply (f : E → ℝ) {A : Set E} (hA : MeasurableSet A) :
    singMeasure Ω f A = (derivSing Ω f).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' A) :=
  Measure.map_apply measurable_subtype_coe hA

theorem MemBV.isFiniteMeasure_singMeasure {f : E → ℝ} (_hf : MemBV Ω f) :
    IsFiniteMeasure (singMeasure Ω f) := by
  have hle : (derivSing Ω f).variation (V := E →L[ℝ] ℝ) ≤ totalVariation Ω f := by
    rw [totalVariation_eq_add]; exact Measure.le_add_left le_rfl
  have : IsFiniteMeasure ((derivSing Ω f).variation (V := E →L[ℝ] ℝ)) :=
    isFiniteMeasure_of_le _ hle
  exact inferInstanceAs (IsFiniteMeasure (Measure.map _ _))

/-- `|D^s f|` is singular with respect to Lebesgue measure. -/
theorem singMeasure_mutuallySingular (f : E → ℝ) :
    singMeasure Ω f ⟂ₘ (volume : Measure E) := by
  obtain ⟨N, hN, hN0, hNs⟩ := exists_null_set_derivSing (Ω := Ω) f
  have hemb := MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  have hNm : MeasurableSet (Subtype.val '' N : Set E) := hemb.measurableSet_image.2 hN
  refine ⟨(Subtype.val '' N : Set E)ᶜ, hNm.compl, ?_, ?_⟩
  · rw [singMeasure_apply f hNm.compl]
    have : (Subtype.val ⁻¹' (Subtype.val '' N : Set E)ᶜ : Set Ω) = Nᶜ := by
      ext x; simp
    rw [this]; exact hNs
  · rw [compl_compl]
    have := hemb.comap_apply (μ := (volume : Measure E)) N
    exact this.symm.trans hN0

/-- Lebesgue differentiation for the average of `‖g y - g x‖` over small closed balls. -/
theorem ae_tendsto_setAverage_norm_sub {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : LocallyIntegrable g) :
    ∀ᵐ x : E, Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r, ‖g y - g x‖) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (volume : Measure E) hg 1]
    with x hx
  exact hx (fun _ : ℝ ↦ x) id tendsto_id
    (eventually_nhdsWithin_of_forall fun r hr ↦ by simp [le_of_lt (mem_Ioi.1 hr)])

/-- **Lebesgue points.** For `f ∈ BV(Ω)`, almost every `x ∈ Ω` is a Lebesgue point of `f` and of
`∇f`, and satisfies `|D^s f|(B_r(x)) / |B_r(x)| → 0`. -/
theorem MemBV.ae_tendsto_lebesgue {f : E → ℝ} (hf : MemBV Ω f) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set E)),
      Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r, |f y - f x|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r,
        ‖derivDensityExt Ω f y - derivDensityExt Ω f x‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ (derivSing Ω f).variation (V := E →L[ℝ] ℝ)
        (Subtype.val ⁻¹' closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
  have hf0 : Integrable ((Ω : Set E).indicator f) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1
  have h1 := ae_tendsto_setAverage_norm_sub hf0.locallyIntegrable
  have h2 :=
    ae_tendsto_setAverage_norm_sub (integrable_derivDensityExt (Ω := Ω) f).locallyIntegrable
  have := hf.isFiniteMeasure_singMeasure
  have h3 := Besicovitch.ae_tendsto_rnDeriv (singMeasure Ω f) (volume : Measure E)
  have h4 := (singMeasure_mutuallySingular (Ω := Ω) f).rnDeriv_ae_eq_zero
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_of_ae h3,
    ae_restrict_of_ae h4, ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hx3 hx4 hxΩ
  refine ⟨?_, hx2, ?_⟩
  · -- the averages of `|f y - f x|` and `|f₀ y - f₀ x|` agree for small `r`
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
    refine (hx1.congr' ?_)
    filter_upwards [eventually_nhdsWithin_of_forall fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ hr,
      Ioo_mem_nhdsGT hε] with r hr0 hr
    refine setAverage_congr_fun measurableSet_closedBall (Eventually.of_forall fun y hy ↦ ?_)
    have hy' : y ∈ (Ω : Set E) :=
      hball (lt_of_le_of_lt (mem_closedBall.1 hy) hr.2)
    simp [indicator_of_mem hy', indicator_of_mem hxΩ, Real.norm_eq_abs]
  · rw [hx4] at hx3
    refine hx3.congr fun r ↦ ?_
    rw [singMeasure_apply f measurableSet_closedBall]

end BV
