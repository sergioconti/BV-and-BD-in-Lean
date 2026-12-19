/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Inequalities.SmoothVariation

/-!
# `∫_Ω ‖∇u‖ ≤ V(u, Ω)` for `u` smooth on `Ω`

## Main declarations

* `lintegral_enorm_fderiv_le_variation_of_contDiffOn`: `∫_Ω ‖∇u‖ ≤ V(u, Ω)` for `u` smooth on `Ω`
  (not necessarily on `E`).
* `lintegral_enorm_fderiv_le_variation_of_contDiffOn_compact`: `∫_{int K} ‖∇u‖ ≤ V(u, Ω)` for
  compact `K ⊆ Ω`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

/-- A test function times a function smooth on `Ω` is smooth on `E`. -/
theorem contDiff_testFunction_mul {u : E → ℝ} {Ω : Opens E}
    (hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u Ω) (χ : 𝓓(Ω, ℝ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ χ x * u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ (Ω : Set E)
  · exact χ.contDiff.contDiffAt.mul (hu.contDiffAt (Ω.isOpen.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h ↦ hx (χ.tsupport_subset h)
    have h0 : (fun y ↦ χ y * u y) =ᶠ[nhds x] fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport (χ : E → ℝ)).isOpen_compl.mem_nhds hx'] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- Compact version: `∫_{int K} ‖∇u‖ ≤ V(u, Ω)` for `K ⊆ Ω` compact. -/
theorem lintegral_enorm_fderiv_le_variation_of_contDiffOn_compact {u : E → ℝ} {Ω : Opens E}
    (hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u Ω) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∫⁻ x in interior K, ‖fderiv ℝ u x‖ₑ ≤ variation Ω u := by
  obtain ⟨χ, -, hχ1, hχt⟩ := exists_cutoff (Ω := Ω) hK Ω.isOpen hKΩ le_rfl
  let θ : 𝓓(Ω, ℝ) := ⟨fun x ↦ χ x * u x, contDiff_testFunction_mul hu χ,
    χ.hasCompactSupport.mul_right, (tsupport_mul_subset_left).trans χ.tsupport_subset⟩
  set U : Opens E := ⟨interior K, isOpen_interior⟩ with hU
  have hUΩ : U ≤ Ω := fun x hx ↦ hKΩ (interior_subset hx)
  have hθu : ∀ x ∈ interior K, θ x = u x := fun x hx ↦ by
    change χ x * u x = u x
    rw [hχ1 x (interior_subset hx), one_mul]
  have hθ := (TestFunction.isW11 θ).memBV
  have h0 : MemBV Ω (0 : E → ℝ) := by simpa using hθ.sub hθ
  have h := h0.variation_sub_testFunction_eq θ hUΩ
  rw [zero_sub, variation_neg] at h
  have e1 : ∫⁻ x in interior K, ‖fderiv ℝ u x‖ₑ ≤
      ∫⁻ x in Subtype.val ⁻¹' ((U : Opens E) : Set E),
        ‖derivDensity Ω (0 : E → ℝ) x - fderiv ℝ θ x‖ₑ ∂(Opens.leb Ω) := by
    have hd : ∀ x ∈ interior K, fderiv ℝ u x = fderiv ℝ θ x := fun x hx ↦
      (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
        fun y hy ↦ (hθu y hy).symm))
    have hm : MeasurableSet (Subtype.val ⁻¹' (interior K) : Set Ω) :=
      measurable_subtype_coe isOpen_interior.measurableSet
    have hae : ∀ᵐ x ∂(Opens.leb Ω), x ∈ (Subtype.val ⁻¹' (interior K) : Set Ω) →
        ‖fderiv ℝ u x‖ₑ = ‖derivDensity Ω (0 : E → ℝ) x - fderiv ℝ θ x‖ₑ := by
      filter_upwards [derivDensity_zero Ω] with x hx hxK
      simp only [hx, zero_sub, eNorm_neg]
      rw [hd x hxK]
    change _ ≤ ∫⁻ x in Subtype.val ⁻¹' (interior K), _ ∂(Opens.leb Ω)
    rw [← setLIntegral_congr_fun_ae hm hae, ← lintegral_indicator hm]
    have h2 : ∫⁻ x : Ω, (interior K).indicator (fun x ↦ ‖fderiv ℝ u x‖ₑ) x.val ∂(Opens.leb Ω) =
        ∫⁻ x in (Ω : Set E), (interior K).indicator (fun x ↦ ‖fderiv ℝ u x‖ₑ) x :=
      lintegral_subtype_comap (μ := (volume : Measure E)) Ω.isOpen.measurableSet
        ((interior K).indicator fun x ↦ ‖fderiv ℝ u x‖ₑ)
    have h3 : (fun x : Ω ↦ (Subtype.val ⁻¹' (interior K) : Set Ω).indicator
        (fun x : Ω ↦ ‖fderiv ℝ u x.val‖ₑ) x) =
        fun x : Ω ↦ (interior K).indicator (fun x ↦ ‖fderiv ℝ u x‖ₑ) x.val := by
      ext x
      by_cases hx : x.val ∈ interior K <;> simp [Set.indicator, hx]
    rw [h3, h2, lintegral_indicator isOpen_interior.measurableSet,
      Measure.restrict_restrict isOpen_interior.measurableSet,
      inter_eq_left.2 ((interior_subset).trans hKΩ)]
  have e2 : variation U (⇑θ) = variation U u :=
    variation_congr_ae ((ae_restrict_iff' U.isOpen.measurableSet).2
      (Eventually.of_forall hθu))
  calc ∫⁻ x in interior K, ‖fderiv ℝ u x‖ₑ ≤ variation U (⇑θ) := by
        rw [h]
        exact e1.trans le_self_add
    _ = variation U u := e2
    _ ≤ variation Ω u := variation_mono hUΩ u

/-- For `u` smooth on `Ω` (not necessarily globally), `∫_Ω ‖∇u‖ ≤ V(u, Ω)`. -/
theorem lintegral_enorm_fderiv_le_variation_of_contDiffOn {u : E → ℝ} {Ω : Opens E}
    (hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u Ω) :
    ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ ≤ variation Ω u := by
  have : LocallyCompactSpace Ω := Ω.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let K : CompactExhaustion Ω := CompactExhaustion.choice Ω
  let V : ℕ → Set E := fun n ↦ Subtype.val '' interior (K n)
  have hVopen : ∀ n, IsOpen (V n) := fun n ↦ Ω.isOpen.isOpenMap_subtype_val _ isOpen_interior
  have hVsub : ∀ n, V n ⊆ interior (Subtype.val '' K n) := fun n ↦
    interior_maximal (image_mono interior_subset) (hVopen n)
  have hVmono : Monotone V := fun m n hmn ↦
    image_mono (interior_mono (K.subset hmn))
  have hVU : (⋃ n, V n) = (Ω : Set E) := by
    refine subset_antisymm (iUnion_subset fun n ↦ ?_) fun x hx ↦ ?_
    · rintro _ ⟨y, -, rfl⟩; exact y.2
    · obtain ⟨n, hn⟩ := K.exists_mem (⟨x, hx⟩ : Ω)
      exact mem_iUnion.2 ⟨n + 1, ⟨⟨x, hx⟩, K.subset_interior_succ n hn, rfl⟩⟩
  have hm : Measurable fun x ↦ ‖fderiv ℝ u x‖ₑ := (measurable_fderiv ℝ u).eNorm
  have h1 : ∫⁻ x in (Ω : Set E), ‖fderiv ℝ u x‖ₑ =
      ⨆ n, ∫⁻ x, (V n).indicator (fun x ↦ ‖fderiv ℝ u x‖ₑ) x := by
    rw [← lintegral_indicator Ω.isOpen.measurableSet, ← lintegral_iSup]
    · congr 1; ext x
      by_cases hx : x ∈ (Ω : Set E)
      · rw [indicator_of_mem hx]
        obtain ⟨n, hn⟩ := mem_iUnion.1 (hVU ▸ hx)
        refine le_antisymm ?_ (iSup_le fun m ↦ indicator_le_self' (fun _ _ ↦ zero_le) x)
        exact le_iSup_of_le n (by rw [indicator_of_mem hn])
      · rw [indicator_of_notMem hx]
        refine (le_antisymm bot_le ?_)
        refine iSup_le fun n ↦ ?_
        rw [indicator_of_notMem fun h ↦ hx (hVU ▸ mem_iUnion.2 ⟨n, h⟩)]
    · exact fun n ↦ hm.indicator (hVopen n).measurableSet
    · intro m n hmn x
      exact indicator_le_indicator_of_subset (hVmono hmn) (fun _ ↦ zero_le) x
  rw [h1]
  refine iSup_le fun n ↦ ?_
  rw [lintegral_indicator (hVopen n).measurableSet]
  refine le_trans (lintegral_mono_set ?_)
    (lintegral_enorm_fderiv_le_variation_of_contDiffOn_compact hu
      ((K.isCompact n).image continuous_subtype_val) (image_subset_iff.2 fun y _ ↦ y.2))
  exact hVsub n

end BV
