/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.ReducedBoundary
import BV.Decomposition.PolarPairing

/-!
# Localization of `Df`

For open sets `Ω' ⊆ Ω` and `f ∈ BV(Ω)` the derivative of `f` on `Ω'` is the restriction to `Ω'`
of the derivative on `Ω`.

## Main declarations

* `MemBV.varPush_of_le`: `|Df|` on `Ω'` is `|Df| ⌞ Ω'`.
* `MemBV.polarExt_of_le`: the polar densities agree `|Df|`-a.e. on `Ω'`.
* `MemBV.lineDerivMeasure_of_le`: `D_v f (B)` does not depend on `Ω' ⊇ B`.
* `ballInter`: the exhaustion of `Ω` by the bounded open sets `Ω ∩ B_k(0)`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω Ω' : Opens E}

namespace BV

/-- `|Df|`, as a measure on `E`, is concentrated on `Ω`. -/
theorem varPush_compl (f : E → ℝ) : varPush Ω f (Ω : Set E)ᶜ = 0 := by
  rw [varPush, Measure.map_apply measurable_subtype_coe Ω.isOpen.measurableSet.compl,
    show (Subtype.val ⁻¹' (Ω : Set E)ᶜ : Set Ω) = ∅ from
      eq_empty_iff_forall_notMem.2 fun x hx ↦ hx x.2, measure_empty]

theorem varPush_restrict_self (f : E → ℝ) : (varPush Ω f).restrict (Ω : Set E) = varPush Ω f :=
  Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact varPush_compl f)

/-- `|Df|` and the polar density of `Df` on `Ω' ⊆ Ω`. -/
theorem MemBV.localization {f : E → ℝ} (hf : MemBV Ω f) (hΩ : Ω' ≤ Ω) :
    totalVariation Ω' f = (varPush Ω f).comap Subtype.val ∧
      polarDensity Ω' f =ᵐ[totalVariation Ω' f] fun x ↦ polarExt Ω f x := by
  have hf' : MemBV Ω' f := hf.mono hΩ
  have hΩm : MeasurableSet (Ω' : Set E) := Ω'.isOpen.measurableSet
  have hemb := measurableEmbedding_val (Ω := Ω')
  set m : Measure Ω' := (varPush Ω f).comap Subtype.val with hm
  have hfin : IsFiniteMeasure m := ⟨by
    rw [hm, hemb.comap_apply]; exact measure_lt_top _ _⟩
  have hmap : m.map Subtype.val = (varPush Ω f).restrict (Ω' : Set E) := by
    rw [hm, hemb.map_comap, Subtype.range_coe]
  set ν : Ω' → (E →L[ℝ] ℝ) := fun x ↦ polarExt Ω f x with hνdef
  have hν : Measurable ν := hf.measurable_polarExt.comp measurable_subtype_coe
  have hν1 : ∀ᵐ x ∂m, ‖ν x‖ = 1 := by
    have h := ae_restrict_of_ae (s := (Ω' : Set E)) hf.ae_norm_polarExt
    rw [← hmap] at h
    exact hemb.ae_map_iff.1 h
  have hνi : ∀ v : E, Integrable (fun x ↦ ν x v) m := fun v ↦ by
    refine Integrable.mono' (integrable_const ‖v‖)
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hν).aestronglyMeasurable ?_
    filter_upwards [hν1] with x hx
    simpa [hx] using (ν x).le_opNorm v
  have key : ∀ (v : E) {A : Set Ω'}, MeasurableSet A →
      lineDerivMeasure Ω' f v A = ∫ x in A, ((1 : ℝ≥0) : ℝ) * ν x v ∂m := by
    intro v A hA
    rw [hf'.lineDerivMeasure_eq_withDensityᵥ v (hνi v) fun ψ ↦ ?_, withDensityᵥ_apply (hνi v) hA]
    · simp
    obtain ⟨Ψ, hΨ⟩ := TestFunction.exists_extension_of_le hΩ ψ
    have h := hf.integral_mul_lineDeriv_eq_polar Ψ v
    rw [hΨ] at h
    rw [h]
    congr 1
    have h1 : ∫ z : Ω, ψ z * polarDensity Ω f z v ∂(totalVariation Ω f) =
        ∫ x, ψ x * polarExt Ω f x v ∂(varPush Ω f) := by
      rw [varPush, measurableEmbedding_val.integral_map]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [polarExt_coe])
    have h2 : ∫ z : Ω', ψ z * ν z v ∂m =
        ∫ x in (Ω' : Set E), ψ x * polarExt Ω f x v ∂(varPush Ω f) := by
      rw [← hmap, hemb.integral_map]
    rw [h1, h2, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [ψ.zero_on_compl hx]]
  have h := hf'.polar_unique hν hν1 (q := fun _ ↦ 1) measurable_const (integrable_const _) key
  refine ⟨?_, h.2⟩
  rw [h.1]; simp

/-- **`|Df|` on `Ω' ⊆ Ω` is the restriction of `|Df|` on `Ω`.** -/
theorem MemBV.varPush_of_le {f : E → ℝ} (hf : MemBV Ω f) (hΩ : Ω' ≤ Ω) :
    varPush Ω' f = (varPush Ω f).restrict (Ω' : Set E) := by
  rw [varPush, (hf.localization hΩ).1, measurableEmbedding_val.map_comap, Subtype.range_coe]

/-- The polar densities on `Ω' ⊆ Ω` agree. -/
theorem MemBV.polarExt_of_le {f : E → ℝ} (hf : MemBV Ω f) (hΩ : Ω' ≤ Ω) :
    polarExt Ω' f =ᵐ[varPush Ω' f] polarExt Ω f := by
  refine measurableEmbedding_val.ae_map_iff.2 ?_
  filter_upwards [(hf.localization hΩ).2] with x hx
  rw [polarExt_coe, hx]

/-- `D_v f (B) = ∫_B ν_f v d|Df|`, on Borel subsets of `E`. -/
theorem MemBV.lineDerivMeasure_preimage {f : E → ℝ} (hf : MemBV Ω f) (v : E) {B : Set E}
    (hB : MeasurableSet B) :
    lineDerivMeasure Ω f v (Subtype.val ⁻¹' B) = ∫ x in B, polarExt Ω f x v ∂(varPush Ω f) := by
  rw [hf.polarDensity_spec.2.2 v (measurable_subtype_coe hB), varPush,
    measurableEmbedding_val.setIntegral_map]
  exact setIntegral_congr_fun (measurable_subtype_coe hB) fun z _ ↦ by simp only [polarExt_coe]

/-- **Localization of `D_v f`**: for a Borel `B ⊆ Ω' ⊆ Ω`, `D_v f (B)` is the same on `Ω'` and
on `Ω`. -/
theorem MemBV.lineDerivMeasure_of_le {f : E → ℝ} (hf : MemBV Ω f) (hΩ : Ω' ≤ Ω) (v : E)
    {B : Set E} (hB : MeasurableSet B) (hBΩ : B ⊆ (Ω' : Set E)) :
    lineDerivMeasure Ω' f v (Subtype.val ⁻¹' B) = lineDerivMeasure Ω f v (Subtype.val ⁻¹' B) := by
  rw [(hf.mono hΩ).lineDerivMeasure_preimage v hB, hf.lineDerivMeasure_preimage v hB]
  have h : (varPush Ω' f).restrict B = (varPush Ω f).restrict B := by
    rw [hf.varPush_of_le hΩ, Measure.restrict_restrict_of_subset hBΩ]
  rw [← h]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hf.polarExt_of_le hΩ] with x hx
  rw [hx]

/-! ### Dependence on the representative -/

/-- `D_v f` only depends on `f` almost everywhere in `Ω`. -/
theorem MemBV.lineDerivMeasure_congr_ae {f f' : E → ℝ} (hf : MemBV Ω f)
    (h : f =ᵐ[volume.restrict Ω] f') (v : E) :
    lineDerivMeasure Ω f' v = lineDerivMeasure Ω f v := by
  have hG : Integrable (fun z ↦ polarDensity Ω f z v) (totalVariation Ω f) := by
    refine Integrable.mono' (integrable_const ‖v‖)
      (hf.polarDensity_spec.1.apply_continuousLinearMap v).aestronglyMeasurable ?_
    filter_upwards [hf.polarDensity_spec.2.1] with z hz
    simpa [hz] using (polarDensity Ω f z).le_opNorm v
  rw [hf.lineDerivMeasure_eq_withDensityᵥ v hG fun ψ ↦ hf.integral_mul_lineDeriv_eq_polar ψ v]
  refine (hf.congr_ae h).lineDerivMeasure_eq_withDensityᵥ v hG fun ψ ↦ ?_
  rw [← hf.integral_mul_lineDeriv_eq_polar ψ v]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 h] with y hy
  by_cases hyΩ : y ∈ (Ω : Set E)
  · rw [hy hyΩ]
  · have h0 : lineDeriv ℝ ψ y v = 0 := by
      have h1 : y ∉ tsupport ψ := fun h' ↦ hyΩ (ψ.tsupport_subset h')
      rw [((ψ.contDiff.differentiable (by simp)) y).lineDeriv_eq_fderiv,
        image_eq_zero_of_notMem_tsupport (f := fderiv ℝ ψ)
          fun h' ↦ h1 (tsupport_fderiv_subset ℝ h')]
      rfl
    rw [h0, mul_zero, mul_zero]

/-- `|Df|` and `ν_f` only depend on `f` almost everywhere in `Ω`. -/
theorem MemBV.varPush_congr_ae {f f' : E → ℝ} (hf : MemBV Ω f)
    (h : f =ᵐ[volume.restrict Ω] f') :
    varPush Ω f' = varPush Ω f ∧ polarExt Ω f' =ᵐ[varPush Ω f] polarExt Ω f := by
  have h1 := (hf.congr_ae h).polar_unique hf.polarDensity_spec.1 hf.polarDensity_spec.2.1
    (q := fun _ ↦ 1) measurable_const (integrable_const _) fun v A hA ↦ by
      rw [hf.lineDerivMeasure_congr_ae h v, hf.polarDensity_spec.2.2 v hA]; simp
  have h2 : totalVariation Ω f' = totalVariation Ω f := by rw [h1.1]; simp
  refine ⟨by rw [varPush, h2, varPush], ?_⟩
  refine measurableEmbedding_val.ae_map_iff.2 ?_
  rw [← h2]
  filter_upwards [h1.2] with x hx
  rw [polarExt_coe, polarExt_coe, hx]

/-! ### Exhaustion by bounded open sets -/

variable (Ω) in
/-- The bounded open set `Ω ∩ B_k(0)`. -/
def ballInter (k : ℕ) : Opens E := Ω ⊓ ⟨ball 0 k, isOpen_ball⟩

theorem ballInter_le (k : ℕ) : ballInter Ω k ≤ Ω := inf_le_left

theorem isBounded_ballInter (k : ℕ) : Bornology.IsBounded (ballInter Ω k : Set E) :=
  isBounded_ball.subset inter_subset_right

theorem monotone_ballInter : Monotone fun k ↦ (ballInter Ω k : Set E) := fun _ _ hkl _ hx ↦
  ⟨hx.1, ball_subset_ball (by exact_mod_cast hkl) hx.2⟩

theorem iUnion_ballInter : ⋃ k, (ballInter Ω k : Set E) = Ω := by
  ext x
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hk.1
  · obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.2 ⟨k, hx, by simpa using hk⟩

/-- A set is `|Df|`-null if it is so on each `Ω ∩ B_k(0)`. -/
theorem MemBV.varPush_eq_zero_of_ballInter {f : E → ℝ} (hf : MemBV Ω f) {A : Set E}
    (h : ∀ k, varPush (ballInter Ω k) f A = 0) : varPush Ω f A = 0 := by
  rw [← varPush_restrict_self, Measure.restrict_apply' Ω.isOpen.measurableSet,
    ← iUnion_ballInter (Ω := Ω), inter_iUnion]
  refine measure_iUnion_null fun k ↦ ?_
  have := h k
  rwa [hf.varPush_of_le (ballInter_le k),
    Measure.restrict_apply' (ballInter Ω k).isOpen.measurableSet] at this

end BV
