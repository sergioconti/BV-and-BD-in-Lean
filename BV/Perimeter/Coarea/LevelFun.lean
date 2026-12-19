/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Perimeter.Coarea.Basic

/-!
# Level-set functions and measurability of slice perimeters

For `f` measurable and integrable on `Ω`, the function `levelFun f t = 1_{f>t} - 1_{t<0}` is
integrable on `Ω` for `t ≠ 0` (Chebyshev) and has the same variation as `1_{f>t}`. This is the
form in which the level sets enter the Borel coarea formula.

## Main declarations

* `levelFun f t`: the function `1_{f>t} - 1_{t<0}`.
* `variation_levelFun`: `V(levelFun f t, U) = P({f>t}, U)`.
* `aemeasurable_perimeter_superlevel`: `t ↦ P({f>t}, U)` is a.e.-measurable.
* `ae_memBV_levelFun`: for `f` of finite variation, `levelFun f t ∈ BV(Ω)` for a.e. `t`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- `1_{f>t} - 1_{t<0}`: the indicator of the superlevel set, centred so that it is integrable
on `Ω` when `f` is. -/
def levelFun (f : E → ℝ) (t : ℝ) : E → ℝ := fun x ↦ superInd f t x - if t < 0 then 1 else 0

theorem levelFun_measurable {f : E → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable (levelFun f t) :=
  (measurable_superInd hf t).sub measurable_const

theorem abs_levelFun_le {f : E → ℝ} {t : ℝ} (ht : t ≠ 0) (x : E) :
    |levelFun f t x| ≤ |f x| / |t| := by
  have hpos : 0 < |t| := abs_pos.2 ht
  rw [le_div_iff₀ hpos]
  unfold levelFun
  rw [superInd_apply]
  rcases lt_or_gt_of_ne ht with h | h
  · rw [ite_eq_left h]
    by_cases hx : t < f x
    · rw [ite_eq_left hx]; simp only [sub_self, abs_zero, zero_mul]; exact abs_nonneg _
    · rw [ite_eq_right hx]
      have : f x ≤ t := not_lt.1 hx
      rw [abs_of_neg h]
      simp only [zero_sub, abs_neg, abs_one, one_mul]
      rw [abs_of_neg (by linarith)]; linarith
  · rw [ite_eq_right (not_lt.2 h.le)]
    by_cases hx : t < f x
    · rw [ite_eq_left hx, abs_of_pos h]
      simp only [sub_zero, abs_one, one_mul]
      exact (by linarith : t ≤ f x).trans (le_abs_self _)
    · rw [ite_eq_right hx]; simp only [sub_zero, abs_zero, zero_mul]; exact abs_nonneg _

/-- For `t ≠ 0`, `levelFun f t` is integrable on `Ω`. -/
theorem integrableOn_levelFun {f : E → ℝ} (hf : Measurable f) (hfi : IntegrableOn f Ω) {t : ℝ}
    (ht : t ≠ 0) : IntegrableOn (levelFun f t) Ω := by
  refine Integrable.mono' (hfi.norm.div_const |t|)
    (levelFun_measurable hf t).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_levelFun_le (f := f) ht x

/-- `V(levelFun f t, U) = P({f>t}, U)` for every open `U` (any `t`). -/
theorem variation_levelFun {f : E → ℝ} (hf : Measurable f) (U : Opens E) (t : ℝ) :
    variation U (levelFun f t) = perimeter U {x | t < f x} := by
  by_cases ht : t < 0
  · have hm : MeasurableSet {x | t < f x} := measurableSet_lt measurable_const hf
    have : levelFun f t = -({x | t < f x}ᶜ.indicator fun _ : E ↦ (1 : ℝ)) := by
      funext x
      by_cases hx : t < f x <;> simp [levelFun, hx, ht]
    rw [this, variation_neg, ← perimeter_compl hm U]
    rfl
  · have : levelFun f t = {x | t < f x}.indicator fun _ : E ↦ (1 : ℝ) := by
      funext x
      simp [levelFun, ht]
    rw [this]
    rfl

/-- Lower semicontinuity of `t ↦ P({f>t}, U)` along sequences at non-exceptional levels. -/
theorem perimeter_superlevel_le_liminf_seq {f : E → ℝ} (hf : Measurable f) (U : Opens E)
    {t : ℝ} (ht : (volume.restrict (U : Set E)) {x | f x = t} = 0) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 t)) :
    perimeter U {x | t < f x} ≤ liminf (fun k ↦ perimeter U {x | s k < f x}) atTop := by
  refine variation_le_liminf (l := atTop)
    (fk := fun k ↦ {x | s k < f x}.indicator fun _ : E ↦ (1 : ℝ)) fun ψ ↦ ?_
  have hae : ∀ᵐ x ∂(volume.restrict (U : Set E)), f x ≠ t :=
    measure_eq_zero_iff_ae_notMem.1 ht
  rw [ae_restrict_iff' U.isOpen.measurableSet] at hae
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ x‖) (fun k ↦ ?_)
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm (fun k ↦ ?_) ?_
  · exact ((measurable_const.indicator (measurableSet_lt measurable_const hf)).mul
      ψ.continuous.measurable).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    by_cases hx : s k < f x <;> simp [hx]
  · filter_upwards [hae] with x hx
    by_cases hxU : x ∈ (U : Set E)
    · have hne : f x ≠ t := hx hxU
      refine Tendsto.mul_const _ ?_
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : x ∉ {y | t < f y} := by simpa using h.le
        rw [indicator_of_notMem h1]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hs.eventually (lt_mem_nhds h)] with k hk
        have : x ∉ {y | s k < f y} := by simpa using hk.le
        rw [indicator_of_notMem this]
      · have h1 : x ∈ {y | t < f y} := h
        rw [indicator_of_mem h1]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hs.eventually (gt_mem_nhds h)] with k hk
        have : x ∈ {y | s k < f y} := hk
        rw [indicator_of_mem this]
    · rw [show ψ x = 0 from ψ.zero_on_compl hxU]
      simp only [mul_zero]
      exact tendsto_const_nhds

/-- The slice perimeters `t ↦ P({f>t}, U)` are a.e.-measurable, for `U ≤ Ω` open. Proof:
the set of `t` for which `{f = t} ∩ Ω` has positive measure is countable; off it,
`t ↦ 1_{f>t}` is continuous in `L¹_loc(Ω)`, so `t ↦ P({f>t}, U)` is lower semicontinuous
there (`variation_le_liminf`), hence Borel on the complement of a countable set. -/
theorem aemeasurable_perimeter_superlevel {f : E → ℝ} (hf : Measurable f)
    (_hfi : IntegrableOn f Ω) (U : Opens E) (_hU : U ≤ Ω) :
    AEMeasurable (fun t : ℝ ↦ perimeter U {x | t < f x}) := by
  set C : Set ℝ := {t | 0 < (volume.restrict (U : Set E)) {a | f a = t}} with hC
  have hcount : C.Countable :=
    Measure.countable_meas_level_set_pos (μ := volume.restrict (U : Set E)) hf
  have hCm : MeasurableSet Cᶜ := hcount.measurableSet.compl
  set ψ : ↥(Cᶜ) → ℝ≥0∞ := fun t ↦ perimeter U {x | (t : ℝ) < f x} with hψ
  have hlsc : LowerSemicontinuous ψ := by
    intro t y hy
    by_contra hcon
    have hfreq : ∃ᶠ s in 𝓝 t, ψ s ≤ y := by
      simpa [Filter.not_eventually, not_lt] using hcon
    obtain ⟨u, hu, hu'⟩ := Filter.exists_seq_forall_of_frequently hfreq
    have htC : (t : ℝ) ∉ C := t.2
    have h0 : (volume.restrict (U : Set E)) {x | f x = (t : ℝ)} = 0 := by
      simpa [hC] using htC
    have hu2 : Tendsto (fun k ↦ ((u k : ↥(Cᶜ)) : ℝ)) atTop (𝓝 (t : ℝ)) :=
      (continuous_subtype_val.tendsto t).comp hu
    have := perimeter_superlevel_le_liminf_seq hf U h0 _ hu2
    have h3 : liminf (fun k ↦ perimeter U {x | ((u k : ↥(Cᶜ)) : ℝ) < f x}) atTop ≤ y :=
      liminf_le_of_frequently_le' (Frequently.of_forall hu')
    exact absurd (hy.trans_le (this.trans h3)) (lt_irrefl _)
  have hψm : Measurable ψ := hlsc.measurable
  have hem := (MeasurableEmbedding.subtype_coe hCm).measurable_extend hψm
    (measurable_const (a := (0 : ℝ≥0∞)))
  refine ⟨_, hem, ?_⟩
  filter_upwards [hcount.ae_notMem (volume : Measure ℝ)] with t ht
  have ht' : t ∈ Cᶜ := ht
  have := Subtype.val_injective.extend_apply ψ (fun _ ↦ (0 : ℝ≥0∞)) (⟨t, ht'⟩ : ↥(Cᶜ))
  simpa using this.symm

/-- If `f` has finite variation, then for a.e. `t` the function `levelFun f t` is in `BV(Ω)`. -/
theorem ae_memBV_levelFun {f : E → ℝ} (hf : Measurable f) (hfi : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) : ∀ᵐ t : ℝ, MemBV Ω (levelFun f t) := by
  have hcoarea := variation_eq_lintegral_perimeter_superlevel hf hfi
  have hfin : ∀ᵐ t : ℝ, perimeter Ω {x | t < f x} < ∞ := by
    refine ae_lt_top' (aemeasurable_perimeter_superlevel hf hfi Ω le_rfl) ?_
    rw [← hcoarea]; exact hV
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem (volume : Measure ℝ)] with t ht
    simpa using ht
  filter_upwards [hfin, h0] with t h1 h2
  exact ⟨integrableOn_levelFun hf hfi h2, by rw [variation_levelFun hf]; exact h1⟩

end BV
