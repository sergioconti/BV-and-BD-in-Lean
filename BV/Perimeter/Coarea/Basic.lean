/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Perimeter.Coarea.LayerCake
import BV.Inequalities.SmoothVariationOn
import BV.Perimeter.Coarea.Smooth

/-!
# The coarea formula for `BV` functions

For `f` measurable and integrable on `Ω`: `V(f, Ω) = ∫ P({f > t}, Ω) dt`.

## Main declarations

* `variation_eq_lintegral_perimeter_superlevel`: the coarea formula.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- The indicator function of the superlevel set `{h > t}`. -/
abbrev superInd (h : E → ℝ) (t : ℝ) : E → ℝ := {y | t < h y}.indicator fun _ ↦ (1 : ℝ)

theorem superInd_apply (h : E → ℝ) (t : ℝ) (x : E) :
    superInd h t x = if t < h x then 1 else 0 := by
  simp [superInd, Set.indicator]

theorem measurable_superInd_prod {h : E → ℝ} (hm : Measurable h) :
    Measurable fun p : ℝ × E ↦ superInd h p.1 p.2 := by
  simp only [superInd_apply]
  exact Measurable.ite (measurableSet_lt measurable_fst (hm.comp measurable_snd))
    measurable_const measurable_const

theorem measurable_enorm_superInd_sub {g f : E → ℝ} (hg : Measurable g) (hf : Measurable f) :
    Measurable fun p : ℝ × E ↦ ‖superInd g p.1 p.2 - superInd f p.1 p.2‖ₑ :=
  ((measurable_superInd_prod hg).sub (measurable_superInd_prod hf)).eNorm

/-- Convergence in `L¹(Ω)` of bounded functions gives convergence against test functions. -/
theorem tendsto_integral_mul_of_tendsto_lintegral {A : ℕ → E → ℝ} {B : E → ℝ}
    (hA : ∀ k, Measurable (A k)) (hB : Measurable B) (hA1 : ∀ k x, |A k x| ≤ 1)
    (hB1 : ∀ x, |B x| ≤ 1)
    (hconv : Tendsto (fun k ↦ ∫⁻ x in Ω, ‖A k x - B x‖ₑ) atTop (𝓝 0)) (ψ : 𝓓(Ω, ℝ)) :
    Tendsto (fun k ↦ ∫ x, A k x * ψ x) atTop (𝓝 (∫ x, B x * ψ x)) := by
  have hψi : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hint (h : E → ℝ) (hm : Measurable h) (h1 : ∀ x, |h x| ≤ 1) :
      Integrable fun x ↦ h x * ψ x :=
    hψi.bdd_mul (c := 1) hm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using h1 x)
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hfin : ∀ᶠ k in atTop, ∫⁻ x in Ω, ‖A k x - B x‖ₑ < ∞ :=
    hconv.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hbound : ∀ᶠ k in atTop, ‖(∫ x, A k x * ψ x) - ∫ x, B x * ψ x‖ ≤
      (ENNReal.ofReal C * ∫⁻ x in Ω, ‖A k x - B x‖ₑ).toReal := by
    filter_upwards [hfin] with k hk
    rw [← integral_sub (hint _ (hA k) (hA1 k)) (hint _ hB hB1)]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    simp only [ofReal_norm]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.ne) ?_
    calc ∫⁻ x, ‖A k x * ψ x - B x * ψ x‖ₑ
        ≤ ∫⁻ x, (Ω : Set E).indicator (fun x ↦ ENNReal.ofReal C * ‖A k x - B x‖ₑ) x := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ (Ω : Set E)
          · rw [indicator_of_mem hx, ← sub_mul, eNorm_mul, mul_comm]
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hC x)
          · simp [ψ.zero_on_compl hx]
      _ = ENNReal.ofReal C * ∫⁻ x in Ω, ‖A k x - B x‖ₑ := by
          rw [lintegral_indicator Ω.isOpen.measurableSet, lintegral_const_mul']
          exact ENNReal.ofReal_ne_top
  refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) hbound ?_
  have h0 : Tendsto (fun k ↦ ENNReal.ofReal C * ∫⁻ x in Ω, ‖A k x - B x‖ₑ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.ofReal_ne_top)
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  rwa [ENNReal.toReal_zero] at this

theorem measurable_indicator_of_contDiffOn {g : E → ℝ} {Ω : Opens E}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g Ω) : Measurable ((Ω : Set E).indicator g) := by
  classical
  have := hg.continuousOn.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
    Ω.isOpen.measurableSet (f := g) (g := fun _ ↦ 0)
  convert this using 1
  ext x
  by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]

theorem measurable_superInd {h : E → ℝ} (hm : Measurable h) (t : ℝ) :
    Measurable (superInd h t) :=
  (measurable_superInd_prod hm).comp (measurable_prodMk_left (x := t))

theorem abs_superInd_le (h : E → ℝ) (t : ℝ) (x : E) : |superInd h t x| ≤ 1 := by
  rw [superInd_apply]; split_ifs <;> simp

/-- **Coarea formula for `BV` functions.** -/
theorem variation_eq_lintegral_perimeter_superlevel {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) :
    variation Ω f = ∫⁻ t : ℝ, perimeter Ω {x | t < f x} := by
  refine le_antisymm (variation_le_lintegral_perimeter_superlevel hf hfi) ?_
  by_cases htop : variation Ω f = ∞
  · rw [htop]; exact le_top
  have hBV : MemBV Ω f := ⟨hfi, lt_top_iff_ne_top.2 htop⟩
  set ε : ℕ → ℝ := fun k ↦ (1 / 2) ^ (k + 1) with hε
  have hεpos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hεsum : Summable ε := by
    have : Summable fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k := summable_geometric_of_lt_one (by norm_num)
      (by norm_num)
    refine (this.mul_right (1 / 2)).congr fun k ↦ ?_
    simp [hε, pow_succ]
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  choose g hgs hgi hgL hgV using fun k ↦ hBV.exists_smooth_approx (hεpos k)
  set g' : ℕ → E → ℝ := fun k ↦ (Ω : Set E).indicator (g k) with hg'
  have hg'm : ∀ k, Measurable (g' k) := fun k ↦ measurable_indicator_of_contDiffOn (hgs k)
  have hg'eq : ∀ k, ∀ x ∈ (Ω : Set E), g' k x = g k x := fun k x hx ↦ by
    simp [hg', indicator_of_mem hx]
  have hg'd : ∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g' k) Ω := fun k ↦
    (hgs k).congr (hg'eq k)
  have hL1 : ∀ k, ∫⁻ x in Ω, ‖g' k x - f x‖ₑ ≤ ENNReal.ofReal (ε k) := by
    intro k
    calc ∫⁻ x in Ω, ‖g' k x - f x‖ₑ = ∫⁻ x in Ω, ‖g k x - f x‖ₑ :=
          setLIntegral_congr_fun Ω.isOpen.measurableSet (fun x hx ↦ by rw [hg'eq k x hx])
      _ = ENNReal.ofReal (∫ x in Ω, ‖g k x - f x‖) :=
          (ofReal_integral_norm_eq_lintegral_eNorm ((hgi k).sub hfi)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hgL k)
  set a : ℕ → ℝ → ℝ≥0∞ := fun k t ↦
    ∫⁻ x in Ω, ‖superInd (g' k) t x - superInd f t x‖ₑ with ha
  have ham : ∀ k, Measurable (a k) := fun k ↦
    (measurable_enorm_superInd_sub (hg'm k) hf).lintegral_prod_right'
  have hat : ∀ k, ∫⁻ t, a k t ≤ ENNReal.ofReal (ε k) := by
    intro k
    have hswap : ∫⁻ t, a k t = ∫⁻ x in Ω, ∫⁻ t, ‖superInd (g' k) t x - superInd f t x‖ₑ :=
      lintegral_lintegral_swap (measurable_enorm_superInd_sub (hg'm k) hf).aemeasurable
    rw [hswap]
    refine le_trans (le_of_eq ?_) (hL1 k)
    exact lintegral_congr fun x ↦ lintegral_enorm_indicator_superlevel_sub (g' k) f x
  have hsum : ∫⁻ t, ∑' k, a k t ≠ ∞ := by
    rw [lintegral_tsum fun k ↦ (ham k).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hat)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hεpos k).le) hεsum]
    exact ENNReal.ofReal_ne_top
  have hconv : ∀ᵐ t, Tendsto (fun k ↦ a k t) atTop (𝓝 0) :=
    (ae_lt_top (Measurable.tsum ham) hsum).mono fun t ht ↦
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
  have hlsc : ∀ᵐ t : ℝ, perimeter Ω {x | t < f x} ≤
      liminf (fun k ↦ perimeter Ω {x | t < g' k x}) atTop := by
    filter_upwards [hconv] with t ht
    exact variation_le_liminf (fk := fun k ↦ superInd (g' k) t) (f := superInd f t) fun ψ ↦
      tendsto_integral_mul_of_tendsto_lintegral (fun k ↦ measurable_superInd (hg'm k) t)
        (measurable_superInd hf t) (fun k x ↦ abs_superInd_le _ _ _) (fun x ↦ abs_superInd_le _ _ _)
        ht ψ
  choose Q hQm hQae hQint using fun k ↦ exists_measurable_perimeter_superlevel_le (hg'm k) (hg'd k)
  have hQV : ∀ k, ∫⁻ t, Q k t ≤ variation Ω f + ENNReal.ofReal (ε k) := fun k ↦
    (hQint k).trans (calc
      ∫⁻ x in Ω, ‖fderiv ℝ (g' k) x‖ₑ = ∫⁻ x in Ω, ‖fderiv ℝ (g k) x‖ₑ :=
          setLIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
            rw [(Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) (hg'eq k)).fderiv_eq]
      _ ≤ variation Ω (g k) := lintegral_enorm_fderiv_le_variation_of_contDiffOn (hgs k)
      _ ≤ _ := hgV k)
  have hae2 : ∀ᵐ t : ℝ, ∀ k, perimeter Ω {x | t < g' k x} ≤ Q k t := ae_all_iff.2 hQae
  have htend : Tendsto (fun k ↦ variation Ω f + ENNReal.ofReal (ε k)) atTop
      (𝓝 (variation Ω f)) := by
    simpa using tendsto_const_nhds.add (ENNReal.tendsto_ofReal hε0)
  calc ∫⁻ t : ℝ, perimeter Ω {x | t < f x} ≤ ∫⁻ t, liminf (fun k ↦ Q k t) atTop := by
        refine lintegral_mono_ae ?_
        filter_upwards [hlsc, hae2] with t h1 h2
        exact h1.trans (liminf_le_liminf (Eventually.of_forall h2))
    _ ≤ liminf (fun k ↦ ∫⁻ t, Q k t) atTop := lintegral_liminf_le hQm
    _ ≤ liminf (fun k ↦ variation Ω f + ENNReal.ofReal (ε k)) atTop :=
        liminf_le_liminf (Eventually.of_forall hQV)
    _ = variation Ω f := htend.liminf_eq

end BV
