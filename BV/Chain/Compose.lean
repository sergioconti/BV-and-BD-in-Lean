/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.ForMathlib.MonotoneChangeVar
import BV.Perimeter.SignedCoarea

/-!
# Composition with Lipschitz functions

For `φ : ℝ → ℝ` Lipschitz with constant `K` and `φ 0 = 0`, and `f ∈ BV(Ω)` measurable, the
composition `φ ∘ f` is in `BV(Ω)` and its derivative is given by a weighted coarea formula,
`D_v (φ ∘ f)(A) = ∫ φ'(t) D_v (levelFun f t)(A) dt`. In particular `|D(φ ∘ f)| ≤ K |Df|`.

The proof needs no approximation: for a strictly increasing Lipschitz bijection `φ`, the level
sets of `φ ∘ f` are level sets of `f`, so the coarea formulas for `φ ∘ f` become weighted coarea
formulas for `f` after the substitution `s = φ t`. A general `φ` is the difference of
`φ + (K + 1) id` and `(K + 1) id`.

## Main declarations

* `MemBV.comp_lipschitz`: `φ ∘ f ∈ BV(Ω)`.
* `lineDerivMeasure_comp_eq_integral`: the weighted coarea formula.
* `totalVariation_comp_lipschitz_le`: `|D(φ ∘ f)| ≤ K |Df|`.
* `trunc`, `tendsto_lineDerivMeasure_comp_trunc`: truncation.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- A continuous map with `t - s ≤ ψ t - ψ s` for `s ≤ t` is a strictly increasing bijection. -/
theorem strictMono_surjective_of_sub_le {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (h : ∀ s t, s ≤ t → t - s ≤ ψ t - ψ s) : StrictMono ψ ∧ Function.Surjective ψ := by
  refine ⟨fun s t hst ↦ by have := h s t hst.le; linarith, hc.surjective ?_ ?_⟩
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (ψ 0) tendsto_id)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := h 0 t ht; simp only [id]; linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (ψ 0) tendsto_id)
    filter_upwards [eventually_le_atBot 0] with t ht
    have := h t 0 ht; simp only [id]; linarith

/-- `|φ (f x)| ≤ K |f x|`, so `φ ∘ f` is integrable where `f` is. -/
theorem integrableOn_comp_of_lipschitz {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (h0 : φ 0 = 0) {f : E → ℝ} (hfm : Measurable f) (hfi : IntegrableOn f Ω) :
    IntegrableOn (φ ∘ f) Ω := by
  refine Integrable.mono' (hfi.norm.const_mul K)
    (hφ.continuous.measurable.comp hfm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have := hφ.dist_le_mul (f x) 0
  simpa [h0, Real.dist_eq] using this

section Monotone

variable {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hm : StrictMono φ)
  (hs : Function.Surjective φ) (h0 : φ 0 = 0)
include hφ hm hs h0

/-- For a strictly increasing bijection `φ` with `φ 0 = 0`, the slices of `φ ∘ f` are slices
of `f`. -/
theorem levelFun_comp_strictMono (f : E → ℝ) (s : ℝ) :
    levelFun (φ ∘ f) s = levelFun f ((hm.orderIsoOfSurjective φ hs).symm s) := by
  set e := hm.orderIsoOfSurjective φ hs
  funext x
  have h1 : s < φ (f x) ↔ e.symm s < f x := by
    rw [e.symm_apply_lt]; rfl
  have h2 : s < 0 ↔ e.symm s < 0 := by
    rw [e.symm_apply_lt]; change s < 0 ↔ s < φ 0; rw [h0]
  simp only [levelFun, superInd_apply, Function.comp, h1, h2]

theorem setOf_lt_comp_strictMono (f : E → ℝ) (s : ℝ) :
    {x | s < (φ ∘ f) x} = {x | (hm.orderIsoOfSurjective φ hs).symm s < f x} := by
  ext x
  change s < φ (f x) ↔ (hm.orderIsoOfSurjective φ hs).symm s < f x
  rw [(hm.orderIsoOfSurjective φ hs).symm_apply_lt]; rfl

omit hs in
theorem deriv_le_of_lipschitz (t : ℝ) : deriv φ t ≤ K := by
  have := norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := t) hφ
  exact (le_abs_self _).trans this

/-- Coarea for `φ ∘ f`: `V(φ ∘ f) = ∫ φ'(t) P(f > t) dt`. -/
theorem variation_comp_strictMono {f : E → ℝ} (hfm : Measurable f) (hfi : IntegrableOn f Ω) :
    variation Ω (φ ∘ f) = ∫⁻ t, ENNReal.ofReal (deriv φ t) * perimeter Ω {x | t < f x} := by
  rw [variation_eq_lintegral_perimeter_superlevel (hφ.continuous.measurable.comp hfm)
    (integrableOn_comp_of_lipschitz hφ h0 hfm hfi)]
  simp_rw [setOf_lt_comp_strictMono hφ hm hs h0]
  exact lintegral_comp_orderIsoOfSurjective_symm hφ hm hs (fun t ↦ perimeter Ω {x | t < f x})

theorem MemBV.comp_strictMono {f : E → ℝ} (hfm : Measurable f) (hf : MemBV Ω f) :
    MemBV Ω (φ ∘ f) := by
  refine ⟨integrableOn_comp_of_lipschitz hφ h0 hfm hf.1, ?_⟩
  rw [variation_comp_strictMono hφ hm hs h0 hfm hf.1]
  calc ∫⁻ t, ENNReal.ofReal (deriv φ t) * perimeter Ω {x | t < f x}
      ≤ ∫⁻ t, (K : ℝ≥0∞) * perimeter Ω {x | t < f x} := by
        refine lintegral_mono fun t ↦ ?_
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (deriv_le_of_lipschitz hφ hm h0 t)
    _ = K * variation Ω f := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          ← variation_eq_lintegral_perimeter_superlevel hfm hf.1]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2

/-- Weighted signed coarea for a strictly increasing bijection `φ`. -/
theorem lineDerivMeasure_comp_strictMono {f : E → ℝ} (hfm : Measurable f) (hf : MemBV Ω f)
    (v : E) {A : Set Ω} (hA : MeasurableSet A) :
    lineDerivMeasure Ω (φ ∘ f) v A =
      ∫ t, deriv φ t * lineDerivMeasure Ω (levelFun f t) v A := by
  have hBV := MemBV.comp_strictMono hφ hm hs h0 hfm hf
  rw [lineDerivMeasure_eq_integral_levelFun (hφ.continuous.measurable.comp hfm) hBV.1 hBV.2.ne v
    hA]
  simp_rw [levelFun_comp_strictMono hφ hm hs h0 f]
  exact integral_comp_orderIsoOfSurjective_symm hφ hm hs
    (fun t ↦ lineDerivMeasure Ω (levelFun f t) v A)

end Monotone

section Lipschitz

variable {φ : ℝ → ℝ} {K : ℝ≥0}

/-- The linear part `t ↦ (K + 1) t` of the splitting. -/
def linPart (K : ℝ≥0) : ℝ → ℝ := fun t ↦ ((K : ℝ) + 1) * t

/-- The increasing part `φ + (K + 1) id` of the splitting. -/
def incPart (φ : ℝ → ℝ) (K : ℝ≥0) : ℝ → ℝ := fun t ↦ φ t + linPart K t

theorem lipschitzWith_linPart : LipschitzWith (K + 1) (linPart K) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  simp only [linPart, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_add, NNReal.coe_one]
  rw [abs_of_pos (by positivity)]

theorem lipschitzWith_incPart (hφ : LipschitzWith K φ) :
    LipschitzWith (K + (K + 1)) (incPart φ K) :=
  hφ.add lipschitzWith_linPart

theorem linPart_spec : StrictMono (linPart K) ∧ Function.Surjective (linPart K) := by
  refine strictMono_surjective_of_sub_le lipschitzWith_linPart.continuous fun s t hst ↦ ?_
  simp only [linPart]
  nlinarith [K.coe_nonneg]

theorem incPart_spec (hφ : LipschitzWith K φ) :
    StrictMono (incPart φ K) ∧ Function.Surjective (incPart φ K) := by
  refine strictMono_surjective_of_sub_le (lipschitzWith_incPart hφ).continuous fun s t hst ↦ ?_
  have h := hφ.dist_le_mul t s
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)] at h
  simp only [incPart, linPart]
  nlinarith [neg_abs_le (φ t - φ s), K.coe_nonneg]

theorem linPart_zero : linPart K 0 = 0 := by simp [linPart]

theorem incPart_zero (h0 : φ 0 = 0) : incPart φ K 0 = 0 := by simp [incPart, linPart, h0]

theorem comp_eq_incPart_sub_linPart (f : E → ℝ) :
    φ ∘ f = incPart φ K ∘ f - linPart K ∘ f := by
  funext x; simp [incPart]

/-- **Composition with a Lipschitz function**: `φ ∘ f ∈ BV(Ω)` if `φ` is Lipschitz with
`φ 0 = 0`. -/
theorem MemBV.comp_lipschitz (hφ : LipschitzWith K φ) (h0 : φ 0 = 0) {f : E → ℝ}
    (hfm : Measurable f) (hf : MemBV Ω f) : MemBV Ω (φ ∘ f) := by
  rw [comp_eq_incPart_sub_linPart (K := K)]
  exact (MemBV.comp_strictMono (lipschitzWith_incPart hφ) (incPart_spec hφ).1
    (incPart_spec hφ).2 (incPart_zero h0) hfm hf).sub
    (MemBV.comp_strictMono (lipschitzWith_linPart (K := K)) linPart_spec.1 linPart_spec.2
      linPart_zero hfm hf)

/-- **Weighted signed coarea formula**: `D_v (φ ∘ f)(A) = ∫ φ'(t) D_v (levelFun f t)(A) dt`. -/
theorem lineDerivMeasure_comp_eq_integral (hφ : LipschitzWith K φ) (h0 : φ 0 = 0) {f : E → ℝ}
    (hfm : Measurable f) (hf : MemBV Ω f) (v : E) {A : Set Ω} (hA : MeasurableSet A) :
    lineDerivMeasure Ω (φ ∘ f) v A =
      ∫ t, deriv φ t * lineDerivMeasure Ω (levelFun f t) v A := by
  set g : ℝ → ℝ := fun t ↦ lineDerivMeasure Ω (levelFun f t) v A
  have hg : Integrable g := integrable_lineDerivMeasure_levelFun hfm hf.1 hf.2.ne v hA
  have hφ₁ := lipschitzWith_incPart hφ
  have h₁ := MemBV.comp_strictMono hφ₁ (incPart_spec hφ).1 (incPart_spec hφ).2
    (incPart_zero h0) hfm hf
  have h₂ := MemBV.comp_strictMono (lipschitzWith_linPart (K := K)) linPart_spec.1 linPart_spec.2
    linPart_zero hfm hf
  have hint : ∀ {ψ : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L ψ → Integrable (fun t ↦ deriv ψ t * g t) :=
    fun {ψ L} hψ ↦ hg.bdd_mul (c := L) (measurable_deriv ψ).aestronglyMeasurable
      (ae_of_all _ fun t ↦ norm_deriv_le_of_lipschitz hψ)
  rw [comp_eq_incPart_sub_linPart (K := K), h₁.lineDerivMeasure_sub h₂, sub_apply,
    lineDerivMeasure_comp_strictMono hφ₁ (incPart_spec hφ).1 (incPart_spec hφ).2 (incPart_zero h0)
      hfm hf v hA,
    lineDerivMeasure_comp_strictMono (lipschitzWith_linPart (K := K)) linPart_spec.1
      linPart_spec.2 linPart_zero hfm hf v hA,
    ← integral_sub (hint hφ₁) (hint (lipschitzWith_linPart (K := K)))]
  refine integral_congr_ae ?_
  filter_upwards [hφ.ae_differentiableAt_real] with t ht
  have hl : DifferentiableAt ℝ (linPart K) t := by
    unfold linPart; fun_prop
  change deriv (fun t ↦ φ t + linPart K t) t * g t - deriv (linPart K) t * g t = deriv φ t * g t
  rw [deriv_fun_add ht hl]; ring

/-- **`|D(φ ∘ f)| ≤ K |Df|`** for `φ` `K`-Lipschitz with `φ 0 = 0`. -/
theorem totalVariation_comp_lipschitz_le (hφ : LipschitzWith K φ) (h0 : φ 0 = 0) {f : E → ℝ}
    (hfm : Measurable f) (hf : MemBV Ω f) :
    totalVariation Ω (φ ∘ f) ≤ (K : ℝ≥0∞) • totalVariation Ω f := by
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun A hA ↦ ?_
  have hbound : ‖derivMeasure Ω (φ ∘ f) A‖ ≤ K * (totalVariation Ω f).real A := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [derivMeasure_apply_apply, lineDerivMeasure_comp_eq_integral hφ h0 hfm hf v hA,
      Real.norm_eq_abs]
    have hTV := integrable_totalVariation_levelFun hfm hf.1 hf.2.ne hA
    calc |∫ t, deriv φ t * lineDerivMeasure Ω (levelFun f t) v A|
        ≤ ∫ t, |deriv φ t * lineDerivMeasure Ω (levelFun f t) v A| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t, (K * ‖v‖) * (totalVariation Ω (levelFun f t) A).toReal := by
          refine integral_mono_of_nonneg (ae_of_all _ fun t ↦ abs_nonneg _)
            (hTV.const_mul _) (ae_of_all _ fun t ↦ ?_)
          dsimp only
          rw [abs_mul, mul_assoc]
          refine mul_le_mul (norm_deriv_le_of_lipschitz hφ) ?_ (abs_nonneg _) K.coe_nonneg
          exact abs_lineDerivMeasure_le _ v hA
      _ = K * (totalVariation Ω f).real A * ‖v‖ := by
          rw [integral_const_mul, integral_toReal
            (aemeasurable_totalVariation_levelFun hfm hf.1 hf.2.ne hA)
            (ae_of_all _ fun t ↦ measure_lt_top _ _),
            ← totalVariation_eq_lintegral_levelFun hfm hf.1 hf.2.ne hA, measureReal_def]
          ring
  have hle : ‖derivMeasure Ω (φ ∘ f) A‖ₑ ≤ ENNReal.ofReal (K * (totalVariation Ω f).real A) := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hbound
  refine hle.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), smul_apply, smul_eq_mul]

/-! ### Truncation -/

/-- Truncation at level `M`: `trunc M t = t` for `|t| ≤ M`, and `±M` beyond. -/
def trunc (M : ℝ) : ℝ → ℝ := fun t ↦ max (-M) (min M t)

theorem lipschitzWith_trunc (M : ℝ) : LipschitzWith 1 (trunc M) :=
  (LipschitzWith.id.const_min M).const_max (-M)

theorem trunc_of_abs_le {M t : ℝ} (h : |t| ≤ M) : trunc M t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [trunc, min_eq_right h2, max_eq_right h1]

theorem trunc_zero {M : ℝ} (hM : 0 ≤ M) : trunc M 0 = 0 := trunc_of_abs_le (by simpa using hM)

theorem abs_trunc_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |trunc M t| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem trunc_mono (M : ℝ) : Monotone (trunc M) := fun _ _ h ↦
  max_le_max le_rfl (min_le_min le_rfl h)

/-- Near a given `t`, `trunc M` is the identity for large `M`. -/
theorem trunc_eventuallyEq {M t : ℝ} (h : |t| < M) : trunc M =ᶠ[𝓝 t] id := by
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with s hs
  exact trunc_of_abs_le (le_of_lt hs)

/-- **Truncation converges**: `D_v(φ ∘ trunc k ∘ f)(A) → D_v(φ ∘ f)(A)` for every Borel `A`. -/
theorem tendsto_lineDerivMeasure_comp_trunc (hφ : LipschitzWith K φ) (h0 : φ 0 = 0) {f : E → ℝ}
    (hfm : Measurable f) (hf : MemBV Ω f) (v : E) {A : Set Ω} (hA : MeasurableSet A) :
    Tendsto (fun k : ℕ ↦ lineDerivMeasure Ω ((φ ∘ trunc k) ∘ f) v A) atTop
      (𝓝 (lineDerivMeasure Ω (φ ∘ f) v A)) := by
  have hL : ∀ k : ℕ, LipschitzWith K (φ ∘ trunc k) := fun k ↦ by
    simpa using hφ.comp (lipschitzWith_trunc k)
  have h0' : ∀ k : ℕ, (φ ∘ trunc k) 0 = 0 := fun k ↦ by
    rw [Function.comp_apply, trunc_zero k.cast_nonneg, h0]
  rw [lineDerivMeasure_comp_eq_integral hφ h0 hfm hf v hA]
  simp_rw [fun k ↦ lineDerivMeasure_comp_eq_integral (hL k) (h0' k) hfm hf v hA]
  have hg : Integrable fun t ↦ lineDerivMeasure Ω (levelFun f t) v A :=
    integrable_lineDerivMeasure_levelFun hfm hf.1 hf.2.ne v hA
  refine tendsto_integral_of_dominated_convergence
    (fun t ↦ K * ‖lineDerivMeasure Ω (levelFun f t) v A‖)
    (fun k ↦ (measurable_deriv _).aestronglyMeasurable.mul hg.1) (hg.norm.const_mul _)
    (fun k ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz (hL k)) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    filter_upwards [eventually_ge_atTop N] with k hk
    have h : φ ∘ trunc k =ᶠ[𝓝 t] φ :=
      (trunc_eventuallyEq (hN.trans_le (by exact_mod_cast hk))).fun_comp φ
    rw [h.deriv_eq]

end Lipschitz

end BV
