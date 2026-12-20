/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Slicing.Basic

/-!
# Characterization of `BV` by slices

A function `f ∈ L¹(Ω)` is in `BV(Ω)` if for the directions `v` of a basis of `E` the slices satisfy
`∫ V(f^y, Ω^y) dy < ∞`.

## Main declarations

* `integral_mul_lineDeriv_le_of_slices`: `∫ f ∂_v ψ ≤ ∫ V(f^y, Ω^y) dy` if `|ψ| ≤ 1`;
  `abs_integral_mul_lineDeriv_le_of_slices`: `|∫ f ∂_v ψ| ≤ r ∫ V(f^y, Ω^y) dy` if `|ψ| ≤ r`.
* `memBV_of_lineDeriv_bound`: `f ∈ BV(Ω)` if the derivatives in the directions of a basis are
  measures.
* `memBV_of_slices`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- `div ψ = ∑ ∂_{b i} ψ_i` for the coordinates with respect to any basis. -/
theorem divCLM_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (ψ : 𝓓(Ω, E)) (x : E) :
    divCLM ψ x = ∑ i, lineDeriv ℝ
      (postcompCLM (LinearMap.toContinuousLinearMap (b.coord i)) ψ) x (b i) := by
  classical
  rw [divCLM_apply, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := (ψ.contDiff.differentiable (by simp)) x
  have h1 : HasFDerivAt (postcompCLM (LinearMap.toContinuousLinearMap (b.coord i)) ψ)
      ((LinearMap.toContinuousLinearMap (b.coord i)).comp (fderiv ℝ ψ x)) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp x hd.hasFDerivAt
  rw [(h1.hasLineDerivAt (b i)).lineDeriv, Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

/-- If for each vector of a basis the derivative of `f ∈ L¹(Ω)` in this direction is a finite
measure, then `f ∈ BV(Ω)`. -/
theorem memBV_of_lineDeriv_bound {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ E) {f : E → ℝ}
    (hf : IntegrableOn f Ω) (h : ∀ i, ∃ C : ℝ, ∀ ψ : 𝓓(Ω, ℝ), (∀ x, |ψ x| ≤ 1) →
      ∫ x, f x * lineDeriv ℝ ψ x (b i) ≤ C) : MemBV Ω f := by
  have := Fintype.ofFinite ι
  choose C hC using h
  set c : ι → E →L[ℝ] ℝ := fun i ↦ LinearMap.toContinuousLinearMap (b.coord i) with hc
  refine ⟨hf, lt_of_le_of_lt (variation_le_iff.2 fun ψ hψ ↦ ENNReal.ofReal_le_ofReal
    (q := ∑ i, (‖c i‖ + 1) * C i) ?_) ENNReal.ofReal_lt_top⟩
  simp only [divCLM_eq_sum b, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_mul_lineDeriv hf _ _]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpos : 0 < ‖c i‖ + 1 := by positivity
  set φ : 𝓓(Ω, ℝ) := postcompCLM (c i) ψ with hφ
  have h1 := hC i ((‖c i‖ + 1)⁻¹ • φ) fun x ↦ by
    rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos,
      mul_one]
    calc |φ x| ≤ ‖c i‖ * ‖ψ x‖ := (c i).le_opNorm (ψ x)
      _ ≤ ‖c i‖ * 1 := by gcongr; exact hψ x
      _ ≤ ‖c i‖ + 1 := by linarith
  have h2 : ∀ x, lineDeriv ℝ ((‖c i‖ + 1)⁻¹ • φ : 𝓓(Ω, ℝ)) x (b i) =
      (‖c i‖ + 1)⁻¹ * lineDeriv ℝ φ x (b i) := fun x ↦ by
    have hd := ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt
    exact ((hd.const_smul (‖c i‖ + 1)⁻¹).hasLineDerivAt (b i)).lineDeriv.trans
      (by rw [(hd.hasLineDerivAt (b i)).lineDeriv]; rfl)
  simp only [h2, mul_left_comm (f _)] at h1
  rw [integral_const_mul, inv_mul_le_iff₀ hpos] at h1
  exact h1

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [SFinite (volume : Measure W)] {Φ : (W × ℝ) ≃L[ℝ] E}

/-- `∫ f ∂_v ψ ≤ ∫ V(f^y, Ω^y) dy` for test functions with `|ψ| ≤ 1`. -/
theorem integral_mul_lineDeriv_le_of_slices
    (hΦ : MeasurePreserving Φ (volume : Measure (W × ℝ)) volume) {f : E → ℝ}
    (hf : IntegrableOn f Ω) (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ x, |ψ x| ≤ 1) :
    ENNReal.ofReal (∫ x, f x * lineDeriv ℝ ψ x (sliceDir Φ)) ≤
      ∫⁻ y : W, variation (sliceOpens Φ Ω y) (slice Φ f y) := by
  have hgi := integrable_mul_lineDeriv hf ψ (sliceDir Φ)
  have hI := integrable_integral_slice hΦ hgi
  rw [← integral_slice hΦ hgi]
  set I : W → ℝ := fun y ↦ ∫ t, f (Φ (y, t)) * lineDeriv ℝ ψ (Φ (y, t)) (sliceDir Φ) with hIdef
  calc ENNReal.ofReal (∫ y, I y) ≤ ENNReal.ofReal (∫ y, max (I y) 0) :=
        ENNReal.ofReal_le_ofReal (integral_mono hI hI.pos_part fun y ↦ le_max_left _ _)
    _ = ∫⁻ y, ENNReal.ofReal (max (I y) 0) :=
        ofReal_integral_eq_lintegral_ofReal hI.pos_part (ae_of_all _ fun y ↦ le_max_right _ _)
    _ ≤ _ := by
        refine lintegral_mono fun y ↦ ?_
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
        refine max_le ?_ bot_le
        have h := le_variation (Ω := sliceOpens Φ Ω y) (f := slice Φ f y) (ψ.slice Φ y)
          fun t ↦ hψ _
        refine le_trans (le_of_eq ?_) h
        congr 1
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        beta_reduce
        rw [divCLM_real, ← lineDeriv_real, TestFunction.lineDeriv_slice]
        rfl

theorem lineDeriv_const_mul (c : ℝ) (g : E → ℝ) (x v : E) :
    lineDeriv ℝ (fun x ↦ c * g x) x v = c * lineDeriv ℝ g x v := by
  simp only [lineDeriv]
  exact deriv_const_mul_field _

/-- `|∫ f ∂_v ψ| ≤ r ∫ V(f^y, Ω^y) dy` for test functions with `|ψ| ≤ r`. -/
theorem abs_integral_mul_lineDeriv_le_of_slices
    (hΦ : MeasurePreserving Φ (volume : Measure (W × ℝ)) volume) {f : E → ℝ}
    (hf : IntegrableOn f Ω) (hV : ∫⁻ y : W, variation (sliceOpens Φ Ω y) (slice Φ f y) < ∞)
    (ψ : 𝓓(Ω, ℝ)) {r : ℝ} (hψ : ∀ x, |ψ x| ≤ r) :
    |∫ x, f x * lineDeriv ℝ ψ x (sliceDir Φ)| ≤
      r * (∫⁻ y : W, variation (sliceOpens Φ Ω y) (slice Φ f y)).toReal := by
  set V := (∫⁻ y : W, variation (sliceOpens Φ Ω y) (slice Φ f y)).toReal
  set I := ∫ x, f x * lineDeriv ℝ ψ x (sliceDir Φ)
  have key : ∀ c : ℝ, (∀ x, |c * ψ x| ≤ 1) → c * I ≤ V := fun c hc ↦ by
    have h := integral_mul_lineDeriv_le_of_slices hΦ hf (c • ψ) hc
    have e : ∫ x, f x * lineDeriv ℝ (c • ψ : 𝓓(Ω, ℝ)) x (sliceDir Φ) = c * I := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change f x * lineDeriv ℝ (fun x ↦ c * ψ x) x (sliceDir Φ) = _
      rw [lineDeriv_const_mul]; ring
    rw [e] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hV.ne).1 h
  have hr : 0 ≤ r := (abs_nonneg _).trans (hψ 0)
  rcases hr.eq_or_lt with h0 | hpos
  · have hz : (⇑ψ : E → ℝ) = fun _ ↦ 0 := funext fun x ↦ abs_nonpos_iff.1 (h0 ▸ hψ x)
    have : I = 0 := by
      simp only [I, hz, lineDeriv, deriv_const', mul_zero, integral_zero]
    rw [this, abs_zero, ← h0, zero_mul]
  · have hb : ∀ c : ℝ, |c| = r⁻¹ → ∀ x, |c * ψ x| ≤ 1 := fun c hc x ↦ by
      rw [abs_mul, hc]
      exact (inv_mul_le_one₀ hpos).2 (hψ x)
    have h1 := key r⁻¹ (hb _ (abs_of_pos (inv_pos.2 hpos)))
    have h2 := key (-r⁻¹) (hb _ (by rw [abs_neg, abs_of_pos (inv_pos.2 hpos)]))
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left h2 hpos.le
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hpos.ne'] at this
      linarith
    · have := mul_le_mul_of_nonneg_left h1 hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this

/-- **Characterization of `BV` by slices**: `f ∈ L¹(Ω)` is in `BV(Ω)` if for each vector of a basis
`∫ V(f^y, Ω^y) dy < ∞`. The converse is `MemBV.lintegral_variation_slice`. -/
theorem memBV_of_slices {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ E) {f : E → ℝ}
    (hf : IntegrableOn f Ω) (h : ∀ i, ∃ Φ : (W × ℝ) ≃L[ℝ] E,
      MeasurePreserving Φ (volume : Measure (W × ℝ)) volume ∧ sliceDir Φ = b i ∧
        ∫⁻ y : W, variation (sliceOpens Φ Ω y) (slice Φ f y) < ∞) : MemBV Ω f := by
  refine memBV_of_lineDeriv_bound b hf fun i ↦ ?_
  obtain ⟨Φ, hΦ, hv, hfin⟩ := h i
  refine ⟨(∫⁻ y : W, variation (sliceOpens Φ Ω y) (slice Φ f y)).toReal, fun ψ hψ ↦ ?_⟩
  rw [← hv]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1
    (integral_mul_lineDeriv_le_of_slices hΦ hf ψ hψ)

end BV
