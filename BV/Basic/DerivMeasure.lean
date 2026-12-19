/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Basic.Variation
import BV.ForMathlib.HahnBanach
import BV.ForMathlib.SignedRiesz

/-!
# The distributional derivative of a BV function is a measure

Let `f ∈ BV(Ω)`. For every direction `v`, the distributional derivative `∂_v f` is represented
by a difference of two finite regular measures on `Ω`:
$$ ∂_v f(φ) = -∫ f \, ∂_v φ = ∫ φ \, dμ - ∫ φ \, dν, \qquad μ(Ω), ν(Ω) ≤ ‖v‖ V(f, Ω). $$

The proof extends the functional `φ ↦ ∂_v f(φ)` from smooth test functions to `C_c(Ω, ℝ)` by
Hahn–Banach (keeping the bound `‖v‖ V(f, Ω) ‖φ‖_∞`), and then applies the Riesz representation
theorem for order-bounded functionals (`BV.ForMathlib.SignedRiesz`). The measures live on the
subtype `Ω`.

## Main declarations

* `TestFunction.toCc`: a test function on `Ω`, as a compactly supported continuous function on
  the subtype `Ω`.
* `TopologicalSpace.Opens.locallyCompactSpace`: open subsets are locally compact.
* `exists_measures_of_le`: bounded functionals on test functions are differences of measures.
* `MemBV.exists_measures`: the representation of `∂_v f` by measures.
-/

open MeasureTheory Distribution TopologicalSpace Set LineDeriv
open scoped Distributions ENNReal CompactlySupported

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

namespace TestFunction

open BV

/-- The restriction of a test function on `Ω` to the subtype `Ω`, as a compactly supported
continuous function. -/
def toCc (φ : 𝓓(Ω, ℝ)) : C_c(Ω, ℝ) where
  toFun x := φ x
  continuous_toFun := φ.continuous.comp continuous_subtype_val
  hasCompactSupport' := by
    refine HasCompactSupport.intro (K := Subtype.val ⁻¹' tsupport φ) ?_ fun x hx ↦
      image_eq_zero_of_notMem_tsupport hx
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by simpa using φ.tsupport_subset)]
    exact φ.hasCompactSupport

@[simp]
theorem toCc_apply (φ : 𝓓(Ω, ℝ)) (x : Ω) : toCc φ x = φ x := rfl

/-- `toCc` as a linear map. -/
def toCcₗ : 𝓓(Ω, ℝ) →ₗ[ℝ] C_c(Ω, ℝ) where
  toFun := toCc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toCcₗ_apply (φ : 𝓓(Ω, ℝ)) : toCcₗ φ = toCc φ := rfl

/-- The sup norm of a test function bounds its values. -/
theorem abs_le_norm_toCc (φ : 𝓓(Ω, ℝ)) (x : E) :
    |φ x| ≤ ‖(toCc φ).toBoundedContinuousFunction‖ := by
  by_cases hx : x ∈ Ω
  · simpa using (toCc φ).toBoundedContinuousFunction.norm_coe_le_norm ⟨x, hx⟩
  · have : φ x = 0 := by simpa using φ.zero_on_compl hx
    rw [this, abs_zero]
    exact norm_nonneg _

end TestFunction

namespace BV

open TestFunction

variable [FiniteDimensional ℝ E]

/-- An open subset of a finite-dimensional real normed space is locally compact. As a
consequence, every finite Borel measure on it is regular
(`Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure`). -/
instance TopologicalSpace.Opens.locallyCompactSpace (Ω : Opens E) : LocallyCompactSpace Ω :=
  Ω.isOpen.locallyCompactSpace

variable [MeasureSpace E] [BorelSpace E]

/-- **Riesz representation for functionals on test functions.** A linear functional on `𝓓(Ω, ℝ)`
that is bounded by `C` times the sup norm is the difference of two finite measures of mass at most
`C`. -/
theorem exists_measures_of_le (L : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ φ, L φ ≤ C * ‖(toCc φ).toBoundedContinuousFunction‖) :
    ∃ μ ν : Measure Ω, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ univ ≤ ENNReal.ofReal C ∧ ν univ ≤ ENNReal.ofReal C ∧
      ∀ φ : 𝓓(Ω, ℝ), L φ = ∫ x, φ x ∂μ - ∫ x, φ x ∂ν := by
  let N : C_c(Ω, ℝ) → ℝ := fun g ↦ C * ‖g.toBoundedContinuousFunction‖
  obtain ⟨Λ, hΛT, hΛN⟩ := LinearMap.exists_extension_of_le_sublinear_comp toCcₗ L N
    (fun c hc g ↦ by
      change C * ‖(c • g).toBoundedContinuousFunction‖ = c * (C * _)
      have : (c • g).toBoundedContinuousFunction = c • g.toBoundedContinuousFunction := rfl
      rw [this, norm_smul, Real.norm_of_nonneg hc.le]
      ring)
    (fun g h ↦ by
      change C * ‖(g + h).toBoundedContinuousFunction‖ ≤
        C * ‖g.toBoundedContinuousFunction‖ + C * ‖h.toBoundedContinuousFunction‖
      have : (g + h).toBoundedContinuousFunction =
          g.toBoundedContinuousFunction + h.toBoundedContinuousFunction := rfl
      rw [this, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hC)
    hL
  -- the bound in the form needed by the Riesz representation
  have hΛr : ∀ g : C_c(Ω, ℝ), ∀ r, 0 ≤ r → (∀ x, |g x| ≤ r) → Λ g ≤ C * r := by
    intro g r hr hg
    refine (hΛN g).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact (BoundedContinuousFunction.norm_le hr).2 fun x ↦ by simpa using hg x
  have hΛ : Λ.IsOrderBounded := LinearMap.isOrderBounded_of_le_mul hΛr
  have hΛ1 : ∀ g : C_c(Ω, ℝ), (∀ x, |g x| ≤ 1) → Λ g ≤ C := fun g hg ↦ by
    simpa using hΛr g 1 zero_le_one hg
  have hμ := LinearMap.rieszMeasure_posPart_univ_le hΛ hΛ1
  have hν := LinearMap.rieszMeasure_negPart_univ_le hΛ hΛ1
  refine ⟨RealRMK.rieszMeasure (Λ.posPart hΛ), RealRMK.rieszMeasure (Λ.negPart hΛ),
    ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩, ⟨hν.trans_lt ENNReal.ofReal_lt_top⟩, hμ, hν,
    fun φ ↦ ?_⟩
  have := LinearMap.integral_rieszMeasure_posPart_sub_negPart hΛ (toCc φ)
  simp only [toCc_apply] at this
  rw [this, ← toCcₗ_apply, ← LinearMap.comp_apply, hΛT]

/-- **The derivative of a BV function is a measure.** If `f ∈ BV(Ω)` and `v ∈ E`, there are
finite measures `μ, ν` on `Ω`, of mass at most `‖v‖ V(f, Ω)`, with
`∂_v f (φ) = ∫ φ dμ - ∫ φ dν` for all test functions `φ`. (Finite measures on `Ω` are
automatically regular.) -/
theorem MemBV.exists_measures {f : E → ℝ} (hf : MemBV Ω f) (v : E) :
    ∃ μ ν : Measure Ω, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ univ ≤ ENNReal.ofReal (‖v‖ * (variation Ω f).toReal) ∧
      ν univ ≤ ENNReal.ofReal (‖v‖ * (variation Ω f).toReal) ∧
      ∀ φ : 𝓓(Ω, ℝ), ∂_{v} (ofFun Ω f volume ⊤) φ = ∫ x, φ x ∂μ - ∫ x, φ x ∂ν := by
  set C := ‖v‖ * (variation Ω f).toReal with hC_def
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg v) ENNReal.toReal_nonneg
  have hV : variation Ω f ≠ ∞ := hf.2.ne
  have hf_li : LocallyIntegrableOn f Ω := hf.1.locallyIntegrableOn
  -- the functional on test functions
  let L : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ := (∂_{v} (ofFun Ω f volume ⊤) : 𝓓'(Ω, ℝ)).toLinearMap
  have hL_apply (φ : 𝓓(Ω, ℝ)) : L φ = -∫ x, f x * (∂_{v} φ) x := by
    change ∂_{v} (ofFun Ω f volume ⊤) φ = _
    rw [lineDerivOp_apply_apply, map_neg, ofFun_apply hf_li]
    simp only [smul_eq_mul, mul_comm]
  refine exists_measures_of_le L hC fun φ ↦ ?_
  rw [hL_apply]
  have := abs_integral_mul_lineDeriv_le hV φ v (norm_nonneg _) (abs_le_norm_toCc φ)
  rw [mul_right_comm] at this
  exact (neg_le_abs _).trans this

end BV
