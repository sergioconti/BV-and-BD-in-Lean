/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Decomposition.W11

/-!
# The derivative of `f - θ` for a test function `θ`

For `f ∈ BV(Ω)` and `θ ∈ 𝓓(Ω)`, the Lebesgue decomposition of `D(f - θ)` is obtained from that of
`Df` by subtracting `∇θ dx` from the absolutely continuous part; the singular part is unchanged:
`∇(f - θ) = ∇f - ∇θ` a.e. and `D^s(f - θ) = D^s f`. Consequently
`|D(f - θ)|(A) = ∫_A ‖∇f - ∇θ‖ dx + |D^s f|(A)`.

## Main declarations

* `MemBV.sub_testFunction`, `MemBV.lineDerivMeasure_sub`.
* `derivDensity_sub_testFunction_ae`, `derivSing_sub_testFunction`.
* `MemBV.totalVariation_sub_testFunction_apply`, `MemBV.variation_sub_testFunction_eq`.
-/

open MeasureTheory Distribution TopologicalSpace Set LineDeriv
open scoped Distributions ENNReal
open TestFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

omit [FiniteDimensional ℝ E] in
theorem _root_.TestFunction.integrableOn_fderiv_apply (θ : 𝓓(Ω, ℝ)) (v : E) :
    IntegrableOn (fun x ↦ fderiv ℝ θ x v) Ω := by
  have hc : Continuous fun x ↦ fderiv ℝ θ x v :=
    ((θ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact (hc.integrable_of_hasCompactSupport (θ.hasCompactSupport.fderiv_apply ℝ v)).integrableOn

theorem _root_.TestFunction.hasWeakLineDeriv (θ : 𝓓(Ω, ℝ)) (v : E) :
    HasWeakLineDeriv Ω (⇑θ) v (fun x ↦ fderiv ℝ θ x v) :=
  ContDiffOn.hasWeakLineDeriv (θ.contDiff.contDiffOn.of_le (by simp)) v

/-- A test function is in `W^{1,1}(Ω)`. -/
theorem _root_.TestFunction.isW11 (θ : 𝓓(Ω, ℝ)) : IsW11 Ω (⇑θ) :=
  ⟨(θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport).integrableOn,
    fun v ↦ ⟨_, θ.integrableOn_fderiv_apply v, θ.hasWeakLineDeriv v⟩⟩

theorem MemBV.sub_testFunction {f : E → ℝ} (hf : MemBV Ω f) (θ : 𝓓(Ω, ℝ)) :
    MemBV Ω (f - ⇑θ) :=
  hf.sub (TestFunction.isW11 θ).memBV

/-- `D_v θ = ∂_v θ dx` for a test function. -/
theorem lineDerivMeasure_testFunction (θ : 𝓓(Ω, ℝ)) (v : E) :
    lineDerivMeasure Ω (⇑θ) v = (Opens.leb Ω).withDensityᵥ (fun x : Ω ↦ fderiv ℝ θ x v) :=
  (TestFunction.isW11 θ).lineDerivMeasure_eq_withDensityᵥ (θ.integrableOn_fderiv_apply v)
    (θ.hasWeakLineDeriv v)

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- Linearity of `f ↦ D_v f` (subtraction). -/
theorem MemBV.lineDerivMeasure_sub {f g : E → ℝ} (hf : MemBV Ω f) (hg : MemBV Ω g) (v : E) :
    lineDerivMeasure Ω (f - g) v = lineDerivMeasure Ω f v - lineDerivMeasure Ω g v := by
  set sf := lineDerivMeasure Ω f v
  set sg := lineDerivMeasure Ω g v
  set jf := sf.toJordanDecomposition
  set jg := sg.toJordanDecomposition
  have hsf : jf.posPart.toSignedMeasure - jf.negPart.toSignedMeasure = sf :=
    sf.toSignedMeasure_toJordanDecomposition
  have hsg : jg.posPart.toSignedMeasure - jg.negPart.toSignedMeasure = sg :=
    sg.toSignedMeasure_toJordanDecomposition
  have hrep := (hf.sub hg).lineDerivMeasure_eq v (μ := jf.posPart + jg.negPart)
    (ν := jf.negPart + jg.posPart) (fun φ ↦ ?_)
  · rw [hrep, Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, ← hsf, ← hsg]
    abel
  · have hfl := hf.1.locallyIntegrableOn
    have hgl := hg.1.locallyIntegrableOn
    have e : ofFun Ω (f - g) volume ⊤ = ofFun Ω f volume ⊤ - ofFun Ω g volume ⊤ := by
      rw [sub_eq_add_neg, ofFun_add hfl hgl.neg, ofFun_neg, ← sub_eq_add_neg]
    have hi (m : Measure Ω) [IsFiniteMeasure m] : Integrable (fun x : Ω ↦ φ x) m :=
      TestFunction.integrable_of_isFiniteMeasure φ m
    rw [e, sub_eq_add_neg, lineDerivOp_add, lineDerivOp_neg, ← sub_eq_add_neg,
      sub_apply, hf.lineDerivOp_ofFun_apply v φ,
      hg.lineDerivOp_ofFun_apply v φ, integral_add_measure (hi _) (hi _),
      integral_add_measure (hi _) (hi _)]
    ring

omit [FiniteDimensional ℝ E] in
theorem _root_.TestFunction.integrable_fderiv_apply_leb (θ : 𝓓(Ω, ℝ)) (v : E) :
    Integrable (fun x : Ω ↦ fderiv ℝ θ x v) (Opens.leb Ω) :=
  (integrableOn_iff_comap_subtypeVal Ω.isOpen.measurableSet).1 (θ.integrableOn_fderiv_apply v)

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- Linearity of `f ↦ D_v f` (addition). -/
theorem MemBV.lineDerivMeasure_add {f g : E → ℝ} (hf : MemBV Ω f) (hg : MemBV Ω g) (v : E) :
    lineDerivMeasure Ω (f + g) v = lineDerivMeasure Ω f v + lineDerivMeasure Ω g v := by
  have h := (hf.add hg).lineDerivMeasure_sub hg v
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

/-- Decomposition of `D_v (f - θ)`: the singular part of `D_v f` plus the density
`d(D_v f)/dx - ∂_v θ`. -/
theorem MemBV.lineDerivMeasure_sub_testFunction_eq {f : E → ℝ} (hf : MemBV Ω f) (θ : 𝓓(Ω, ℝ))
    (v : E) :
    lineDerivMeasure Ω (f - ⇑θ) v = (lineDerivMeasure Ω f v).singularPart (Opens.leb Ω) +
      (Opens.leb Ω).withDensityᵥ
        ((lineDerivMeasure Ω f v).rnDeriv (Opens.leb Ω) - fun x : Ω ↦ fderiv ℝ θ x v) := by
  rw [hf.lineDerivMeasure_sub (TestFunction.isW11 θ).memBV, lineDerivMeasure_testFunction,
    withDensityᵥ_sub (SignedMeasure.integrable_rnDeriv _ _) (θ.integrable_fderiv_apply_leb v)]
  have := (lineDerivMeasure Ω f v).singularPart_add_withDensity_rnDeriv_eq (Opens.leb Ω)
  conv_lhs => rw [← this]
  abel

/-- The density of `D_v (f - θ)` is `d(D_v f)/dx - ∂_v θ`. -/
theorem MemBV.rnDeriv_sub_testFunction_ae {f : E → ℝ} (hf : MemBV Ω f) (θ : 𝓓(Ω, ℝ)) (v : E) :
    (lineDerivMeasure Ω (f - ⇑θ) v).rnDeriv (Opens.leb Ω) =ᵐ[Opens.leb Ω]
      (lineDerivMeasure Ω f v).rnDeriv (Opens.leb Ω) - fun x : Ω ↦ fderiv ℝ θ x v :=
  (SignedMeasure.eq_rnDeriv (s := lineDerivMeasure Ω (f - ⇑θ) v) (μ := Opens.leb Ω)
    ((lineDerivMeasure Ω f v).singularPart (Opens.leb Ω))
    ((lineDerivMeasure Ω f v).rnDeriv (Opens.leb Ω) - fun x : Ω ↦ fderiv ℝ θ x v)
    ((SignedMeasure.integrable_rnDeriv _ _).sub (θ.integrable_fderiv_apply_leb v))
    (SignedMeasure.mutuallySingular_singularPart _ _)
    (hf.lineDerivMeasure_sub_testFunction_eq θ v)).symm

/-- The singular part of `D_v (f - θ)` is that of `D_v f`. -/
theorem MemBV.singularPart_lineDerivMeasure_sub_testFunction {f : E → ℝ} (hf : MemBV Ω f)
    (θ : 𝓓(Ω, ℝ)) (v : E) :
    (lineDerivMeasure Ω (f - ⇑θ) v).singularPart (Opens.leb Ω) =
      (lineDerivMeasure Ω f v).singularPart (Opens.leb Ω) :=
  (SignedMeasure.eq_singularPart (s := lineDerivMeasure Ω (f - ⇑θ) v) (μ := Opens.leb Ω)
    ((lineDerivMeasure Ω f v).singularPart (Opens.leb Ω))
    ((lineDerivMeasure Ω f v).rnDeriv (Opens.leb Ω) - fun x : Ω ↦ fderiv ℝ θ x v)
    (SignedMeasure.mutuallySingular_singularPart _ _)
    (hf.lineDerivMeasure_sub_testFunction_eq θ v)).symm

/-- `∇(f - θ) = ∇f - ∇θ` almost everywhere. -/
theorem MemBV.derivDensity_sub_testFunction_ae {f : E → ℝ} (hf : MemBV Ω f) (θ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂(Opens.leb Ω),
      derivDensity Ω (f - ⇑θ) x = derivDensity Ω f x - fderiv ℝ θ x := by
  filter_upwards [ae_all_iff.2 fun i : Fin (Module.finrank ℝ E) ↦
    hf.rnDeriv_sub_testFunction_ae θ (Module.finBasis ℝ E i)] with x hx
  simp only [derivDensity, lineDerivDensity]
  conv_rhs => rw [ContinuousLinearMap.eq_sum_finBasis (fderiv ℝ θ x)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx i, Pi.sub_apply]
  ext w
  simp [sub_mul]

/-- `D^s (f - θ) = D^s f`. -/
theorem MemBV.derivSing_sub_testFunction {f : E → ℝ} (hf : MemBV Ω f) (θ : 𝓓(Ω, ℝ)) :
    derivSing Ω (f - ⇑θ) = derivSing Ω f := by
  refine VectorMeasure.ext fun A hA ↦ ?_
  refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ E).ext fun i ↦ ?_)
  change derivSing Ω (f - ⇑θ) A (Module.finBasis ℝ E i) = derivSing Ω f A (Module.finBasis ℝ E i)
  rw [derivSing_apply_apply _ hA, derivSing_apply_apply _ hA,
    hf.singularPart_lineDerivMeasure_sub_testFunction]

/-- **The total variation of `f - θ`**: `|D(f - θ)|(A) = ∫_A ‖∇f - ∇θ‖ dx + |D^s f|(A)`. -/
theorem MemBV.totalVariation_sub_testFunction_apply {f : E → ℝ} (hf : MemBV Ω f) (θ : 𝓓(Ω, ℝ))
    {A : Set Ω} (hA : MeasurableSet A) :
    totalVariation Ω (f - ⇑θ) A =
      ∫⁻ x in A, ‖derivDensity Ω f x - fderiv ℝ θ x‖ₑ ∂(Opens.leb Ω) +
        (derivSing Ω f).variation (V := E →L[ℝ] ℝ) A := by
  have h := congrArg (fun m : Measure Ω ↦ m A) (totalVariation_eq_add (Ω := Ω) (f - ⇑θ))
  simp only [add_apply, withDensity_apply _ hA] at h
  rw [h, hf.derivSing_sub_testFunction]
  congr 1
  exact lintegral_congr_ae (ae_restrict_of_ae (hf.derivDensity_sub_testFunction_ae θ |>.mono
    fun x hx ↦ by simp only [hx]))

/-- **Variation of `f - θ` on a sub-open set**. -/
theorem MemBV.variation_sub_testFunction_eq {f : E → ℝ} (hf : MemBV Ω f) (θ : 𝓓(Ω, ℝ))
    {Ω' : Opens E} (h : Ω' ≤ Ω) :
    variation Ω' (f - ⇑θ) =
      ∫⁻ x in Subtype.val ⁻¹' (Ω' : Set E), ‖derivDensity Ω f x - fderiv ℝ θ x‖ₑ
          ∂(Opens.leb Ω) +
        (derivSing Ω f).variation (V := E →L[ℝ] ℝ) (Subtype.val ⁻¹' (Ω' : Set E)) := by
  rw [← (hf.sub_testFunction θ).totalVariation_eq_variation_of_le h,
    hf.totalVariation_sub_testFunction_apply θ
      (measurable_subtype_coe Ω'.isOpen.measurableSet)]

end BV
