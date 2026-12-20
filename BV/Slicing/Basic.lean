/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Localization

/-!
# One-dimensional slices

Let `Φ : W × ℝ ≃L[ℝ] E` be a linear isomorphism which preserves the measure, and `v = Φ (0, 1)`. The
slices of `Ω ⊆ E` and `f : E → ℝ` in direction `v` are `Ω^y = {t | Φ (y, t) ∈ Ω}` and
`f^y (t) = f (Φ (y, t))`, `y ∈ W`. The typical example is `W = v^⊥` and `Φ (y, t) = y + t v`.

## Main declarations

* `sliceOpens Φ Ω y`, `slice Φ f y`, `sliceDir Φ`.
* `lintegral_slice`, `integral_slice`: Fubini's theorem.
* `TestFunction.slice`: slices of test functions.
* `HasDirDeriv Ω f v μ s`: `D_v f = s μ` in `Ω`; `MemBV.hasDirDeriv`.
* `divCLM_real`: in one dimension the divergence is the derivative.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [SFinite (volume : Measure W)]
  (Φ : (W × ℝ) ≃L[ℝ] E)

namespace BV

/-- The direction of the slices. -/
def sliceDir : E := Φ (0, 1)

/-- The slice of an open set. -/
def sliceOpens (Ω : Opens E) (y : W) : Opens ℝ :=
  ⟨{t | Φ (y, t) ∈ Ω}, Ω.isOpen.preimage (Φ.continuous.comp (by fun_prop))⟩

/-- The slice of a function. -/
def slice {X : Type*} (f : E → X) (y : W) : ℝ → X := fun t ↦ f (Φ (y, t))

variable {Φ}

@[simp]
theorem mem_sliceOpens {y : W} {t : ℝ} : t ∈ sliceOpens Φ Ω y ↔ Φ (y, t) ∈ Ω := Iff.rfl

@[simp]
theorem slice_apply {X : Type*} (f : E → X) (y : W) (t : ℝ) : slice Φ f y t = f (Φ (y, t)) := rfl

theorem apply_add_smul (y : W) (t s : ℝ) : Φ (y, t + s) = Φ (y, t) + s • sliceDir Φ := by
  rw [sliceDir, ← map_smul, ← map_add]
  simp

theorem continuous_line (y : W) : Continuous fun t : ℝ ↦ Φ (y, t) :=
  Φ.continuous.comp (by fun_prop)

theorem isClosedEmbedding_line (y : W) : IsClosedEmbedding fun t : ℝ ↦ Φ (y, t) :=
  Φ.toHomeomorph.isClosedEmbedding.comp
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (by fun_prop)
      (fun _ _ h ↦ (Prod.mk.inj h).2) (isClosedMap_prodMk_left y))

theorem hasDerivAt_line (y : W) (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Φ (y, t)) (sliceDir Φ) t := by
  have h : (fun s : ℝ ↦ Φ (y, s)) = fun s ↦ Φ (y, 0) + s • sliceDir Φ := by
    funext s
    rw [← apply_add_smul, zero_add]
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (sliceDir Φ)).const_add (Φ (y, 0))

theorem measurable_slice {X : Type*} [MeasurableSpace X] {f : E → X} (hf : Measurable f) (y : W) :
    Measurable (slice Φ f y) := hf.comp (continuous_line y).measurable

/-! ### Fubini's theorem -/

section Fubini

variable (hΦ : MeasurePreserving Φ (volume : Measure (W × ℝ)) volume)

include hΦ

theorem lintegral_slice {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y : W, ∫⁻ t : ℝ, g (Φ (y, t)) = ∫⁻ x, g x := by
  rw [← hΦ.lintegral_comp hg, Measure.volume_eq_prod,
    lintegral_prod (fun z ↦ g (Φ z)) (hg.comp Φ.continuous.measurable).aemeasurable]

theorem integrable_comp_line {g : E → ℝ} (hg : Integrable g) :
    Integrable (fun z : W × ℝ ↦ g (Φ z)) ((volume : Measure W).prod volume) :=
  (hΦ.integrable_comp_emb Φ.toHomeomorph.measurableEmbedding).2 hg

theorem ae_integrable_slice {g : E → ℝ} (hg : Integrable g) :
    ∀ᵐ y : W, Integrable (slice Φ g y) := (integrable_comp_line hΦ hg).prod_right_ae

theorem integrable_integral_slice {g : E → ℝ} (hg : Integrable g) :
    Integrable fun y : W ↦ ∫ t, g (Φ (y, t)) := (integrable_comp_line hΦ hg).integral_prod_left

theorem integral_slice {g : E → ℝ} (hg : Integrable g) :
    ∫ y : W, ∫ t : ℝ, g (Φ (y, t)) = ∫ x, g x := by
  rw [← hΦ.integral_comp Φ.toHomeomorph.measurableEmbedding, Measure.volume_eq_prod,
    integral_prod _ (integrable_comp_line hΦ hg)]

/-- Slices of a set of measure zero. -/
theorem ae_slice_of_ae {P : E → Prop} (h : ∀ᵐ x, P x) : ∀ᵐ y : W, ∀ᵐ t : ℝ, P (Φ (y, t)) := by
  have h1 := hΦ.quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at h1
  exact Measure.ae_ae_of_ae_prod h1

theorem ae_integrableOn_slice {f : E → ℝ} (hf : IntegrableOn f Ω) :
    ∀ᵐ y : W, IntegrableOn (slice Φ f y) (sliceOpens Φ Ω y) := by
  filter_upwards [ae_integrable_slice hΦ
    ((integrable_indicator_iff Ω.isOpen.measurableSet).2 hf)] with y hy
  exact (integrable_indicator_iff (sliceOpens Φ Ω y).isOpen.measurableSet).1 hy

end Fubini

/-! ### Derivatives and test functions -/

theorem deriv_slice {g : E → ℝ} {y : W} {t : ℝ} (hg : DifferentiableAt ℝ g (Φ (y, t))) :
    HasDerivAt (slice Φ g y) (fderiv ℝ g (Φ (y, t)) (sliceDir Φ)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line y t)

theorem contDiff_slice {g : E → ℝ} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) (y : W) :
    ContDiff ℝ n (slice Φ g y) :=
  hg.comp (Φ.contDiff.comp (contDiff_const.prodMk contDiff_id))

variable (Φ) in
/-- The slice of a test function. -/
def _root_.TestFunction.slice (ψ : 𝓓(Ω, ℝ)) (y : W) : 𝓓(sliceOpens Φ Ω y, ℝ) :=
  ⟨BV.slice Φ ψ y, contDiff_slice ψ.contDiff y,
    ψ.hasCompactSupport.comp_isClosedEmbedding (isClosedEmbedding_line y), fun _ ht ↦
      ψ.tsupport_subset (tsupport_comp_subset_preimage ψ (continuous_line y) ht)⟩

@[simp]
theorem _root_.TestFunction.slice_apply (ψ : 𝓓(Ω, ℝ)) (y : W) (t : ℝ) :
    ψ.slice Φ y t = ψ (Φ (y, t)) := rfl

/-- `f ∂_v ψ` is integrable. -/
theorem integrable_mul_lineDeriv {f : E → ℝ} (hf : IntegrableOn f Ω) (ψ : 𝓓(Ω, ℝ)) (v : E) :
    Integrable fun x ↦ f x * lineDeriv ℝ ψ x v := by
  have hψc : Continuous fun x ↦ fderiv ℝ ψ x v :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B, hB⟩ := (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hψc
  have h1 := ((integrable_indicator_iff Ω.isOpen.measurableSet).2 hf).mul_bdd (c := B)
    hψc.aestronglyMeasurable (ae_of_all _ hB)
  refine h1.congr (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  rw [((ψ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
  by_cases hx : x ∈ (Ω : Set E)
  · rw [indicator_of_mem hx]
  · have : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hx (ψ.tsupport_subset (tsupport_fderiv_subset ℝ h))
    simp [this]

/-! ### Functions whose derivative in one direction is a measure -/

/-- `D_v f = s μ` in `Ω`: `f ∈ L¹(Ω)`, the s-finite measure `μ` is concentrated on `Ω`, `s ∈ L¹(μ)`
is measurable, and `∫ f ∂_v ψ = -∫ ψ s dμ` for all test functions `ψ`. For `f ∈ BV(Ω)` one may take
`μ = |Df|` and `s = ν_f v` (`MemBV.hasDirDeriv`); for a field of bounded deformation `u`, the
function `f = u·ξ` satisfies `D_ξ f = ⟨Eu ξ, ξ⟩`. -/
structure HasDirDeriv (Ω : Opens E) (f : E → ℝ) (v : E) (μ : Measure E) (s : E → ℝ) : Prop where
  integrableOn : IntegrableOn f Ω
  compl_null : μ (Ω : Set E)ᶜ = 0
  sFinite : SFinite μ
  measurable : Measurable s
  integrable : Integrable s μ
  integral_eq : ∀ ψ : 𝓓(Ω, ℝ), ∫ x, f x * lineDeriv ℝ ψ x v = -∫ z, ψ z * s z ∂μ

theorem MemBV.integral_mul_lineDeriv_eq_polarExt {f : E → ℝ} (hf : MemBV Ω f) (ψ : 𝓓(Ω, ℝ))
    (v : E) : ∫ y, f y * lineDeriv ℝ ψ y v = -∫ z, ψ z * polarExt Ω f z v ∂(varPush Ω f) := by
  rw [hf.integral_mul_lineDeriv_eq_polar ψ v]
  unfold varPush
  rw [measurableEmbedding_val.integral_map]
  simp only [polarExt_coe]

theorem MemBV.ae_abs_polarExt_le {f : E → ℝ} (hf : MemBV Ω f) (v : E) :
    ∀ᵐ z ∂(varPush Ω f), |polarExt Ω f z v| ≤ ‖v‖ := by
  filter_upwards [hf.ae_norm_polarExt] with z hz
  simpa [hz] using (polarExt Ω f z).le_opNorm v

theorem MemBV.integrable_polarExt_apply {f : E → ℝ} (hf : MemBV Ω f) (v : E) :
    Integrable (fun z ↦ polarExt Ω f z v) (varPush Ω f) :=
  Integrable.mono' (integrable_const ‖v‖)
    (hf.measurable_polarExt.apply_continuousLinearMap v).aestronglyMeasurable
    (hf.ae_abs_polarExt_le v)

/-- A `BV` function satisfies `D_v f = (ν_f v) |Df|`. -/
theorem MemBV.hasDirDeriv {f : E → ℝ} (hf : MemBV Ω f) (v : E) :
    HasDirDeriv Ω f v (varPush Ω f) (fun z ↦ polarExt Ω f z v) :=
  ⟨hf.1, varPush_compl f, inferInstance, hf.measurable_polarExt.apply_continuousLinearMap v,
    hf.integrable_polarExt_apply v, fun ψ ↦ hf.integral_mul_lineDeriv_eq_polarExt ψ v⟩

theorem norm_eq_abs_apply_one (L : ℝ →L[ℝ] ℝ) : ‖L‖ = |L 1| := by
  refine le_antisymm (L.opNorm_le_bound (abs_nonneg _) fun x ↦ ?_) ?_
  · have h : L x = x * L 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [h, norm_mul, mul_comm, Real.norm_eq_abs (L 1)]
  · simpa using L.le_opNorm 1

/-- In one dimension the divergence is the derivative. -/
theorem divCLM_real {U : Opens ℝ} (φ : 𝓓(U, ℝ)) (t : ℝ) : divCLM φ t = deriv φ t := by
  rw [divCLM_apply, ← fderiv_apply_one_eq_deriv]
  set L : ℝ →L[ℝ] ℝ := fderiv ℝ φ t
  have : (L : ℝ →ₗ[ℝ] ℝ) = L 1 • LinearMap.id := by
    ext; simp
  rw [this, map_smul, LinearMap.trace_id]
  simp

theorem lineDeriv_real (φ : ℝ → ℝ) (t : ℝ) : lineDeriv ℝ φ t 1 = deriv φ t := by
  rw [lineDeriv]
  have h := deriv_comp_const_add (f := φ) (a := t) (x := 0)
  simpa using h

theorem _root_.TestFunction.lineDeriv_slice (ψ : 𝓓(Ω, ℝ)) (y : W) (t : ℝ) :
    lineDeriv ℝ (ψ.slice Φ y) t 1 = lineDeriv ℝ ψ (Φ (y, t)) (sliceDir Φ) := by
  have h := (ψ.contDiff.differentiable (by simp)) (Φ (y, t))
  rw [lineDeriv_real, h.lineDeriv_eq_fderiv]
  exact (deriv_slice h).deriv

/-- Integration by parts for smooth functions on the line. -/
theorem integral_mul_deriv_testFunction {U : Opens ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (φ : 𝓓(U, ℝ)) : ∫ t, g t * deriv φ t = -∫ t, deriv g t * φ t := by
  have hφ : ContDiff ℝ 1 φ := φ.contDiff.of_le (by simp)
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  refine integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ (hg.differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ (hφ.differentiable (by simp) x).hasDerivAt) ?_ ?_ ?_
  · exact (hg.continuous.mul hφ').integrable_of_hasCompactSupport φ.hasCompactSupport.deriv.mul_left
  · exact ((hg.continuous_deriv le_rfl).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  · exact (hg.continuous.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left

end BV
