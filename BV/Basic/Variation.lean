/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Basic.WeakDeriv
import Mathlib.LinearAlgebra.Trace

/-!
# Total variation and functions of bounded variation

Let `E` be a finite-dimensional real normed space with a Haar measure, and `Ω ⊆ E` open.
For a vector-valued test function `φ ∈ 𝓓(Ω, E)` we define its divergence
`div φ = tr (Dφ) ∈ 𝓓(Ω, ℝ)`, and the *total variation* of `f : E → ℝ` on `Ω`
$$ V(f, Ω) = \sup \{ ∫ f \, \mathrm{div} φ : φ ∈ 𝓓(Ω, E), \ ‖φ‖_∞ ≤ 1 \} ∈ [0, ∞]. $$
A function is of bounded variation on `Ω` if it is integrable on `Ω` and `V(f, Ω) < ∞`.

When `E` is a Euclidean space this is the usual total variation; for a general norm on `E`
it is the anisotropic total variation `∫ ‖Df‖_*` with respect to the dual norm.

## Main declarations

* `TestFunction.divCLM`: the divergence `𝓓(Ω, E) →L[ℝ] 𝓓(Ω, ℝ)`.
* `variation Ω f`: the total variation of `f` on `Ω`, valued in `ℝ≥0∞`.
* `MemBV Ω f`: `f` is of bounded variation on `Ω`; `memBV_finsetSum`: `BV(Ω)` is a vector space.
* `variation_le_liminf`: lower semicontinuity of the total variation with respect to
  distributional (in particular `L¹_loc`) convergence.
-/

open MeasureTheory Distribution TopologicalSpace Filter Topology LineDeriv
open scoped Distributions ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

namespace TestFunction

open BV

variable (E) in
/-- The trace, as a continuous linear form on `E →L[ℝ] E`. -/
def traceCLM : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ)

theorem traceCLM_apply (A : E →L[ℝ] E) : traceCLM E A = LinearMap.trace ℝ E A := rfl

/-- The divergence of a vector-valued test function, as a continuous linear map
`𝓓(Ω, E) →L[ℝ] 𝓓(Ω, ℝ)`. -/
def divCLM : 𝓓(Ω, E) →L[ℝ] 𝓓(Ω, ℝ) :=
  postcompCLM (traceCLM E) ∘L fderivCLM ℝ ⊤ ⊤

theorem divCLM_apply (φ : 𝓓(Ω, E)) (x : E) :
    divCLM φ x = LinearMap.trace ℝ E (fderiv ℝ φ x) := by
  simp [divCLM, traceCLM_apply]

end TestFunction

namespace BV

open TestFunction

variable [MeasureSpace E]

variable (Ω) in
/-- The total variation of `f` on the open set `Ω`:
`⨆ { ∫ f div φ : φ ∈ 𝓓(Ω, E), ‖φ‖ ≤ 1 }`. -/
def variation (f : E → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ ≤ 1), ENNReal.ofReal (∫ x, f x * divCLM φ x)

variable (Ω) in
/-- `f` is of bounded variation on `Ω`: it is integrable on `Ω` and has finite total
variation. -/
def MemBV (f : E → ℝ) : Prop :=
  IntegrableOn f Ω ∧ variation Ω f < ∞

theorem le_variation {f : E → ℝ} (φ : 𝓓(Ω, E)) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x, f x * divCLM φ x) ≤ variation Ω f :=
  le_iSup₂_of_le (f := fun φ (_ : ∀ x, ‖φ x‖ ≤ 1) ↦ ENNReal.ofReal (∫ x, f x * divCLM φ x))
    φ hφ le_rfl

theorem variation_le_iff {f : E → ℝ} {c : ℝ≥0∞} :
    variation Ω f ≤ c ↔
      ∀ φ : 𝓓(Ω, E), (∀ x, ‖φ x‖ ≤ 1) → ENNReal.ofReal (∫ x, f x * divCLM φ x) ≤ c :=
  iSup₂_le_iff

omit [FiniteDimensional ℝ E] in
/-- The integral `∫ f * ψ` against a test function only depends on `f` on `Ω`. -/
theorem integral_mul_testFunction_congr_ae {f f' : E → ℝ} (h : f =ᵐ[volume.restrict Ω] f')
    (ψ : 𝓓(Ω, ℝ)) : ∫ x, f x * ψ x = ∫ x, f' x * ψ x := by
  have h₁ : ∀ x ∉ (Ω : Set E), f x * ψ x = 0 := fun x hx ↦ by simp [ψ.zero_on_compl hx]
  have h₂ : ∀ x ∉ (Ω : Set E), f' x * ψ x = 0 := fun x hx ↦ by simp [ψ.zero_on_compl hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  exact integral_congr_ae (h.mul ae_eq_rfl)

/-- The total variation only depends on the a.e. class of `f` on `Ω`. -/
theorem variation_congr_ae {f f' : E → ℝ} (h : f =ᵐ[volume.restrict Ω] f') :
    variation Ω f = variation Ω f' := by
  simp only [variation, integral_mul_testFunction_congr_ae h]

theorem MemBV.congr_ae {f f' : E → ℝ} (hf : MemBV Ω f) (h : f =ᵐ[volume.restrict Ω] f') :
    MemBV Ω f' :=
  ⟨hf.1.congr_fun_ae h, variation_congr_ae h ▸ hf.2⟩

/-- **Lower semicontinuity of the total variation.** If `f k → f` in the sense of
distributions on `Ω` (e.g. in `L¹_loc(Ω)`), then `V(f, Ω) ≤ liminf V(f k, Ω)`. -/
theorem variation_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot] {f : E → ℝ} {fk : ι → E → ℝ}
    (h : ∀ ψ : 𝓓(Ω, ℝ), Tendsto (fun k ↦ ∫ x, fk k x * ψ x) l (𝓝 (∫ x, f x * ψ x))) :
    variation Ω f ≤ liminf (fun k ↦ variation Ω (fk k)) l := by
  refine variation_le_iff.2 fun φ hφ ↦ ?_
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (h (divCLM φ))
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k ↦ le_variation φ hφ)

/-- Testing the variation with fields of sup norm at most `r`. -/
theorem integral_mul_divCLM_le {f : E → ℝ} (hf : variation Ω f ≠ ∞) (Ψ : 𝓓(Ω, E)) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x, ‖Ψ x‖ ≤ r) :
    ∫ x, f x * divCLM Ψ x ≤ r * (variation Ω f).toReal := by
  rcases hr.eq_or_lt with rfl | hr
  · have : Ψ = 0 := TestFunction.ext fun x ↦ by simpa using h x
    simp [this]
  have h1 : ∀ x, ‖(r⁻¹ • Ψ) x‖ ≤ 1 := fun x ↦ by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (inv_mul_le_iff₀ hr).2 (by simpa using h x)
  have := le_variation (f := f) (r⁻¹ • Ψ) h1
  rw [ENNReal.ofReal_le_iff_le_toReal hf, map_smul] at this
  simp only [smul_apply, smul_eq_mul, mul_left_comm (f _),
    integral_const_mul] at this
  exact (inv_mul_le_iff₀ hr).1 this

omit [MeasureSpace E] in
/-- The divergence of the vector field `x ↦ φ x • v` is the line derivative `∂_v φ`. -/
theorem divCLM_postcompCLM_toSpanSingleton (φ : 𝓓(Ω, ℝ)) (v x : E) :
    divCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ) x = (∂_{v} φ) x := by
  rw [divCLM_apply, TestFunction.lineDerivOp_apply', postcompCLM_apply]
  have : ⇑(ContinuousLinearMap.toSpanSingleton ℝ v) ∘ ⇑φ = fun y ↦ φ y • v := rfl
  rw [this, fderiv_smul_const (φ.contDiff.differentiable (by simp) x)]
  exact LinearMap.trace_smulRight _ _

/-- One-sided bound: `∫ f ∂_v φ ≤ ‖v‖ r V(f, Ω)` whenever `|φ| ≤ r`. -/
theorem integral_mul_lineDeriv_le {f : E → ℝ} (hf : variation Ω f ≠ ∞) (φ : 𝓓(Ω, ℝ)) (v : E)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, |φ x| ≤ r) :
    ∫ x, f x * (∂_{v} φ) x ≤ ‖v‖ * r * (variation Ω f).toReal := by
  have := integral_mul_divCLM_le hf (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)
    (mul_nonneg (norm_nonneg v) hr) fun x ↦ by
      rw [postcompCLM_apply, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg v)
  simpa only [divCLM_postcompCLM_toSpanSingleton] using this

/-- **The basic BV estimate**: `|∫ f ∂_v φ| ≤ ‖v‖ r V(f, Ω)` whenever `|φ| ≤ r`. -/
theorem abs_integral_mul_lineDeriv_le {f : E → ℝ} (hf : variation Ω f ≠ ∞) (φ : 𝓓(Ω, ℝ))
    (v : E) {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, |φ x| ≤ r) :
    |∫ x, f x * (∂_{v} φ) x| ≤ ‖v‖ * r * (variation Ω f).toReal := by
  refine abs_le.2 ⟨?_, integral_mul_lineDeriv_le hf φ v hr h⟩
  have := integral_mul_lineDeriv_le hf (-φ) v hr fun x ↦ by simpa using h x
  simp only [LineDeriv.lineDerivOp_neg, neg_apply, mul_neg, integral_neg] at this
  linarith

section Mono

variable {Ω' : Opens E}

omit [FiniteDimensional ℝ E] [MeasureSpace E] in
/-- A test field on `Ω` with support inside `Ω'` is a test field on `Ω'`. -/
theorem _root_.TestFunction.exists_eq_of_tsupport_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : 𝓓(Ω, F)) (h : tsupport Φ ⊆ Ω') : ∃ Φ' : 𝓓(Ω', F), ⇑Φ' = ⇑Φ :=
  ⟨⟨Φ, Φ.contDiff, Φ.hasCompactSupport, h⟩, rfl⟩

omit [MeasureSpace E] in
/-- The divergence only depends on the underlying function. -/
theorem divCLM_congr {Φ : 𝓓(Ω, E)} {Φ' : 𝓓(Ω', E)} (h : ⇑Φ' = ⇑Φ) (x : E) :
    divCLM Φ' x = divCLM Φ x := by
  rw [divCLM_apply, divCLM_apply, h]

omit [FiniteDimensional ℝ E] [MeasureSpace E] in
/-- Extension by zero of a test field on `Ω'` to `Ω ⊇ Ω'`. -/
theorem _root_.TestFunction.exists_extension_of_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h : Ω' ≤ Ω) (Φ' : 𝓓(Ω', F)) : ∃ Φ : 𝓓(Ω, F), ⇑Φ = ⇑Φ' :=
  ⟨⟨Φ', Φ'.contDiff, Φ'.hasCompactSupport, Φ'.tsupport_subset.trans h⟩, rfl⟩

/-- **Monotonicity of the total variation** in the open set. -/
theorem variation_mono (h : Ω' ≤ Ω) (f : E → ℝ) : variation Ω' f ≤ variation Ω f := by
  refine variation_le_iff.2 fun Φ' hΦ' ↦ ?_
  obtain ⟨Φ, hΦ⟩ := TestFunction.exists_extension_of_le h Φ'
  have := le_variation (f := f) Φ fun x ↦ by rw [hΦ]; exact hΦ' x
  simpa only [divCLM_congr hΦ.symm] using this

/-- Testing the variation on `Ω'` with a field on `Ω` supported in `Ω'`. -/
theorem integral_mul_divCLM_le_of_tsupport_subset {f : E → ℝ} (hf : variation Ω' f ≠ ∞)
    (Φ : 𝓓(Ω, E)) (h : tsupport Φ ⊆ Ω') {r : ℝ} (hr : 0 ≤ r) (hΦ : ∀ x, ‖Φ x‖ ≤ r) :
    ∫ x, f x * divCLM Φ x ≤ r * (variation Ω' f).toReal := by
  obtain ⟨Φ', hΦ'⟩ := TestFunction.exists_eq_of_tsupport_subset Φ h
  have := integral_mul_divCLM_le hf Φ' hr fun x ↦ by rw [hΦ']; exact hΦ x
  simpa only [divCLM_congr hΦ'] using this

end Mono

section Algebra

variable [BorelSpace E]

/-- The pairing `∫ f div Φ` is integrable for locally integrable `f`. -/
theorem integrable_mul_divCLM {f : E → ℝ} (hf : LocallyIntegrableOn f Ω) (Φ : 𝓓(Ω, E)) :
    Integrable (fun x ↦ f x * divCLM Φ x) := by
  simpa only [smul_eq_mul, mul_comm] using (divCLM Φ).integrable_smul hf

/-- **Triangle inequality** for the total variation. -/
theorem variation_add_le {f g : E → ℝ} (hf : LocallyIntegrableOn f Ω)
    (hg : LocallyIntegrableOn g Ω) : variation Ω (f + g) ≤ variation Ω f + variation Ω g := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  have : ∫ x, (f + g) x * divCLM Φ x =
      (∫ x, f x * divCLM Φ x) + ∫ x, g x * divCLM Φ x := by
    simp only [Pi.add_apply, add_mul]
    exact integral_add (integrable_mul_divCLM hf Φ) (integrable_mul_divCLM hg Φ)
  rw [this]
  exact (ENNReal.ofReal_add_le).trans (add_le_add (le_variation Φ hΦ) (le_variation Φ hΦ))

omit [BorelSpace E] in
/-- `V(-f) = V(f)`. -/
theorem variation_neg (f : E → ℝ) : variation Ω (-f) = variation Ω f := by
  have key (f : E → ℝ) : variation Ω (-f) ≤ variation Ω f := by
    refine variation_le_iff.2 fun Φ hΦ ↦ ?_
    have := le_variation (f := f) (-Φ) fun x ↦ by rw [neg_apply, norm_neg]; exact hΦ x
    simpa [map_neg, integral_neg] using this
  refine le_antisymm (key f) ?_
  simpa using key (-f)

omit [BorelSpace E] in
theorem variation_smul_le {c : ℝ} (hc : 0 ≤ c) (f : E → ℝ) :
    variation Ω (c • f) ≤ ENNReal.ofReal c * variation Ω f := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  have : ∫ x, (c • f) x * divCLM Φ x = c * ∫ x, f x * divCLM Φ x := by
    rw [← integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [this, ENNReal.ofReal_mul hc]
  exact mul_le_mul_right (le_variation Φ hΦ) _

omit [BorelSpace E] in
/-- `V(c f) = |c| V(f)`. -/
theorem variation_smul (c : ℝ) (f : E → ℝ) :
    variation Ω (c • f) = ENNReal.ofReal |c| * variation Ω f := by
  have key (c : ℝ) (hc : 0 ≤ c) (f : E → ℝ) :
      variation Ω (c • f) = ENNReal.ofReal c * variation Ω f := by
    refine le_antisymm (variation_smul_le hc f) ?_
    rcases hc.eq_or_lt with rfl | hc
    · simp
    have := variation_smul_le (Ω := Ω) (inv_nonneg.2 hc.le) (c • f)
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
    calc ENNReal.ofReal c * variation Ω f
        ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * variation Ω (c • f)) :=
          mul_le_mul_right this _
      _ = variation Ω (c • f) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne']; simp
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; exact key c hc f
  · rw [abs_of_nonpos hc, show c • f = (-c) • (-f) by simp, key _ (neg_nonneg.2 hc),
      variation_neg]

theorem MemBV.add {f g : E → ℝ} (hf : MemBV Ω f) (hg : MemBV Ω g) : MemBV Ω (f + g) :=
  ⟨hf.1.add hg.1, (variation_add_le hf.1.locallyIntegrableOn hg.1.locallyIntegrableOn).trans_lt
    (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

omit [BorelSpace E] in
theorem MemBV.smul {f : E → ℝ} (hf : MemBV Ω f) (c : ℝ) : MemBV Ω (c • f) :=
  ⟨hf.1.smul c, by rw [variation_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2⟩

omit [BorelSpace E] in
theorem MemBV.neg {f : E → ℝ} (hf : MemBV Ω f) : MemBV Ω (-f) :=
  ⟨hf.1.neg, by rw [variation_neg]; exact hf.2⟩

theorem MemBV.sub {f g : E → ℝ} (hf : MemBV Ω f) (hg : MemBV Ω g) : MemBV Ω (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

omit [BorelSpace E] in
/-- The zero function is of bounded variation. -/
theorem memBV_zero : MemBV Ω (0 : E → ℝ) :=
  ⟨integrableOn_zero, by simp [variation]⟩

/-- Finite linear combinations of `BV` functions are `BV`. -/
theorem memBV_finsetSum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, MemBV Ω (f i)) : MemBV Ω (∑ i ∈ s, c i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memBV_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hf a (Finset.mem_insert_self a s)).smul _).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Algebra

end BV
