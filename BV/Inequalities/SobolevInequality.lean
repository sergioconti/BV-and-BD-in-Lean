/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Approx.StrictApprox
import BV.Decomposition.DerivSubTestFunction
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# The Sobolev inequality for `BV` functions with compact support

For `n = dim E ≥ 2` and `p = n/(n-1)`, every `f ∈ BV(E)` with compact support satisfies
`‖f‖_{L^p} ≤ C |Df|(E)`. The proof mollifies `f`, applies Mathlib's Gagliardo–Nirenberg–Sobolev
inequality to the smooth compactly supported mollifications, and passes to the limit by Fatou.

## Main declarations

* `lintegral_enorm_fderiv_le_variation`: `∫ ‖∇u‖ ≤ V(u, E)` for smooth compactly supported `u`.
* `MemBV.eLpNorm_le_of_hasCompactSupport`: the Sobolev inequality for `BV`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal Convolution
open TestFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

theorem lineDerivMeasure_zero_fun (Ω : Opens E) (v : E) :
    lineDerivMeasure Ω (0 : E → ℝ) v = 0 := by
  obtain ⟨θ⟩ : Nonempty (𝓓(Ω, ℝ)) := ⟨0⟩
  have h := (TestFunction.isW11 θ).memBV.lineDerivMeasure_sub (TestFunction.isW11 θ).memBV v
  simpa using h

theorem derivDensity_zero (Ω : Opens E) :
    ∀ᵐ x ∂(Opens.leb Ω), derivDensity Ω (0 : E → ℝ) x = 0 := by
  have : ∀ i, lineDerivDensity Ω (0 : E → ℝ) (Module.finBasis ℝ E i) =ᵐ[Opens.leb Ω] 0 := by
    intro i
    simp only [lineDerivDensity, lineDerivMeasure_zero_fun]
    filter_upwards with x
    simp [SignedMeasure.rnDeriv_def, SignedMeasure.toJordanDecomposition_zero]
  filter_upwards [ae_all_iff.2 this] with x hx
  simp [derivDensity, hx]

/-- For a smooth compactly supported `u`, `∫ ‖∇u‖ ≤ V(u, E)`. -/
theorem lintegral_enorm_fderiv_le_variation {u : E → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u) :
    ∫⁻ x, ‖fderiv ℝ u x‖ₑ ≤ variation (⊤ : Opens E) u := by
  let θ : 𝓓((⊤ : Opens E), ℝ) := ⟨u, hu, hc, subset_univ _⟩
  have hθ := (TestFunction.isW11 θ).memBV
  have h0 : MemBV (⊤ : Opens E) (0 : E → ℝ) := by simpa using hθ.sub hθ
  have h := h0.variation_sub_testFunction_eq θ (le_refl _)
  rw [zero_sub, variation_neg] at h
  change variation ⊤ (⇑θ) = _ at h
  change _ ≤ variation ⊤ (⇑θ)
  rw [h]
  refine le_trans (le_of_eq ?_) le_self_add
  have e1 : ∫⁻ x in Subtype.val ⁻¹' ((⊤ : Opens E) : Set E),
      ‖derivDensity ⊤ (0 : E → ℝ) x - fderiv ℝ θ x‖ₑ ∂(Opens.leb ⊤) =
      ∫⁻ x : (⊤ : Opens E), ‖fderiv ℝ (⇑θ) x‖ₑ ∂(Opens.leb ⊤) := by
    simp only [Opens.coe_top, preimage_univ, Measure.restrict_univ]
    refine lintegral_congr_ae ((derivDensity_zero ⊤).mono fun x hx ↦ ?_)
    simp only [hx, zero_sub, eNorm_neg]
  rw [e1]
  have := lintegral_subtype_comap (μ := (volume : Measure E)) (s := ((⊤ : Opens E) : Set E))
    (by simp) (fun x ↦ ‖fderiv ℝ (⇑θ) x‖ₑ)
  simp only [Opens.coe_top, Measure.restrict_univ] at this
  exact this.symm

/-- **Sobolev inequality for `BV`.** Let `n = dim E ≥ 2`, `p = n/(n-1)`. A function `f ∈ BV(E)`
with compact support satisfies `‖f‖_{L^p} ≤ C |Df|(E)`. -/
theorem MemBV.eLpNorm_le_of_hasCompactSupport {f : E → ℝ} (hf : MemBV (⊤ : Opens E) f)
    (hc : HasCompactSupport f) {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    eLpNorm f p volume ≤
      eLpNormLESNormFDerivOneConst (volume : Measure E) p * variation (⊤ : Opens E) f := by
  have hf1 : Integrable f := by simpa using hf.1
  have hpos (k : ℕ) : 0 < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
  let ρ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / ((k + 1 : ℕ) : ℝ) / 2, 1 / ((k + 1 : ℕ) : ℝ), by have := hpos k; positivity,
      by have := hpos k; linarith⟩
  have hρ : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := ρ) (l := atTop) (K := 2) hρ (Eventually.of_forall fun k ↦ by
      change 1 / ((k + 1 : ℕ) : ℝ) ≤ 2 * (1 / ((k + 1 : ℕ) : ℝ) / 2)
      linarith) hf1.locallyIntegrable
  have hsm (k : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifyFun (ρ k) volume f) :=
    contDiff_mollifyFun (ρ k) hf1
  have hsc (k : ℕ) : HasCompactSupport (mollifyFun (ρ k) volume f) :=
    (ρ k).hasCompactSupport_normed.convolution _ hc
  have hk (k : ℕ) : eLpNorm (mollifyFun (ρ k) volume f) p volume ≤
      eLpNormLESNormFDerivOneConst (volume : Measure E) p * variation (⊤ : Opens E) f := by
    refine (eLpNorm_le_eLpNorm_fderiv_one volume ((hsm k).of_le (by simp)) (hsc k) hp).trans ?_
    gcongr
    rw [eLpNorm_one_eq_lintegral_eNorm ((hsm k).continuous_fderiv (by simp)).aestronglyMeasurable]
    refine (lintegral_enorm_fderiv_le_variation (hsm k) (hsc k)).trans ?_
    have := variation_mollifyFun_le (Ω := (⊤ : Opens E)) (Ω' := ⊤) hf.1 (ρ k)
      (fun x _ ↦ by simp)
    simpa using this
  refine (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun k ↦ (hsm k).continuous.aestronglyMeasurable) f hf1.aestronglyMeasurable hae).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall hk)

end BV
