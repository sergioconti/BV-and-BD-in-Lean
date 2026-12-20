/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Basic.DerivMeasure
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Density of test functions in `C_c(Ω)` and uniqueness of representing measures

We show that smooth test functions on an open set `Ω` of a finite-dimensional real normed space
are uniformly dense in `C_c(Ω, ℝ)`. Consequently, finite regular measures on `Ω` are determined
by their integrals against test functions, and the measures representing the derivative of a BV
function (`MemBV.exists_measures`) are unique as a signed measure.

## Main declarations

* `TestFunction.exists_cutoff`: smooth cutoff functions with support in `Ω`.
* `TestFunction.exists_abs_sub_lt`: for `g ∈ C_c(Ω)` and `ε > 0` there is `φ ∈ 𝓓(Ω)` with
  `|φ - g| < ε` on `Ω`.
* `Measure.add_eq_add_of_integral_testFunction_eq`: if
  `∫ φ dμ - ∫ φ dν = ∫ φ dμ' - ∫ φ dν'` for all test functions, then `μ + ν' = μ' + ν`.
* `Measure.ext_of_integral_contDiff_eq`: locally finite measures on `E` are determined by their
  integrals of smooth functions with compact support.
-/

open MeasureTheory TopologicalSpace Set Function
open scoped Distributions CompactlySupported ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

namespace TestFunction

open BV

/-- **Smooth cutoff.** If `K` is compact, `U` is open and `K ⊆ U ⊆ Ω`, there is a test function
`χ` with `0 ≤ χ ≤ 1`, `χ = 1` on `K`, and `tsupport χ ⊆ U`. -/
theorem exists_cutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUΩ : U ⊆ Ω) :
    ∃ χ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ K, χ x = 1) ∧ tsupport χ ⊆ U := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hK.isClosed hKK'
  have hχt : tsupport χ ⊆ K' := by
    rw [tsupport, hχs]
    exact closure_minimal interior_subset hK'.isClosed
  exact ⟨⟨χ, hχ, hK'.of_isClosed_subset (isClosed_tsupport χ) hχt, hχt.trans (hK'U.trans hUΩ)⟩,
    fun x ↦ hχr (mem_range_self x), fun x hx ↦ (hχ1 x).1 hx, hχt.trans hK'U⟩

/-- **Density of test functions** in `C_c(Ω, ℝ)` for the uniform norm. -/
theorem exists_abs_sub_lt (g : C_c(Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(Ω, ℝ), ∀ x : Ω, |φ x - g x| < ε := by
  -- extend `g` by zero to `E`
  set G : E → ℝ := Subtype.val.extend g 0 with hG_def
  have hGc : Continuous G :=
    HasCompactSupport.continuous_extend_zero Ω.isOpen g.continuous g.hasCompactSupport
  have hGs : HasCompactSupport G := g.hasCompactSupport.extend_zero continuous_subtype_val
  have hGΩ : tsupport G ⊆ Ω :=
    (g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)
  have hG (x : Ω) : G x = g x := Subtype.val_injective.extend_apply g 0 x
  -- a smooth uniform approximation of `G`, without support control
  obtain ⟨h, hh, hhG⟩ := (hGs.uniformContinuous_of_continuous hGc).exists_contDiff_dist_le hε
  -- a smooth cutoff, equal to one on `tsupport G`, with compact support in `Ω`
  obtain ⟨χ, hχr, hχ1, -⟩ := exists_cutoff hGs.isCompact Ω.isOpen hGΩ le_rfl
  let φ : 𝓓(Ω, ℝ) :=
    ⟨χ * h, χ.contDiff.mul hh, HasCompactSupport.mul_right (f' := h) χ.hasCompactSupport,
      tsupport_mul_subset_left.trans χ.tsupport_subset⟩
  refine ⟨φ, fun x ↦ ?_⟩
  change |χ x * h x - g x| < ε
  rw [← hG]
  have hdist := hhG x
  rw [Real.dist_eq] at hdist
  by_cases hx : (x : E) ∈ tsupport G
  · rwa [hχ1 x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, sub_zero] at hdist ⊢
    have hχx : |χ x| ≤ 1 := by
      rw [abs_of_nonneg (hχr x).1]
      exact (hχr x).2
    calc |χ x * h x| = |χ x| * |h x| := abs_mul _ _
      _ ≤ 1 * |h x| := mul_le_mul_of_nonneg_right hχx (abs_nonneg _)
      _ < ε := by rwa [one_mul]

end TestFunction

namespace MeasureTheory

open BV

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Integrals of compactly supported continuous functions against a finite measure depend
continuously on the function in the uniform norm. -/
theorem abs_integral_sub_integral_le (μ : Measure X) [IsFiniteMeasure μ] (g₁ g₂ : C_c(X, ℝ))
    {ε : ℝ} (h : ∀ x, |g₁ x - g₂ x| ≤ ε) :
    |∫ x, g₁ x ∂μ - ∫ x, g₂ x ∂μ| ≤ ε * μ.real univ := by
  have hi (g : C_c(X, ℝ)) : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  rw [← integral_sub (hi g₁) (hi g₂), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (f := fun x ↦ g₁ x - g₂ x)
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact h x)

end MeasureTheory

namespace BV

open TestFunction

variable [MeasurableSpace E] [BorelSpace E]

/-- **Uniqueness**: finite measures on `Ω` are determined by integrals against test
functions, in the signed form: if `∫ φ dμ - ∫ φ dν = ∫ φ dμ' - ∫ φ dν'` for every test
function `φ`, then `μ + ν' = μ' + ν`. -/
theorem _root_.MeasureTheory.Measure.add_eq_add_of_integral_testFunction_eq
    {μ ν μ' ν' : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ']
    [IsFiniteMeasure ν']
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, φ x ∂μ - ∫ x, φ x ∂ν = ∫ x, φ x ∂μ' - ∫ x, φ x ∂ν') :
    μ + ν' = μ' + ν := by
  have hi (g : C_c(Ω, ℝ)) (m : Measure Ω) [IsFiniteMeasure m] : Integrable g m :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  rw [integral_add_measure (hi g μ) (hi g ν'), integral_add_measure (hi g μ') (hi g ν)]
  -- `F g = 0`, where `F` is the difference of the two sides
  set M := μ.real univ + ν.real univ + μ'.real univ + ν'.real univ
  suffices H : ∀ ε > 0, |(∫ x, g x ∂μ - ∫ x, g x ∂ν) - (∫ x, g x ∂μ' - ∫ x, g x ∂ν')| ≤ ε * M by
    have hM : 0 ≤ M := by positivity
    have : (∫ x, g x ∂μ - ∫ x, g x ∂ν) - (∫ x, g x ∂μ' - ∫ x, g x ∂ν') = 0 := by
      refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
      have := H (δ / (M + 1)) (div_pos hδ (by linarith))
      calc _ ≤ δ / (M + 1) * M := this
        _ ≤ δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        _ = 0 + δ := (zero_add δ).symm
    linarith
  intro ε hε
  obtain ⟨φ, hφ⟩ := exists_abs_sub_lt g hε
  have hφ' : ∀ x, |g x - toCc φ x| ≤ ε := fun x ↦ by
    rw [toCc_apply, abs_sub_comm]
    exact (hφ x).le
  have h1 := abs_integral_sub_integral_le μ g (toCc φ) hφ'
  have h2 := abs_integral_sub_integral_le ν g (toCc φ) hφ'
  have h3 := abs_integral_sub_integral_le μ' g (toCc φ) hφ'
  have h4 := abs_integral_sub_integral_le ν' g (toCc φ) hφ'
  have hφ0 := h φ
  simp only [toCc_apply] at h1 h2 h3 h4
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith [h1, h2, h3, h4]

/-- **Uniqueness**: locally finite measures on `E` are determined by their integrals of smooth
functions with compact support. -/
theorem _root_.MeasureTheory.Measure.ext_of_integral_contDiff_eq {μ ν : Measure E}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) :
    μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun G ↦ ?_
  have hGc := G.continuous
  have hGs := G.hasCompactSupport
  -- a smooth cutoff `χ = 1` on `tsupport G`, supported in a fixed compact `K`
  obtain ⟨K', hK', hKK', -⟩ := exists_compact_between hGs.isCompact isOpen_univ (subset_univ _)
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hGs.isCompact.isClosed hKK'
  have hχt : tsupport χ ⊆ K' := by
    rw [tsupport, hχs]
    exact closure_minimal interior_subset hK'.isClosed
  have hχc : HasCompactSupport χ := hK'.of_isClosed_subset (isClosed_tsupport χ) hχt
  have hμK : μ K' < ⊤ := hK'.measure_lt_top
  have hνK : ν K' < ⊤ := hK'.measure_lt_top
  have hGi : ∀ m : Measure E, IsLocallyFiniteMeasure m → Integrable G m := fun m _ ↦
    hGc.integrable_of_hasCompactSupport hGs
  -- the error bound for `φ = χ h`, `|h - G| < ε`
  have key : ∀ ε > 0, |∫ x, G x ∂μ - ∫ x, G x ∂ν| ≤ ε * ((μ K').toReal + (ν K').toReal) := by
    intro ε hε
    obtain ⟨g, hg, hgG⟩ := (hGs.uniformContinuous_of_continuous hGc).exists_contDiff_dist_le hε
    set φ : E → ℝ := fun x ↦ χ x * g x
    have hφ : ContDiff ℝ ∞ φ := hχ.mul hg
    have hφs : HasCompactSupport φ := HasCompactSupport.mul_right hχc
    have hb : ∀ x, |φ x - G x| ≤ K'.indicator (fun _ ↦ ε) x := by
      intro x
      have hdist := hgG x
      rw [Real.dist_eq] at hdist
      by_cases hx : x ∈ tsupport (G : E → ℝ)
      · rw [indicator_of_mem (hKK'.trans interior_subset hx)]
        simp only [φ]
        rw [hχ1 x |>.1 hx, one_mul]; exact hdist.le
      · rw [image_eq_zero_of_notMem_tsupport hx, sub_zero] at hdist ⊢
        by_cases hxK : x ∈ K'
        · rw [indicator_of_mem hxK]
          have hχx : |χ x| ≤ 1 := by
            have := hχr (mem_range_self x)
            rw [abs_of_nonneg this.1]
            exact this.2
          calc |χ x * g x| = |χ x| * |g x| := abs_mul _ _
            _ ≤ 1 * |g x| := mul_le_mul_of_nonneg_right hχx (abs_nonneg _)
            _ ≤ ε := by rw [one_mul]; exact hdist.le
        · have : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hxK (hχt
            (tsupport_mul_subset_left h)))
          rw [indicator_of_notMem hxK, this, abs_zero]
    have hest : ∀ m : Measure E, IsLocallyFiniteMeasure m → m K' < ⊤ →
        |∫ x, φ x ∂m - ∫ x, G x ∂m| ≤ ε * (m K').toReal := fun m _ hm ↦ by
      rw [← integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφs) (hGi m ‹_›)]
      calc |∫ x, (φ x - G x) ∂m| ≤ ∫ x, |φ x - G x| ∂m := abs_integral_le_integral_abs
        _ ≤ ∫ x, K'.indicator (fun _ ↦ ε) x ∂m := by
          refine integral_mono ((hφ.continuous.integrable_of_hasCompactSupport hφs).sub
            (hGi m ‹_›)).abs ?_ hb
          exact (integrableOn_const (μ := m) (C := ε) hm.ne).integrable_indicator
            hK'.measurableSet
        _ = ε * (m K').toReal := by
          rw [integral_indicator hK'.measurableSet, setIntegral_const, smul_eq_mul, mul_comm,
            measureReal_def]
    have h1 := hest μ ‹_› hμK
    have h2 := hest ν ‹_› hνK
    rw [h φ hφ hφs] at h1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1, h2]
  have hM : 0 ≤ (μ K').toReal + (ν K').toReal := by positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun δ hδ ↦ ?_))
  have := key (δ / ((μ K').toReal + (ν K').toReal + 1)) (by positivity)
  calc _ ≤ _ := this
    _ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    _ = 0 + δ := (zero_add δ).symm

end BV
