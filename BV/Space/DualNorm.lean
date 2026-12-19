/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Basic.Density
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The `L¹` norm as a supremum over test functions

If `g` is integrable on an open set `U`, then
`∫_U |g| = sup { ∫ g ψ : ψ ∈ 𝓓(U, ℝ), |ψ| ≤ 1 }`. We prove the nontrivial inequality: if
`∫ g ψ ≤ C` for all such `ψ`, then `∫_U |g| ≤ C`.

## Main results

* `TestFunction.exists_testFunction_abs_sub_lt`: a continuous compactly supported `G` with
  `tsupport G ⊆ U` is uniformly approximated by test functions on `U`.
* `TestFunction.exists_integral_mul_ge`: for `ε > 0` there is `ψ ∈ 𝓓(U, ℝ)`, `|ψ| ≤ 1`, with
  `∫_U |g| ≤ ∫ g ψ + ε`.
* `TestFunction.integral_norm_le_of_forall_integral_mul_le`: the duality statement above.
-/

open MeasureTheory TopologicalSpace Set Function Filter
open scoped Distributions ENNReal ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] {U : Opens E}

namespace TestFunction

open BV

omit [MeasureSpace E] [BorelSpace E] in
/-- A continuous compactly supported function with `tsupport G ⊆ U` is uniformly approximated by
test functions on `U`. -/
theorem exists_testFunction_abs_sub_lt {G : E → ℝ} (hc : Continuous G) (hs : HasCompactSupport G)
    (hU : tsupport G ⊆ U) {δ : ℝ} (hδ : 0 < δ) : ∃ ψ : 𝓓(U, ℝ), ∀ x, |ψ x - G x| < δ := by
  obtain ⟨g, hg, hd, hsupp⟩ := hc.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ ↦ δ)
    continuous_const fun _ ↦ hδ
  refine ⟨⟨g, hg, hs.mono hsupp, (closure_mono hsupp).trans hU⟩,
    fun x ↦ ?_⟩
  have := hd x
  rw [Real.dist_eq] at this
  exact this

/-- For `ε > 0` there is a test function `ψ` with `|ψ| ≤ 1` and `∫_U |g| ≤ ∫ g ψ + ε`. -/
theorem exists_integral_mul_ge {g : E → ℝ} (hgm : Measurable g) (hg : IntegrableOn g U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(U, ℝ), (∀ x, |ψ x| ≤ 1) ∧ ∫ x in U, |g x| ≤ (∫ x, g x * ψ x) + ε := by
  classical
  set s : E → ℝ := fun x ↦ if 0 < g x then 1 else if g x < 0 then -1 else 0 with hs
  have hsm : Measurable s :=
    Measurable.ite (measurableSet_lt measurable_const hgm)
      measurable_const (Measurable.ite (measurableSet_lt hgm measurable_const)
        measurable_const measurable_const)
  have hsb : ∀ x, |s x| ≤ 1 := fun x ↦ by
    simp only [hs]; split_ifs <;> simp
  have hgs : ∀ x, g x * s x = |g x| := fun x ↦ by
    simp only [hs]
    split_ifs with h1 h2
    · simp [abs_of_pos h1]
    · simp [abs_of_neg h2]
    · have : g x = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      simp [this]
  -- the weighted measure
  set ν : Measure E := (volume.restrict (U : Set E)).withDensity (fun x ↦ ENNReal.ofReal |g x|)
    with hν
  have hνuniv : ν univ < ⊤ := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hg.abs.lintegral_lt_top
  have : IsFiniteMeasure ν := ⟨hνuniv⟩
  have hνU : ν (U : Set E)ᶜ = 0 := by
    rw [hν, withDensity_apply _ U.isOpen.isClosed_compl.measurableSet,
      Measure.restrict_restrict U.isOpen.isClosed_compl.measurableSet]
    simp
  -- conversion of the weighted error into a set integral
  have hconv : ∀ φ : E → ℝ, Measurable φ →
      ∫⁻ x, ‖s x - φ x‖ₑ ∂ν = ∫⁻ x in U, ENNReal.ofReal (|g x| * |s x - φ x|) := by
    intro φ hφ
    have hw : Measurable fun x ↦ ENNReal.ofReal |g x| :=
      (continuous_abs.measurable.comp hgm).ennreal_ofReal
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hw (g := fun x ↦ ‖s x - φ x‖ₑ)
      (hsm.sub hφ).eNorm]
    refine lintegral_congr fun x ↦ ?_
    simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  -- the error splitting
  set ε' := ε / 4 with hε'
  have hε'pos : 0 < ε' := by positivity
  -- continuous approximation of `s` in `L¹(ν)`
  have hmem : MemLp s 1 ν :=
    MemLp.of_bound hsm.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa using hsb x)
  obtain ⟨h, hhs, hhn, hhc, -⟩ := hmem.exists_hasCompactSupport_eLpNorm_sub_le
    (p := 1) ENNReal.one_ne_top (ε := ENNReal.ofReal ε') (by simpa using hε'pos)
  rw [eLpNorm_one_eq_lintegral_eNorm (hsm.sub hhc.measurable).aestronglyMeasurable] at hhn
  -- clamp
  set h₁ : E → ℝ := fun x ↦ max (-1) (min 1 (h x)) with hh₁
  have hh₁c : Continuous h₁ := continuous_const.max (continuous_const.min hhc)
  have hh₁s : HasCompactSupport h₁ := hhs.comp_left (g := fun t : ℝ ↦ max (-1) (min 1 t))
    (by simp)
  have hh₁b : ∀ x, |h₁ x| ≤ 1 := fun x ↦ by
    simp only [hh₁, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hh₁le : ∀ x, |s x - h₁ x| ≤ |s x - h x| := fun x ↦ by
    obtain ⟨h1, h2⟩ := abs_le.1 (hsb x)
    by_cases ht1 : h x ≤ -1
    · have : h₁ x = -1 := by
        simp only [hh₁]; rw [min_eq_right (by linarith), max_eq_left ht1]
      rw [this, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    by_cases ht2 : 1 ≤ h x
    · have : h₁ x = 1 := by
        simp only [hh₁]; rw [min_eq_left ht2, max_eq_right (by norm_num)]
      rw [this, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have : h₁ x = h x := by
        simp only [hh₁]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [this]
  -- a compact set carrying most of the mass
  have hνU' : ν (U : Set E) = ν univ := by
    rw [← measure_add_measure_compl U.isOpen.measurableSet, hνU, add_zero]
  obtain ⟨K, hKU, hKc, hKν⟩ := U.isOpen.measurableSet.exists_isCompact_lt_add (μ := ν)
    (by rw [hνU']; exact hνuniv.ne) (ε := ENNReal.ofReal ε') (by simpa using hε'pos)
  have hKcompl : ν Kᶜ ≤ ENNReal.ofReal ε' := by
    rw [measure_compl hKc.measurableSet (measure_ne_top _ _), tsub_le_iff_left, ← hνU']
    exact hKν.le
  obtain ⟨χ, hχ, hχK, hχs⟩ := exists_cutoff (Ω := U) hKc U.isOpen hKU le_rfl
  set ψ₀ : E → ℝ := ⇑χ * h₁ with hψ₀
  have hψ₀c : Continuous ψ₀ := χ.continuous.mul hh₁c
  have hψ₀s : HasCompactSupport ψ₀ := HasCompactSupport.mul_right (f' := h₁) χ.hasCompactSupport
  have hψ₀t : tsupport ψ₀ ⊆ U := tsupport_mul_subset_left.trans hχs
  have hψ₀b : ∀ x, |ψ₀ x| ≤ 1 := fun x ↦ by
    simp only [hψ₀, Pi.mul_apply, abs_mul]
    rw [abs_of_nonneg (hχ x).1]
    calc χ x * |h₁ x| ≤ 1 * 1 := mul_le_mul (hχ x).2 (hh₁b x) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hErr₀ : ∫⁻ x, ‖s x - ψ₀ x‖ₑ ∂ν ≤ ENNReal.ofReal ε' + 2 * ENNReal.ofReal ε' := by
    calc ∫⁻ x, ‖s x - ψ₀ x‖ₑ ∂ν
        ≤ ∫⁻ x, (‖s x - h x‖ₑ + Kᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) x) ∂ν := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ K
          · have : ψ₀ x = h₁ x := by simp [hψ₀, hχK x hx]
            rw [this, Set.indicator_of_notMem (notMem_compl_iff.2 hx), add_zero]
            simp only [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (hh₁le x)
          · rw [Set.indicator_of_mem (mem_compl hx)]
            refine le_add_left ?_
            rw [Real.eNorm_eq_ofReal_abs]
            have h2 : ENNReal.ofReal 2 = 2 := by simp
            refine (ENNReal.ofReal_le_ofReal ?_).trans h2.le
            calc |s x - ψ₀ x| ≤ |s x| + |ψ₀ x| := abs_sub _ _
              _ ≤ 2 := by linarith [hsb x, hψ₀b x]
      _ = ∫⁻ x, ‖s x - h x‖ₑ ∂ν + 2 * ν Kᶜ := by
          rw [lintegral_add_right _ (measurable_const.indicator hKc.measurableSet.compl),
            lintegral_indicator_const hKc.measurableSet.compl]
      _ ≤ ENNReal.ofReal ε' + 2 * ENNReal.ofReal ε' :=
          add_le_add hhn (mul_le_mul_right hKcompl 2)
  -- smoothing
  set m := (ν univ).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  set δ := ε' / (2 * m + 2) with hδdef
  have hδ : 0 < δ := div_pos hε'pos (by linarith)
  obtain ⟨ψ, hψ⟩ := exists_testFunction_abs_sub_lt hψ₀c hψ₀s hψ₀t hδ
  set ψ' : 𝓓(U, ℝ) := (1 + δ)⁻¹ • ψ with hψ'
  have hψ'x : ∀ x, ψ' x = (1 + δ)⁻¹ * ψ x := fun x ↦ by simp [hψ']
  have hψb : ∀ x, |ψ x| ≤ 1 + δ := fun x ↦ by
    have := hψ x
    have h2 : |ψ x| ≤ |ψ x - ψ₀ x| + |ψ₀ x| := by
      simpa using abs_add_le (ψ x - ψ₀ x) (ψ₀ x)
    linarith [hψ₀b x]
  have hψ'b : ∀ x, |ψ' x| ≤ 1 := fun x ↦ by
    rw [hψ'x, abs_mul, abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < 1 + δ))]
    rw [inv_mul_le_iff₀ (by linarith)]
    simpa using hψb x
  have hψ'd : ∀ x, |ψ' x - ψ₀ x| ≤ 2 * δ := fun x ↦ by
    have h1 : |ψ' x - ψ x| ≤ δ := by
      have : ψ' x - ψ x = -(δ / (1 + δ)) * ψ x := by
        rw [hψ'x]; field_simp; ring
      rw [this, abs_mul, abs_neg, abs_of_pos (div_pos hδ (by linarith))]
      calc δ / (1 + δ) * |ψ x| ≤ δ / (1 + δ) * (1 + δ) :=
            mul_le_mul_of_nonneg_left (hψb x) (div_pos hδ (by linarith)).le
        _ = δ := by field_simp
    have h2 : |ψ' x - ψ₀ x| ≤ |ψ' x - ψ x| + |ψ x - ψ₀ x| := by
      simpa using abs_add_le (ψ' x - ψ x) (ψ x - ψ₀ x)
    linarith [hψ x]
  have hErr : ∫⁻ x, ‖s x - ψ' x‖ₑ ∂ν ≤ ENNReal.ofReal ε := by
    calc ∫⁻ x, ‖s x - ψ' x‖ₑ ∂ν
        ≤ ∫⁻ x, (‖s x - ψ₀ x‖ₑ + ENNReal.ofReal (2 * δ)) ∂ν := by
          refine lintegral_mono fun x ↦ ?_
          simp only [Real.eNorm_eq_ofReal_abs]
          refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
          have := abs_sub_le (s x) (ψ₀ x) (ψ' x)
          rw [abs_sub_comm (ψ₀ x)] at this
          linarith [hψ'd x]
      _ = ∫⁻ x, ‖s x - ψ₀ x‖ₑ ∂ν + ENNReal.ofReal (2 * δ) * ν univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ ≤ (ENNReal.ofReal ε' + 2 * ENNReal.ofReal ε') + ENNReal.ofReal ε' := by
          refine add_le_add hErr₀ ?_
          rw [← ENNReal.ofReal_toReal hνuniv.ne, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hδdef, ← hm]
          have e : 2 * (ε' / (2 * m + 2)) * m = ε' * (2 * m) / (2 * m + 2) := by
            field_simp
          rw [e, div_le_iff₀ (by linarith)]
          nlinarith
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add hε'pos.le (by positivity),
            ← ENNReal.ofReal_add (by positivity) hε'pos.le]
          congr 1
          rw [hε']; ring
  -- conclusion
  refine ⟨ψ', hψ'b, ?_⟩
  have hbd : ∀ x, ‖ψ' x‖ ≤ 1 := fun x ↦ by simpa using hψ'b x
  have hψ'm : Measurable ψ' := ψ'.continuous.measurable
  have hI1 : Integrable (fun x ↦ g x * ψ' x) (volume.restrict (U : Set E)) := by
    have := hg.bdd_mul ψ'.continuous.aestronglyMeasurable
      (Eventually.of_forall hbd)
    exact this.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hI2 : Integrable (fun x ↦ |g x| * |s x - ψ' x|) (volume.restrict (U : Set E)) := by
    have := hg.abs.bdd_mul (c := 2)
      ((hsm.sub hψ'm).norm.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_norm, Real.norm_eq_abs]
        change |s x - ψ' x| ≤ 2
        linarith [abs_sub (s x) (ψ' x), hsb x, hψ'b x])
    exact this.congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
  have hz : ∀ x ∉ (U : Set E), g x * ψ' x = 0 := fun x hx ↦ by
    rw [show ψ' x = 0 from ψ'.zero_on_compl hx, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hI0 : Integrable (fun x ↦ |g x|) (volume.restrict (U : Set E)) := hg.abs
  have h1 : (∫ x in U, |g x|) - ∫ x in U, g x * ψ' x ≤ ∫ x in U, |g x| * |s x - ψ' x| := by
    rw [← integral_sub hI0 hI1]
    refine integral_mono (hI0.sub hI1) hI2 fun x ↦ ?_
    calc |g x| - g x * ψ' x = g x * (s x - ψ' x) := by rw [mul_sub, hgs x]
      _ ≤ |g x * (s x - ψ' x)| := le_abs_self _
      _ = |g x| * |s x - ψ' x| := abs_mul _ _
  have h2 : ∫ x in U, |g x| * |s x - ψ' x| ≤ ε := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ by positivity)
      hI2.aestronglyMeasurable, ← hconv ψ' hψ'm]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hErr
  linarith

/-- **Duality for the `L¹` norm.** If `g` is integrable on `U` and `∫ g ψ ≤ C` for every test
function `ψ ∈ 𝓓(U, ℝ)` with `|ψ| ≤ 1`, then `∫_U |g| ≤ C`. -/
theorem integral_norm_le_of_forall_integral_mul_le {g : E → ℝ} (hg : IntegrableOn g U) {C : ℝ}
    (h : ∀ ψ : 𝓓(U, ℝ), (∀ x, |ψ x| ≤ 1) → ∫ x, g x * ψ x ≤ C) : ∫ x in U, |g x| ≤ C := by
  have hae : g =ᵐ[volume.restrict (U : Set E)] hg.1.mk g := hg.1.ae_eq_mk
  have hgm : Measurable (hg.1.mk g) := hg.1.stronglyMeasurable_mk.measurable
  have hg' : IntegrableOn (hg.1.mk g) U := hg.congr_fun_ae hae
  have e : ∫ x in U, |g x| = ∫ x in U, |hg.1.mk g x| :=
    integral_congr_ae (hae.mono fun x hx ↦ by simp [hx])
  rw [e]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ψ, hψ, hle⟩ := exists_integral_mul_ge hgm hg' hε
  have := h ψ hψ
  rw [integral_mul_testFunction_congr_ae hae ψ] at this
  linarith

end TestFunction

