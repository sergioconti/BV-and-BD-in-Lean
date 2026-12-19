/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Inequalities.SobolevInequality
import BV.Inequalities.Poincare

/-!
# Interior Sobolev–Poincaré inequality for `BV`

## Main declarations

* `MemBV.mul_testFunction`: the product of a `BV` function with a cutoff `χ ∈ 𝓓(Ω)`, `0 ≤ χ ≤ 1`,
  is a `BV` function on the whole space with
  `V(χ g, E) ≤ V(g, Ω) + ∫ |g| |∇χ|`.
* `exists_eLpNorm_sub_setAverage_le`: `‖f - f_{B_{2r}}‖_{L^p(B_r)} ≤ C |Df|(B_{2r})`, `p = n/(n-1)`,
  with `C` independent of `f`, `r` and the ball.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
theorem integrable_mul_of_tsupport_subset {g : E → ℝ} (hg : IntegrableOn g Ω) {ψ : E → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    Integrable (fun x ↦ g x * ψ x) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ
  have h1 : IntegrableOn (fun x ↦ g x * ψ x) Ω :=
    hg.mul_bdd hψ.aestronglyMeasurable.restrict (ae_of_all _ hC)
  refine (integrableOn_iff_integrable_of_support_subset (s := (Ω : Set E)) ?_).1 h1
  intro x hx
  exact hs (subset_tsupport _ (right_ne_zero_of_mul hx))

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
theorem tsupport_fderiv_subset_testFunction (χ : 𝓓(Ω, ℝ)) :
    tsupport (fderiv ℝ χ) ⊆ Ω := (tsupport_fderiv_subset ℝ).trans χ.tsupport_subset

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- **Product with a cutoff.** -/
theorem MemBV.mul_testFunction {g : E → ℝ} (hg : MemBV Ω g) (χ : 𝓓(Ω, ℝ))
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) :
    MemBV (⊤ : Opens E) (fun x ↦ χ x * g x) ∧
    variation (⊤ : Opens E) (fun x ↦ χ x * g x) ≤
      variation Ω g + ENNReal.ofReal (∫ x, |g x| * ‖fderiv ℝ χ x‖) := by
  have hχ' : Continuous (fderiv ℝ χ) := χ.contDiff.continuous_fderiv (by simp)
  have hχ'c : HasCompactSupport (fderiv ℝ χ) := χ.hasCompactSupport.fderiv ℝ
  have hint : Integrable (fun x ↦ |g x| * ‖fderiv ℝ χ x‖) := by
    refine integrable_mul_of_tsupport_subset hg.1.abs hχ'.norm hχ'c.norm ?_
    have : Function.support (fun x ↦ ‖fderiv ℝ χ x‖) = Function.support (fderiv ℝ χ) := by
      ext x; simp [Function.mem_support]
    rw [tsupport, this]
    exact tsupport_fderiv_subset_testFunction χ
  have hbound : variation (⊤ : Opens E) (fun x ↦ χ x * g x) ≤
      variation Ω g + ENNReal.ofReal (∫ x, |g x| * ‖fderiv ℝ χ x‖) := by
    refine variation_le_iff.2 fun Φ hΦ ↦ ?_
    set Ψ : 𝓓((⊤ : Opens E), E) := smulSmooth (⇑χ) χ.contDiff Φ with hΨ
    have hΨn : ∀ x, ‖Ψ x‖ ≤ 1 := fun x ↦ by
      rw [hΨ, smulSmooth_apply, norm_smul, Real.norm_of_nonneg (hχ x).1]
      calc χ x * ‖Φ x‖ ≤ 1 * 1 := mul_le_mul (hχ x).2 (hΦ x) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hΨs : tsupport Ψ ⊆ Ω := by
      refine (closure_mono ?_).trans χ.tsupport_subset
      intro x hx
      exact left_ne_zero_of_smul hx
    have hdiv : ∀ x, divCLM Ψ x = χ x * divCLM Φ x + fderiv ℝ χ x (Φ x) :=
      divCLM_smulSmooth (⇑χ) χ.contDiff Φ
    have hVne : variation Ω g ≠ ∞ := hg.2.ne
    have hA := integral_mul_divCLM_le_of_tsupport_subset (Ω := ⊤) (Ω' := Ω) hVne Ψ hΨs
      zero_le_one hΨn
    set ψ' : E → ℝ := fun x ↦ fderiv ℝ χ x (Φ x) with hψ'
    have hψ'c : Continuous ψ' := hχ'.clm_apply Φ.continuous
    have hψ'k : HasCompactSupport ψ' := hχ'c.mono' (fun x hx ↦ subset_closure
      (fun h0 ↦ hx (by simp [hψ', h0])))
    have hψ's : tsupport ψ' ⊆ Ω := by
      refine (closure_mono ?_).trans (tsupport_fderiv_subset_testFunction χ)
      intro x hx
      exact fun h0 ↦ hx (by simp [hψ', h0])
    have hi1 : Integrable (fun x ↦ g x * divCLM Ψ x) := by
      refine integrable_mul_of_tsupport_subset hg.1 (divCLM Ψ).continuous
        (divCLM Ψ).hasCompactSupport ?_
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _) |>.trans hΨs
      by_contra hxΨ
      exact hx (divCLM_eq_zero_of_notMem_tsupport Ψ hxΨ)
    have hi2 : Integrable (fun x ↦ g x * ψ' x) := integrable_mul_of_tsupport_subset hg.1 hψ'c
      hψ'k hψ's
    have hEq : ∫ x, χ x * g x * divCLM Φ x = (∫ x, g x * divCLM Ψ x) - ∫ x, g x * ψ' x := by
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [hdiv, hψ']
      ring
    have hB : -∫ x, g x * ψ' x ≤ ∫ x, |g x| * ‖fderiv ℝ χ x‖ := by
      rw [← integral_neg]
      refine integral_mono hi2.neg hint fun x ↦ ?_
      simp only [hψ']
      calc -(g x * fderiv ℝ χ x (Φ x)) ≤ |g x * fderiv ℝ χ x (Φ x)| := neg_le_abs _
        _ = |g x| * |fderiv ℝ χ x (Φ x)| := abs_mul _ _
        _ ≤ |g x| * ‖fderiv ℝ χ x‖ := by
          gcongr
          rw [← Real.norm_eq_abs]
          calc ‖fderiv ℝ χ x (Φ x)‖ ≤ ‖fderiv ℝ χ x‖ * ‖Φ x‖ := (fderiv ℝ χ x).le_opNorm _
            _ ≤ ‖fderiv ℝ χ x‖ * 1 := by gcongr; exact hΦ x
            _ = _ := mul_one _
    have hreal : ∫ x, χ x * g x * divCLM Φ x ≤
        (variation Ω g).toReal + ∫ x, |g x| * ‖fderiv ℝ χ x‖ := by
      rw [hEq]
      linarith
    calc ENNReal.ofReal (∫ x, χ x * g x * divCLM Φ x)
        ≤ ENNReal.ofReal ((variation Ω g).toReal + ∫ x, |g x| * ‖fderiv ℝ χ x‖) :=
          ENNReal.ofReal_le_ofReal hreal
      _ ≤ _ := by
          refine (ENNReal.ofReal_add_le).trans ?_
          rw [ENNReal.ofReal_toReal hVne]
  refine ⟨⟨?_, hbound.trans_lt (ENNReal.add_lt_top.2 ⟨hg.2, ENNReal.ofReal_lt_top⟩)⟩, hbound⟩
  have := integrable_mul_of_tsupport_subset hg.1 χ.continuous χ.hasCompactSupport χ.tsupport_subset
  simpa only [mul_comm, Opens.coe_top, integrableOn_univ] using this

/-- The variation of a constant vanishes. -/
theorem variation_const (Ω : Opens E) (c : ℝ) : variation Ω (fun _ : E ↦ c) = 0 := by
  refine le_antisymm (variation_le_iff.2 fun Φ _ ↦ ?_) zero_le
  have hw : ∀ i, HasWeakLineDeriv Ω (fun _ : E ↦ c) (Module.finBasis ℝ E i) (fun _ ↦ 0) :=
      fun i ↦ by
    simpa using (contDiffOn_const (c := c) (s := (Ω : Set E))).hasWeakLineDeriv
      (Module.finBasis ℝ E i)
  rw [integral_mul_divCLM_eq_of_hasWeakLineDeriv (locallyIntegrableOn_const c) hw Φ]
  simp

/-- Subtracting a constant does not increase the variation. -/
theorem variation_sub_const_le {f : E → ℝ} (hf : LocallyIntegrableOn f Ω) (c : ℝ) :
    variation Ω (fun x ↦ f x - c) ≤ variation Ω f := by
  have h : variation Ω (fun x ↦ f x + -c) ≤ variation Ω f + variation Ω (fun _ : E ↦ -c) :=
    variation_add_le hf (locallyIntegrableOn_const (-c))
  rw [variation_const Ω (-c), add_zero] at h
  simpa [sub_eq_add_neg] using h

/-- A fixed bump function used to build cutoffs at all scales. -/
def unitBump : ContDiffBump (0 : E) := ⟨1, 3 / 2, one_pos, (by norm_num : (1 : ℝ) < 3 / 2)⟩

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem exists_bound_fderiv_unitBump :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : E, ‖fderiv ℝ (unitBump : ContDiffBump (0 : E)) z‖ ≤ K := by
  obtain ⟨K, hK⟩ :=
    ((unitBump : ContDiffBump (0 : E)).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((unitBump : ContDiffBump (0 : E)).contDiff (n := 1) |>.continuous_fderiv (by simp))
  exact ⟨max K 0, le_max_right _ _, fun z ↦ (hK z).trans (le_max_left _ _)⟩

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A cutoff at scale `r`, equal to `1` on `closedBall x r`, supported in `ball x (2r)`, with
gradient bounded by `K / r`, where `K` only depends on `E`. -/
theorem exists_scaled_cutoff {K : ℝ}
    (hK : ∀ z : E, ‖fderiv ℝ (unitBump : ContDiffBump (0 : E)) z‖ ≤ K) (x : E) {r : ℝ}
    (hr : 0 < r) :
    ∃ χ : 𝓓((⟨ball x (2 * r), isOpen_ball⟩ : Opens E), ℝ), (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y ∈ closedBall x r, χ y = 1) ∧ ∀ y, ‖fderiv ℝ χ y‖ ≤ K / r := by
  set b : ContDiffBump (0 : E) := unitBump with hb
  set χ : E → ℝ := fun y ↦ b (r⁻¹ • (y - x)) with hχ
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ :=
    b.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hsupp : Function.support χ ⊆ ball x (3 * r / 2) := by
    intro y hy
    have : r⁻¹ • (y - x) ∈ Function.support b := hy
    rw [b.support_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le] at this
    rw [mem_ball, dist_eq_norm]
    have h3 : (b.rOut : ℝ) = 3 / 2 := rfl
    rw [h3, inv_mul_lt_iff₀ hr] at this
    linarith
  have hcs : HasCompactSupport χ := HasCompactSupport.intro (isCompact_closedBall x (3 * r / 2))
    fun y hy ↦ by
      by_contra h
      exact hy (ball_subset_closedBall (hsupp h))
  have hts : tsupport χ ⊆ ball x (2 * r) :=
    (closure_minimal (hsupp.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
  refine ⟨⟨χ, hsm, hcs, hts⟩, fun y ↦ ⟨b.nonneg, b.le_one⟩, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    have : ‖y - x‖ ≤ r := by simpa [dist_eq_norm] using hy
    have h1 : (b.rIn : ℝ) = 1 := rfl
    rw [h1, inv_mul_le_iff₀ hr]
    linarith
  · have hd :
        HasFDerivAt χ ((fderiv ℝ b (r⁻¹ • (y - x))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) y := by
      refine HasFDerivAt.comp y (g := b) (f := fun y ↦ r⁻¹ • (y - x)) ?_ ?_
      · exact ((b.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt
      · exact ((hasFDerivAt_id y).sub_const x).const_smul r⁻¹
    change ‖fderiv ℝ χ y‖ ≤ K / r
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg ((norm_nonneg _).trans (hK 0)) hr.le)
      fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    calc ‖fderiv ℝ b (r⁻¹ • (y - x)) (r⁻¹ • v)‖
        ≤ ‖fderiv ℝ b (r⁻¹ • (y - x))‖ * ‖r⁻¹ • v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (r⁻¹ * ‖v‖) := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
          exact mul_le_mul (hK _) le_rfl (by positivity) ((norm_nonneg _).trans (hK 0))
      _ = K / r * ‖v‖ := by field_simp

/-- **Interior Sobolev–Poincaré inequality for `BV`.** Let `n = dim E ≥ 2`, `p = n/(n-1)`. There is
a constant `C`, depending only on `E`, such that for `f ∈ BV(Ω)` and every ball with
`B_{2r}(x) ⊆ Ω`, `‖f - f_{B_{2r}}‖_{L^p(B_r)} ≤ C |Df|(B_{2r})`. -/
theorem exists_eLpNorm_sub_setAverage_le {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {Ω : Opens E} {f : E → ℝ}, MemBV Ω f → ∀ {x : E} {r : ℝ}, 0 < r →
      ball x (2 * r) ⊆ Ω →
      eLpNorm ((ball x r).indicator fun y ↦ f y - ⨍ z in ball x (2 * r), f z) p volume ≤
        C * variation (⟨ball x (2 * r), isOpen_ball⟩ : Opens E) f := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_fderiv_unitBump (E := E)
  set Cs : ℝ≥0∞ := (eLpNormLESNormFDerivOneConst (volume : Measure E) p : ℝ≥0∞) with hCs
  refine ⟨Cs * (1 + ENNReal.ofReal (K * 2 ^ (Module.finrank ℝ E + 2))), ?_, ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
  intro Ω f hf x r hr hball
  set U : Opens E := ⟨ball x (2 * r), isOpen_ball⟩ with hUdef
  have hU : U ≤ Ω := hball
  set m : ℝ := ⨍ z in ball x (2 * r), f z with hm
  set g : E → ℝ := fun y ↦ f y - m with hg
  have hfU : MemBV U f := hf.mono hU
  have hgU : MemBV U g := ⟨hfU.1.sub (integrableOn_const measure_ball_lt_top.ne),
    (variation_sub_const_le hfU.1.locallyIntegrableOn m).trans_lt hfU.2⟩
  obtain ⟨χ, hχ01, hχ1, hχ'⟩ := exists_scaled_cutoff hK x hr
  obtain ⟨hhBV, hhV⟩ := hgU.mul_testFunction χ hχ01
  have hc : HasCompactSupport (fun y ↦ χ y * g y) := χ.hasCompactSupport.mul_right
  have hS := hhBV.eLpNorm_le_of_hasCompactSupport hc hp
  have step1 :
      eLpNorm ((ball x r).indicator g) p volume ≤ eLpNorm (fun y ↦ χ y * g y) p volume := by
    refine eLpNorm_mono ((aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet).2
      ((hgU.1.mono_set (ball_subset_ball (by linarith : r ≤ 2 * r))).aestronglyMeasurable))
      fun y ↦ ?_
    by_cases hy : y ∈ ball x r
    · rw [indicator_of_mem hy, hχ1 y (ball_subset_closedBall hy), one_mul]
    · rw [indicator_of_notMem hy]; simp only [norm_zero]; exact norm_nonneg _
  have hVfin : variation U f ≠ ∞ := hfU.2.ne
  have hpoin := BV.integral_abs_sub_setAverage_ball_le x (by linarith : 0 < 2 * r) hfU.1 hVfin
  have hI :
      ∫ y, |g y| * ‖fderiv ℝ χ y‖ ≤ K * 2 ^ (Module.finrank ℝ E + 2) * (variation U f).toReal := by
    have hzero : ∀ y ∉ (U : Set E), ‖fderiv ℝ χ y‖ = 0 := fun y hy ↦ by
      have : fderiv ℝ χ y = 0 := image_eq_zero_of_notMem_tsupport
        (fun h ↦ hy (tsupport_fderiv_subset_testFunction χ h))
      simp [this]
    have hind : Integrable ((ball x (2 * r)).indicator fun y ↦ K / r * |g y|) :=
      (integrable_indicator_iff isOpen_ball.measurableSet).2 (hgU.1.abs.const_mul _)
    calc ∫ y, |g y| * ‖fderiv ℝ χ y‖
        ≤ ∫ y, (ball x (2 * r)).indicator (fun y ↦ K / r * |g y|) y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ by positivity) hind
            (Eventually.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ ball x (2 * r)
          · rw [indicator_of_mem hy]
            change |g y| * ‖fderiv ℝ χ y‖ ≤ K / r * |g y|
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hχ' y) (abs_nonneg _)
          · rw [indicator_of_notMem hy]
            change |g y| * ‖fderiv ℝ χ y‖ ≤ 0
            rw [hzero y hy, mul_zero]
      _ = K / r * ∫ y in ball x (2 * r), |g y| := by
          rw [integral_indicator isOpen_ball.measurableSet, integral_const_mul]
      _ ≤ K / r * (2 ^ (Module.finrank ℝ E + 1) * (2 * r) * (variation U f).toReal) :=
          mul_le_mul_of_nonneg_left hpoin (div_nonneg hK0 hr.le)
      _ = _ := by field_simp; ring
  have hVtoReal : ENNReal.ofReal ((variation U f).toReal) = variation U f :=
    ENNReal.ofReal_toReal hVfin
  have hgV : variation U g ≤ variation U f := variation_sub_const_le hfU.1.locallyIntegrableOn m
  calc eLpNorm ((ball x r).indicator g) p volume
      ≤ eLpNorm (fun y ↦ χ y * g y) p volume := step1
    _ ≤ Cs * variation ⊤ (fun y ↦ χ y * g y) := hS
    _ ≤ Cs * (variation U g + ENNReal.ofReal (∫ x, |g x| * ‖fderiv ℝ χ x‖)) := by gcongr
    _ ≤ Cs * (variation U f +
        ENNReal.ofReal (K * 2 ^ (Module.finrank ℝ E + 2)) * variation U f) := by
        gcongr
        calc ENNReal.ofReal (∫ x, |g x| * ‖fderiv ℝ χ x‖)
            ≤ ENNReal.ofReal (K * 2 ^ (Module.finrank ℝ E + 2) * (variation U f).toReal) :=
              ENNReal.ofReal_le_ofReal hI
          _ = _ := by
              rw [ENNReal.ofReal_mul (by positivity), hVtoReal]
    _ = _ := by ring

end BV
