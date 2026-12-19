/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Inequalities.SobolevPoincare
import BV.Trace.LipschitzGraph

/-!
# Lipschitz domains: extension by zero

An open set `Ω` is a Lipschitz domain if near each boundary point it is the region above a
Lipschitz graph, in the coordinate-free form of `BV.IsGraphFun`.

## Main declarations

* `IsLipschitzDomain Ω`.
* `IsLipschitzDomain.exists_variation_indicator_le`: if `Ω` is bounded, the extension by zero
  `f 1_Ω` of `f ∈ BV(Ω)` is in `BV(E)`, with `V(f 1_Ω) ≤ C (‖f‖_{L¹(Ω)} + V(f, Ω))`.
* `IsLipschitzDomain.memBV_indicator_one`: a bounded Lipschitz domain has finite perimeter.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω W : Opens E}

namespace BV

/-- `Ω` is a **Lipschitz domain**: near each boundary point it coincides with the region `{h > 0}`
above the graph `{h = 0}`, with `h` Lipschitz and growing with unit speed in some direction `e`. -/
def IsLipschitzDomain (Ω : Opens E) : Prop :=
  ∀ x ∈ frontier (Ω : Set E), ∃ (U : Opens E) (h : E → ℝ) (e : E) (K : ℝ≥0), x ∈ U ∧
    LipschitzWith K h ∧ IsGraphFun h e ∧ ∀ y ∈ U, y ∈ Ω ↔ 0 < h y

/-! ### Localization -/

/-- Product with a smooth function `ψ`, with a change of domain from `W` to `Ω ⊇ W ∩ supp ψ`. -/
theorem MemBV.variation_smooth_mul_le {f : E → ℝ} (hf : MemBV Ω f) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψ1 : ∀ x, |ψ x| ≤ 1) {M : ℝ≥0}
    (hψM : ∀ x, ‖fderiv ℝ ψ x‖ ≤ M) (hW : (W : Set E) ∩ tsupport ψ ⊆ Ω) :
    variation W (fun x ↦ ψ x * f x) ≤ variation Ω f + M * ∫⁻ x in (Ω : Set E), ‖f x‖ₑ := by
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hV : variation Ω f ≠ ∞ := hf.2.ne
  set Ψ : 𝓓(W, E) := smulSmooth ψ hψ Φ with hΨ
  have hΨn : ∀ x, ‖Ψ x‖ ≤ 1 := fun x ↦ by
    rw [hΨ, smulSmooth_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ1 x)).trans (hΦ x)
  have hΨs : tsupport Ψ ⊆ Ω := fun x hx ↦ hW ⟨Ψ.tsupport_subset hx,
    closure_mono (fun y hy ↦ left_ne_zero_of_smul hy) hx⟩
  have hA := integral_mul_divCLM_le_of_tsupport_subset hV Ψ hΨs zero_le_one hΨn
  rw [one_mul] at hA
  have hdiv : ∀ x, divCLM Ψ x = ψ x * divCLM Φ x + fderiv ℝ ψ x (Φ x) :=
    divCLM_smulSmooth ψ hψ Φ
  have hfi : Integrable ((Ω : Set E).indicator f) := (integrable_indicator_iff hΩm).2 hf.1
  have hbd : ∀ x, ‖fderiv ℝ ψ x (Φ x)‖ ≤ M := fun x ↦ by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc ‖fderiv ℝ ψ x‖ * ‖Φ x‖ ≤ M * 1 := by
          gcongr
          · exact hψM x
          · exact hΦ x
      _ = M := mul_one _
  have hψc : Continuous fun x ↦ fderiv ℝ ψ x (Φ x) :=
    (hψ.continuous_fderiv (by simp)).clm_apply Φ.continuous
  have hI2 : Integrable fun x ↦ (Ω : Set E).indicator f x * fderiv ℝ ψ x (Φ x) :=
    hfi.mul_bdd hψc.aestronglyMeasurable (ae_of_all _ hbd)
  have hdc : Continuous fun x ↦ divCLM Φ x := (divCLM Φ).continuous
  obtain ⟨N, hN⟩ := (divCLM Φ).hasCompactSupport.exists_bound_of_continuous hdc
  have hI1 : Integrable fun x ↦ (Ω : Set E).indicator f x * (ψ x * divCLM Φ x) := by
    refine hfi.mul_bdd (c := N) (hψ.continuous.mul hdc).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ1 x)).trans (hN x)
  -- outside `Ω` one of the factors vanishes
  have hz : ∀ x, x ∉ (Ω : Set E) → ψ x * divCLM Φ x = 0 ∧ divCLM Ψ x = 0 := fun x hx ↦ by
    refine ⟨?_, divCLM_eq_zero_of_notMem_tsupport Ψ fun h ↦ hx (hΨs h)⟩
    by_cases h1 : x ∈ tsupport ψ
    · rw [divCLM_eq_zero_of_notMem_tsupport Φ fun h2 ↦ hx (hW ⟨Φ.tsupport_subset h2, h1⟩),
        mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
  have e1 : ∫ x, ψ x * f x * divCLM Φ x =
      ∫ x, (Ω : Set E).indicator f x * (ψ x * divCLM Φ x) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    beta_reduce
    by_cases hx : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hx]; ring
    · rw [(hz x hx).1, mul_zero, mul_comm (ψ x), mul_assoc, (hz x hx).1, mul_zero]
  have e2 : ∫ x, f x * divCLM Ψ x = (∫ x, ψ x * f x * divCLM Φ x) +
      ∫ x, (Ω : Set E).indicator f x * fderiv ℝ ψ x (Φ x) := by
    rw [e1, ← integral_add hI1 hI2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    beta_reduce
    rw [← mul_add, ← hdiv]
    by_cases hx : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hx]
    · rw [(hz x hx).2, mul_zero, mul_zero]
  have h1 : ‖∫ x, (Ω : Set E).indicator f x * fderiv ℝ ψ x (Φ x)‖ₑ ≤
      M * ∫⁻ x in (Ω : Set E), ‖f x‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← lintegral_indicator hΩm]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hx, indicator_of_mem hx, eNorm_mul, mul_comm]
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hbd x)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  rw [e2] at hA
  calc ENNReal.ofReal (∫ x, ψ x * f x * divCLM Φ x)
      ≤ ENNReal.ofReal ((variation Ω f).toReal +
          ‖∫ x, (Ω : Set E).indicator f x * fderiv ℝ ψ x (Φ x)‖) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := neg_le_abs (∫ x, (Ω : Set E).indicator f x * fderiv ℝ ψ x (Φ x))
        rw [Real.norm_eq_abs]; linarith
    _ ≤ _ := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (norm_nonneg _), ENNReal.ofReal_toReal hV,
          ofReal_norm]
        gcongr

theorem MemBV.smooth_mul {f : E → ℝ} (hf : MemBV Ω f) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψ1 : ∀ x, |ψ x| ≤ 1) {M : ℝ≥0}
    (hψM : ∀ x, ‖fderiv ℝ ψ x‖ ≤ M) : MemBV Ω fun x ↦ ψ x * f x := by
  refine ⟨?_, (hf.variation_smooth_mul_le hψ hψ1 hψM inter_subset_left).trans_lt
    (ENNReal.add_lt_top.2 ⟨hf.2, ENNReal.mul_lt_top ENNReal.coe_lt_top hf.1.2⟩)⟩
  exact Integrable.bdd_mul (c := 1) hf.1 hψ.continuous.aestronglyMeasurable
    (ae_of_all _ hψ1)

/-! ### Extension by zero -/

/-- The `BV` norm `‖f‖_{L¹(Ω)} + V(f, Ω)`, with values in `[0, ∞]`. -/
def bvNorm (Ω : Opens E) (f : E → ℝ) : ℝ≥0∞ := (∫⁻ x in (Ω : Set E), ‖f x‖ₑ) + variation Ω f

theorem MemBV.bvNorm_lt_top {f : E → ℝ} (hf : MemBV Ω f) : bvNorm Ω f < ∞ :=
  ENNReal.add_lt_top.2 ⟨hf.1.2, hf.2⟩

/-- Product with a smooth function, with a change of domain from `W` to `Ω ⊇ W ∩ supp ψ`. -/
theorem MemBV.bvNorm_smooth_mul_le_of_subset {f : E → ℝ} (hf : MemBV Ω f) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψ1 : ∀ x, |ψ x| ≤ 1) {M : ℝ≥0}
    (hψM : ∀ x, ‖fderiv ℝ ψ x‖ ≤ M) (hW : (W : Set E) ∩ tsupport ψ ⊆ Ω) :
    bvNorm W (fun x ↦ ψ x * f x) ≤ (1 + M) * bvNorm Ω f := by
  have h1 := hf.variation_smooth_mul_le hψ hψ1 hψM hW
  have h2 : ∫⁻ x in (W : Set E), ‖ψ x * f x‖ₑ ≤ ∫⁻ x in (Ω : Set E), ‖f x‖ₑ := by
    rw [← lintegral_indicator W.isOpen.measurableSet, ← lintegral_indicator Ω.isOpen.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ (W : Set E)
    · rw [indicator_of_mem hx]
      by_cases hxs : x ∈ tsupport ψ
      · rw [indicator_of_mem (hW ⟨hx, hxs⟩), eNorm_mul]
        refine mul_le_of_le_one_left bot_le ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.2 (hψ1 x)
      · rw [image_eq_zero_of_notMem_tsupport hxs, zero_mul, eNorm_zero]; exact bot_le
    · rw [indicator_of_notMem hx]; exact bot_le
  rw [bvNorm, bvNorm]
  calc _ ≤ (∫⁻ x in (Ω : Set E), ‖f x‖ₑ) +
        (variation Ω f + M * ∫⁻ x in (Ω : Set E), ‖f x‖ₑ) := add_le_add h2 h1
    _ ≤ (∫⁻ x in (Ω : Set E), ‖f x‖ₑ) +
        (variation Ω f + M * ∫⁻ x in (Ω : Set E), ‖f x‖ₑ) + M * variation Ω f := le_self_add
    _ = _ := by ring

theorem MemBV.bvNorm_smooth_mul_le {f : E → ℝ} (hf : MemBV Ω f) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψ1 : ∀ x, |ψ x| ≤ 1) {M : ℝ≥0}
    (hψM : ∀ x, ‖fderiv ℝ ψ x‖ ≤ M) :
    bvNorm Ω (fun x ↦ ψ x * f x) ≤ (1 + M) * bvNorm Ω f :=
  hf.bvNorm_smooth_mul_le_of_subset hψ hψ1 hψM inter_subset_left

/-- Smooth cutoff functions, with a bound on the gradient. -/
theorem exists_smooth_cutoff {Q : Set E} (hQ : IsCompact Q) {U : Opens E} (hQU : Q ⊆ U) :
    ∃ (ψ : E → ℝ) (M : ℝ≥0), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧ (∀ y ∈ Q, ψ y = 1) ∧ (∀ y, ‖fderiv ℝ ψ y‖ ≤ M) ∧
        tsupport ψ ⊆ U := by
  obtain ⟨ψ, h01, h1, -⟩ := exists_cutoff (Ω := U) hQ U.isOpen hQU le_rfl
  obtain ⟨M, hM⟩ := (ψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (ψ.contDiff.continuous_fderiv (by simp))
  exact ⟨ψ, M.toNNReal, ψ.contDiff, ψ.hasCompactSupport, h01, h1,
    fun y ↦ (hM y).trans (Real.le_coe_toNNReal M), ψ.tsupport_subset⟩

/-- The localized extension by zero: each point of `closure Ω` has a cutoff `ψ`, equal to one near
the point, such that `f ↦ ψ f 1_Ω` is bounded from `BV(Ω)` to `BV(E)`. -/
theorem IsLipschitzDomain.exists_cutoff_extension (hΩ : IsLipschitzDomain Ω) {x : E}
    (hx : x ∈ closure (Ω : Set E)) :
    ∃ (ψ : E → ℝ) (r : ℝ) (M C : ℝ≥0), 0 < r ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧ (∀ y ∈ ball x r, ψ y = 1) ∧ (∀ y, ‖fderiv ℝ ψ y‖ ≤ M) ∧
      ∀ {f : E → ℝ}, MemBV Ω f →
        variation (⊤ : Opens E) ((Ω : Set E).indicator fun y ↦ ψ y * f y) ≤ C * bvNorm Ω f := by
  -- cutoffs supported in an open set
  have hcut : ∀ U : Opens E, x ∈ U → ∃ (ψ : E → ℝ) (r : ℝ) (M : ℝ≥0), 0 < r ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧
      (∀ y ∈ ball x r, ψ y = 1) ∧ (∀ y, ‖fderiv ℝ ψ y‖ ≤ M) ∧ tsupport ψ ⊆ U := fun U hxU ↦ by
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hxU)
    obtain ⟨ψ, M, hψ, -, h01, h1, hM, hs⟩ := exists_smooth_cutoff (isCompact_closedBall x r) hrU
    exact ⟨ψ, r, M, hr, hψ, h01, fun y hy ↦ h1 y (ball_subset_closedBall hy), hM, hs⟩
  have habs : ∀ {ψ : E → ℝ}, (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) → ∀ y, |ψ y| ≤ 1 := fun h y ↦ by
    rw [abs_of_nonneg (h y).1]; exact (h y).2
  have hN : ∀ {f : E → ℝ} {M : ℝ≥0}, variation Ω f + M * ∫⁻ x in (Ω : Set E), ‖f x‖ₑ ≤
      (1 + M) * bvNorm Ω f := fun {f M} ↦ by
    rw [bvNorm, add_mul, one_mul]
    refine add_le_add le_add_self (mul_le_mul_right le_self_add _)
  by_cases hxΩ : x ∈ (Ω : Set E)
  · obtain ⟨ψ, r, M, hr, hψ, h01, h1, hM, hs⟩ := hcut Ω hxΩ
    refine ⟨ψ, r, M, 1 + M, hr, hψ, h01, h1, hM, fun {f} hf ↦ ?_⟩
    have he : ((Ω : Set E).indicator fun y ↦ ψ y * f y) = fun y ↦ ψ y * f y := by
      refine indicator_eq_self.2 fun y hy ↦ hs (subset_closure (left_ne_zero_of_mul hy))
    rw [he]
    push_cast
    exact (hf.variation_smooth_mul_le hψ (habs h01) hM (W := ⊤) fun y hy ↦ hs hy.2).trans hN
  · have hxf : x ∈ frontier (Ω : Set E) := by
      rw [Ω.isOpen.frontier_eq]; exact ⟨hx, hxΩ⟩
    obtain ⟨U, h, e, K, hxU, hK, hh, hU⟩ := hΩ x hxf
    obtain ⟨ψ, r, M, hr, hψ, h01, h1, hM, hs⟩ := hcut U hxU
    obtain ⟨C, hC0, hC⟩ := exists_variation_indicator_epigraph_le (E := E)
    refine ⟨ψ, r, M, (1 + C * K * ‖e‖).toNNReal * (1 + M), hr, hψ, h01, h1, hM,
      fun {f} hf ↦ ?_⟩
    set Ωh := epigraph hK.continuous with hΩh
    have he : ((Ω : Set E).indicator fun y ↦ ψ y * f y) =
        (Ωh : Set E).indicator fun y ↦ ψ y * (Ω : Set E).indicator f y := by
      funext y
      by_cases hy : y ∈ tsupport ψ
      · have h2 : y ∈ (Ω : Set E) ↔ y ∈ (Ωh : Set E) := hU y (hs hy)
        by_cases hyΩ : y ∈ (Ω : Set E)
        · rw [indicator_of_mem hyΩ, indicator_of_mem (h2.1 hyΩ), indicator_of_mem hyΩ]
        · rw [indicator_of_notMem hyΩ, indicator_of_notMem fun h' ↦ hyΩ (h2.2 h')]
      · have h3 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp only [indicator, h3, zero_mul, ite_self]
    have hf' : MemBV Ω ((Ω : Set E).indicator f) :=
      hf.congr_ae (indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet).symm
    have hfeq : bvNorm Ω ((Ω : Set E).indicator f) = bvNorm Ω f := by
      rw [bvNorm, bvNorm, variation_congr_ae
        (indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet)]
      congr 1
      exact setLIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ by
        rw [indicator_of_mem hy]
    have hsub : (Ωh : Set E) ∩ tsupport ψ ⊆ Ω := fun y hy ↦ (hU y (hs hy.2)).2 hy.1
    have hV := (hf'.variation_smooth_mul_le hψ (habs h01) hM hsub).trans hN
    have hmem : MemBV Ωh fun y ↦ ψ y * (Ω : Set E).indicator f y := by
      refine ⟨?_, hV.trans_lt (ENNReal.mul_lt_top (by finiteness) hf'.bvNorm_lt_top)⟩
      refine Integrable.integrableOn (Integrable.bdd_mul (c := 1)
        ((integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1)
        hψ.continuous.aestronglyMeasurable (ae_of_all _ (habs h01)))
    rw [he]
    refine (hC hK hh hmem).trans ?_
    have h4 : variation Ωh (fun y ↦ ψ y * (Ω : Set E).indicator f y) ≤
        ((1 + M : ℝ≥0) : ℝ≥0∞) * bvNorm Ω f := by rw [← hfeq]; exact_mod_cast hV
    refine (mul_le_mul_right h4 _).trans (le_of_eq ?_)
    rw [ENNReal.coe_mul]
    exact (mul_assoc (ENNReal.ofReal _) _ _).symm

/-- **Extension by zero from a bounded Lipschitz domain**: `V(f 1_Ω, E) ≤ C ‖f‖_{BV(Ω)}`. -/
theorem IsLipschitzDomain.exists_variation_indicator_le (hΩ : IsLipschitzDomain Ω)
    (hb : Bornology.IsBounded (Ω : Set E)) : ∃ C : ℝ≥0, ∀ {f : E → ℝ}, MemBV Ω f →
      variation (⊤ : Opens E) ((Ω : Set E).indicator f) ≤ C * bvNorm Ω f := by
  classical
  choose! ψ r M C hr hψ h01 h1 hM hC using fun x (hx : x ∈ closure (Ω : Set E)) ↦
    hΩ.exists_cutoff_extension hx
  obtain ⟨t, ht⟩ := hb.isCompact_closure.elim_nhds_subcover' (fun x _ ↦ ball x (r x))
    fun x hx ↦ ball_mem_nhds x (hr x hx)
  -- remove the cutoffs one by one
  have key : ∀ s : Finset (closure (Ω : Set E)), ∃ C' : ℝ≥0, ∀ {f : E → ℝ}, MemBV Ω f →
      (∀ y ∈ Ω, (∀ x ∈ s, ψ x y ≠ 1) → f y = 0) →
        variation (⊤ : Opens E) ((Ω : Set E).indicator f) ≤ C' * bvNorm Ω f := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, fun {f} hf h0 ↦ ?_⟩
      have : (Ω : Set E).indicator f = fun _ ↦ (0 : ℝ) := by
        funext y
        by_cases hy : y ∈ (Ω : Set E)
        · rw [indicator_of_mem hy]; exact h0 y hy (by simp)
        · rw [indicator_of_notMem hy]
      rw [this]
      refine (variation_le_iff.2 fun Φ _ ↦ ?_).trans bot_le
      simp
    | insert a s has ih =>
      obtain ⟨C', hC'⟩ := ih
      have hψ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y ↦ 1 - ψ a y :=
        contDiff_const.sub (hψ a a.2)
      have hψ1' : ∀ y, |1 - ψ a y| ≤ 1 := fun y ↦ by
        have := h01 a a.2 y
        rw [abs_of_nonneg (by linarith)]; linarith
      have hψM' : ∀ y, ‖fderiv ℝ (fun y ↦ 1 - ψ a y) y‖ ≤ M a := fun y ↦ by
        rw [fderiv_const_sub, norm_neg]; exact hM a a.2 y
      refine ⟨C a + C' * (1 + M a), fun {f} hf h0 ↦ ?_⟩
      have hg := hf.smooth_mul hψ' hψ1' hψM'
      have hψa1 : ∀ y, |ψ a y| ≤ 1 := fun y ↦ by
        rw [abs_of_nonneg (h01 a a.2 y).1]; exact (h01 a a.2 y).2
      have hg' := hf.smooth_mul (hψ a a.2) hψa1 (hM a a.2)
      have h2 := hC' hg fun y hy hys ↦ by
        by_cases hya : ψ a y = 1
        · rw [hya, sub_self, zero_mul]
        · rw [h0 y hy fun x hx ↦ ?_, mul_zero]
          rcases Finset.mem_insert.1 hx with rfl | hx
          exacts [hya, hys x hx]
      have h3 := hf.bvNorm_smooth_mul_le hψ' hψ1' hψM'
      have he : (Ω : Set E).indicator f = ((Ω : Set E).indicator fun y ↦ ψ a y * f y) +
          (Ω : Set E).indicator fun y ↦ (1 - ψ a y) * f y := by
        funext y
        by_cases hy : y ∈ (Ω : Set E)
        · simp only [Pi.add_apply, indicator_of_mem hy]; ring
        · simp only [Pi.add_apply, indicator_of_notMem hy, add_zero]
      have hloc : ∀ {g : E → ℝ}, MemBV Ω g →
          LocallyIntegrableOn ((Ω : Set E).indicator g) ((⊤ : Opens E) : Set E) := fun hg ↦
        (((integrable_indicator_iff Ω.isOpen.measurableSet).2
          hg.1).locallyIntegrable).locallyIntegrableOn _
      rw [he]
      refine (variation_add_le (hloc hg') (hloc hg)).trans ?_
      refine (add_le_add (hC a a.2 hf) (h2.trans (mul_le_mul_right h3 _))).trans ?_
      push_cast
      exact le_of_eq (by ring)
  obtain ⟨C', hC'⟩ := key t
  refine ⟨C', fun {f} hf ↦ hC' hf fun y hy hyt ↦ ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
  exact absurd (h1 x x.2 y hyx) (hyt x hx)

/-- **Extension by zero**: if `Ω` is a bounded Lipschitz domain and `f ∈ BV(Ω)` then
`f 1_Ω ∈ BV(E)`. -/
theorem MemBV.indicator_of_isLipschitzDomain {f : E → ℝ} (hf : MemBV Ω f)
    (hΩ : IsLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set E)) :
    MemBV (⊤ : Opens E) ((Ω : Set E).indicator f) := by
  obtain ⟨C, hC⟩ := hΩ.exists_variation_indicator_le hb
  exact ⟨((integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1).integrableOn,
    (hC hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.bvNorm_lt_top)⟩

/-- **A bounded Lipschitz domain has finite perimeter.** -/
theorem IsLipschitzDomain.memBV_indicator_one (hΩ : IsLipschitzDomain Ω)
    (hb : Bornology.IsBounded (Ω : Set E)) :
    MemBV (⊤ : Opens E) ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) := by
  refine MemBV.indicator_of_isLipschitzDomain ⟨?_, ?_⟩ hΩ hb
  · exact integrableOn_const hb.measure_lt_top.ne
  · rw [variation_const]; exact ENNReal.zero_lt_top

end BV
