/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.ForMathlib.LipschitzApprox
import BV.Inequalities.SmoothVariationOn

/-!
# `BV` functions above a Lipschitz graph: the strip estimate and extension by zero

The region above a Lipschitz graph is described without coordinates, as `{h > 0}` for a Lipschitz
function `h` which grows with unit speed in a direction `e`: `h (x + t e) = h x + t`. In coordinates
`x = (x', xₙ)` one has `h x = xₙ - g x'` and `e = eₙ`.

The key point is the strip estimate `∫_{0 < h < ε} |f| ≤ ε ‖e‖ |Df|({h > 0})`: it is an integrated
version of the fundamental theorem of calculus in the direction `e`.

## Main declarations

* `IsGraphFun h e`, `epigraph h`.
* `MemBV.lintegral_strip_le`: the strip estimate.
* `exists_variation_indicator_epigraph_le`: for `f ∈ BV({h > 0})` the extension by zero is in
  `BV(E)`, with variation at most `(1 + C K ‖e‖) V(f, {h > 0})`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

/-- `h` grows with unit speed in direction `e`; the sets `{h = t}` are graphs over a complement of
`ℝ e`. -/
def IsGraphFun (h : E → ℝ) (e : E) : Prop := ∀ (x : E) (t : ℝ), h (x + t • e) = h x + t

/-- The region `{h > 0}` above the graph `{h = 0}`. -/
def epigraph {h : E → ℝ} (hc : Continuous h) : Opens E :=
  ⟨{x | 0 < h x}, isOpen_lt continuous_const hc⟩

theorem mem_epigraph {h : E → ℝ} (hc : Continuous h) {x : E} : x ∈ epigraph hc ↔ 0 < h x := Iff.rfl

variable {h : E → ℝ} {e : E}

/-- The fundamental theorem of calculus on a segment in direction `e`. -/
theorem enorm_sub_le_lintegral_segment {g : E → ℝ} {Ω : Opens E}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g Ω) {x : E} {t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ s ∈ Icc 0 t, x + s • e ∈ Ω) :
    ‖g (x + t • e) - g x‖ₑ ≤ ∫⁻ s in Ioc 0 t, ‖e‖ₑ * ‖fderiv ℝ g (x + s • e)‖ₑ := by
  have hl : Continuous fun s : ℝ ↦ x + s • e := by fun_prop
  have hder : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s : ℝ ↦ g (x + s • e))
      (fderiv ℝ g (x + s • e) e) s := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    have h1 : DifferentiableAt ℝ g (x + s • e) :=
      (hg.contDiffAt (Ω.isOpen.mem_nhds (hseg s hs))).differentiableAt (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ x + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add x
    exact h1.hasFDerivAt.comp_hasDerivAt s h2
  have hcont : ContinuousOn (fun s : ℝ ↦ fderiv ℝ g (x + s • e) e) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    have h1 : ContinuousOn (fderiv ℝ g) Ω := hg.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)
    exact (h1.comp hl.continuousOn hseg).clm_apply continuousOn_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  simp only [zero_smul, add_zero] at h
  rw [← h, intervalIntegral.integral_of_le ht]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s ↦ ?_)
  rw [mul_comm]
  exact ContinuousLinearMap.le_opENorm _ _

theorem measurableSet_strip (hc : Continuous h) (a b : ℝ) :
    MeasurableSet {x | a < h x ∧ h x < b} :=
  (isOpen_lt continuous_const hc).measurableSet.inter (isOpen_lt hc continuous_const).measurableSet

/-- The shifted strips `{s < h < s + ε}` are met by each point for a set of `s` of length `ε`. -/
theorem lintegral_strip_shift_le (hc : Continuous h) (hh : IsGraphFun h e) {G : E → ℝ≥0∞}
    (hG : Measurable G) (ε t : ℝ) :
    ∫⁻ x in {x | 0 < h x ∧ h x < ε}, ∫⁻ s in Ioc 0 t, G (x + s • e) ≤
      ENNReal.ofReal ε * ∫⁻ x in (epigraph hc : Set E), G x := by
  have hGm : Measurable fun q : E × ℝ ↦ G (q.1 + q.2 • e) := by
    refine hG.comp (Continuous.measurable ?_); fun_prop
  rw [lintegral_lintegral_swap hGm.aemeasurable]
  have h1 : ∀ s, ∫⁻ x in {x | 0 < h x ∧ h x < ε}, G (x + s • e) =
      ∫⁻ y, {y | s < h y ∧ h y < s + ε}.indicator G y := fun s ↦ by
    rw [← lintegral_indicator (measurableSet_strip hc 0 ε),
      ← lintegral_add_right_eq_self ({y | s < h y ∧ h y < s + ε}.indicator G) (s • e)]
    refine lintegral_congr fun x ↦ ?_
    simp only [indicator, mem_ofPred_eq, hh x s]
    refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp_rw [h1]
  have hjm : Measurable fun q : ℝ × E ↦ {y | q.1 < h y ∧ h y < q.1 + ε}.indicator G q.2 := by
    have : MeasurableSet {q : ℝ × E | q.1 < h q.2 ∧ h q.2 < q.1 + ε} :=
      (measurableSet_lt measurable_fst (hc.measurable.comp measurable_snd)).inter
        (measurableSet_lt (hc.measurable.comp measurable_snd) (measurable_fst.add_const ε))
    exact (hG.comp measurable_snd).indicator this
  rw [lintegral_lintegral_swap hjm.aemeasurable, ← lintegral_const_mul _ hG,
    ← lintegral_indicator (epigraph hc).isOpen.measurableSet]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : 0 < h y
  · rw [indicator_of_mem (show y ∈ (epigraph hc : Set E) from hy)]
    have h2 : ∀ s : ℝ, {y | s < h y ∧ h y < s + ε}.indicator G y =
        (Ioo (h y - ε) (h y)).indicator (fun _ ↦ G y) s := fun s ↦ by
      simp only [indicator, mem_ofPred_eq, mem_Ioo]
      refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp_rw [h2]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, mul_comm]
    simp
  · rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioc, lintegral_zero]
    · exact bot_le
    · intro s hs
      have h3 : y ∉ {y | s < h y ∧ h y < s + ε} := fun h' ↦ hy (hs.1.trans h'.1)
      exact indicator_of_notMem h3 _

/-- The strip estimate for smooth functions. -/
theorem lintegral_strip_le_of_contDiffOn (hc : Continuous h) (hh : IsGraphFun h e) {g : E → ℝ}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (epigraph hc))
    (hgi : IntegrableOn g (epigraph hc)) (ε : ℝ) :
    ∫⁻ x in {x | 0 < h x ∧ h x < ε}, ‖g x‖ₑ ≤
      ENNReal.ofReal ε * (‖e‖ₑ * ∫⁻ x in (epigraph hc : Set E), ‖fderiv ℝ g x‖ₑ) := by
  set S := {x | 0 < h x ∧ h x < ε} with hS
  have hSm : MeasurableSet S := measurableSet_strip hc 0 ε
  set Ω := epigraph hc with hΩ
  have hSΩ : S ⊆ Ω := fun x hx ↦ hx.1
  set J := ∫⁻ x in (Ω : Set E), ‖fderiv ℝ g x‖ₑ with hJ
  -- the translated integrals tend to zero
  set μ : Measure E := (volume.restrict (Ω : Set E)).withDensity fun x ↦ ‖g x‖ₑ with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity hgi.2.ne
  have hT : Tendsto (fun k : ℕ ↦ μ {x | (k : ℝ) < h x}) atTop (𝓝 0) := by
    have h0 : ⋂ k : ℕ, {x | (k : ℝ) < h x} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (h x)
      exact lt_asymm hk (mem_iInter.1 hx k)
    rw [← measure_empty (μ := μ), ← h0]
    refine tendsto_measure_iInter_atTop
      (fun k ↦ (measurableSet_lt measurable_const hc.measurable).nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro k l hkl x hx
    have h1 : (l : ℝ) < h x := hx
    exact lt_of_le_of_lt (Nat.cast_le.2 hkl) h1
  have key : ∀ k : ℕ, ∫⁻ x in S, ‖g x‖ₑ ≤
      μ {x | (k : ℝ) < h x} + ENNReal.ofReal ε * (‖e‖ₑ * J) := fun k ↦ by
    have hm := measurable_fderiv ℝ g
    have h1 : ∀ x ∈ S, ‖g x‖ₑ ≤ ‖g (x + (k : ℝ) • e)‖ₑ +
        ∫⁻ s in Ioc 0 (k : ℝ), ‖e‖ₑ * ‖fderiv ℝ g (x + s • e)‖ₑ := fun x hx ↦ by
      have h2 := enorm_sub_le_lintegral_segment (e := e) hg (x := x) (t := k) (Nat.cast_nonneg k)
        fun s hs ↦ by rw [hΩ, mem_epigraph, hh x s]; exact add_pos_of_pos_of_nonneg hx.1 hs.1
      calc ‖g x‖ₑ = ‖g (x + (k : ℝ) • e) - (g (x + (k : ℝ) • e) - g x)‖ₑ := by
            rw [sub_sub_cancel]
        _ ≤ _ := eNorm_sub_le.trans (by gcongr)
    have hint : Measurable fun x ↦ ∫⁻ s in Ioc 0 (k : ℝ), ‖e‖ₑ * ‖fderiv ℝ g (x + s • e)‖ₑ := by
      refine Measurable.lintegral_prod_right' (f := fun q : E × ℝ ↦
        ‖e‖ₑ * ‖fderiv ℝ g (q.1 + q.2 • e)‖ₑ) ?_
      refine (hm.comp (Continuous.measurable ?_)).eNorm.const_mul _
      fun_prop
    refine (setLIntegral_mono' hSm h1).trans ?_
    rw [lintegral_add_right _ hint]
    refine add_le_add ?_ ?_
    · rw [hμ, withDensity_apply _ (measurableSet_lt measurable_const hc.measurable),
        Measure.restrict_restrict (measurableSet_lt measurable_const hc.measurable),
        ← lintegral_indicator hSm, ← lintegral_indicator ((measurableSet_lt measurable_const
          hc.measurable).inter Ω.isOpen.measurableSet),
        ← lintegral_add_right_eq_self
          (({x | (k : ℝ) < h x} ∩ (Ω : Set E)).indicator fun x ↦ ‖g x‖ₑ) ((k : ℝ) • e)]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, indicator_of_mem]
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        constructor
        · change (k : ℝ) < h (x + (k : ℝ) • e)
          rw [hh]; linarith [hx.1]
        · change 0 < h (x + (k : ℝ) • e)
          rw [hh]; linarith [hx.1]
      · rw [indicator_of_notMem hx]; exact bot_le
    · rw [hJ, ← lintegral_const_mul _ hm.eNorm]
      exact lintegral_strip_shift_le hc hh (G := fun x ↦ ‖e‖ₑ * ‖fderiv ℝ g x‖ₑ)
        (hm.eNorm.const_mul _) ε k
  have h3 := hT.add_const (ENNReal.ofReal ε * (‖e‖ₑ * J))
  rw [zero_add] at h3
  exact ge_of_tendsto' h3 key

/-- **The strip estimate**: `∫_{0 < h < ε} |f| ≤ ε ‖e‖ V(f, {h > 0})`. -/
theorem MemBV.lintegral_strip_le (hc : Continuous h) (hh : IsGraphFun h e) {f : E → ℝ}
    (hf : MemBV (epigraph hc) f) (ε : ℝ) :
    ∫⁻ x in {x | 0 < h x ∧ h x < ε}, ‖f x‖ₑ ≤
      ENNReal.ofReal ε * (‖e‖ₑ * variation (epigraph hc) f) := by
  set Ω := epigraph hc with hΩ
  have hSΩ : {x | 0 < h x ∧ h x < ε} ⊆ (Ω : Set E) := fun x hx ↦ hx.1
  have key : ∀ δ : ℝ, 0 < δ → ∫⁻ x in {x | 0 < h x ∧ h x < ε}, ‖f x‖ₑ ≤
      ENNReal.ofReal δ + ENNReal.ofReal ε * (‖e‖ₑ * (variation Ω f + ENNReal.ofReal δ)) := by
    intro δ hδ
    obtain ⟨g, hg, hgi, hgf, hgV⟩ := hf.exists_smooth_approx hδ
    have h1 := lintegral_strip_le_of_contDiffOn hc hh hg hgi ε
    have h2 := (lintegral_enorm_fderiv_le_variation_of_contDiffOn hg).trans hgV
    calc ∫⁻ x in {x | 0 < h x ∧ h x < ε}, ‖f x‖ₑ
        ≤ ∫⁻ x in {x | 0 < h x ∧ h x < ε}, (‖g x - f x‖ₑ + ‖g x‖ₑ) := by
          refine lintegral_mono fun x ↦ ?_
          calc ‖f x‖ₑ = ‖g x - (g x - f x)‖ₑ := by rw [sub_sub_cancel]
            _ ≤ _ := eNorm_sub_le.trans (add_comm _ _).le
      _ = (∫⁻ x in {x | 0 < h x ∧ h x < ε}, ‖g x - f x‖ₑ) +
            ∫⁻ x in {x | 0 < h x ∧ h x < ε}, ‖g x‖ₑ :=
          lintegral_add_left' ((hgi.1.sub hf.1.1).mono_measure
            (Measure.restrict_mono hSΩ le_rfl)).eNorm _
      _ ≤ _ := by
          refine add_le_add ?_ (h1.trans (by gcongr))
          refine (lintegral_mono_set hSΩ).trans ?_
          refine (ofReal_integral_norm_eq_lintegral_eNorm (hgi.sub hf.1)).symm.trans_le ?_
          exact ENNReal.ofReal_le_ofReal hgf
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal δ +
      ENNReal.ofReal ε * (‖e‖ₑ * (variation Ω f + ENNReal.ofReal δ))) (𝓝[>] 0)
      (𝓝 (0 + ENNReal.ofReal ε * (‖e‖ₑ * (variation Ω f + 0)))) := by
    have h0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.continuous_ofReal.tendsto 0
      rw [ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h0.add (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      (tendsto_const_nhds.add h0) (Or.inr eNorm_ne_top)) (Or.inr ENNReal.ofReal_ne_top))
  rw [zero_add, add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

/-- A smooth step function: `0` on `(-∞, 1]` and `1` on `[2, ∞)`. -/
theorem exists_smooth_step : ∃ (θ : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ ∧ (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧ (∀ t ≤ 1, θ t = 0) ∧
      (∀ t, 2 ≤ t → θ t = 1) ∧ (∀ t, |deriv θ t| ≤ C) ∧ ∀ t, 2 < t → deriv θ t = 0 := by
  set θ : ℝ → ℝ := fun t ↦ Real.smoothTransition (t - 1) with hθ
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h0 : ∀ t ≤ 1, θ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ t, 2 ≤ t → θ t = 1 := fun t ht ↦ Real.smoothTransition.one_of_one_le (by linarith)
  have hd1 : ∀ t, 2 < t → deriv θ t = 0 := fun t ht ↦ by
    have : θ =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using h1 s hs.le
    rw [this.deriv_eq, deriv_const]
  have hd0 : ∀ t < 1, deriv θ t = 0 := fun t ht ↦ by
    have : θ =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs using h0 s hs.le
    rw [this.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hs.continuous_deriv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (by simp))
  refine ⟨θ, C, hC0, hs, fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    h0, h1, fun t ↦ ?_, hd1⟩
  by_cases ht : t ∈ Icc (1 : ℝ) 2
  · exact hC t ht
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [hd0 t ht, abs_zero]; exact hC0
    · rw [hd1 t ht, abs_zero]; exact hC0

/-- **Extension by zero across a Lipschitz graph**: for `f ∈ BV({h > 0})`, `f 1_{h > 0}` is in
`BV(E)`. -/
theorem exists_variation_indicator_epigraph_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {h : E → ℝ} {e : E} {K : ℝ≥0} (hK : LipschitzWith K h), IsGraphFun h e →
      ∀ {f : E → ℝ}, MemBV (epigraph hK.continuous) f →
        variation (⊤ : Opens E) ((epigraph hK.continuous : Set E).indicator f) ≤
          ENNReal.ofReal (1 + C * K * ‖e‖) * variation (epigraph hK.continuous) f := by
  obtain ⟨θ, C, hC0, hθ, hθ01, hθ0, hθ1, hθC, hθ'⟩ := exists_smooth_step
  refine ⟨3 * C, by positivity, fun {h e K} hK hh {f} hf ↦ ?_⟩
  have hc := hK.continuous
  set Ω := epigraph hK.continuous with hΩ
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hV : variation Ω f ≠ ∞ := hf.2.ne
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  have hfi : Integrable ((Ω : Set E).indicator f) := (integrable_indicator_iff hΩm).2 hf.1
  -- the smooth cutoffs
  have hcut : ∀ k : ℕ, ∃ η : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ tsupport η ⊆ Ω ∧ (∀ x, 3 / ((k : ℝ) + 1) ≤ h x → η x = 1) ∧
      (∀ x, ‖fderiv ℝ η x‖ ≤ C * K * ((k : ℝ) + 1)) ∧
      ∀ x, 3 / ((k : ℝ) + 1) ≤ h x → fderiv ℝ η x = 0 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨H, hHs, hHL, hHh⟩ := hK.exists_contDiff_approx (δ := 1 / (2 * ((k : ℝ) + 1)))
      (by positivity)
    have hH1 : ∀ x, ((k : ℝ) + 1) * h x - 1 / 2 ≤ ((k : ℝ) + 1) * H x ∧
        ((k : ℝ) + 1) * H x ≤ ((k : ℝ) + 1) * h x + 1 / 2 := fun x ↦ by
      have h1 := abs_le.1 (hHh x)
      have h2 : ((k : ℝ) + 1) * (1 / (2 * ((k : ℝ) + 1))) = 1 / 2 := by field_simp
      constructor <;> nlinarith [h1.1, h1.2]
    have h3 : ∀ x, 3 / ((k : ℝ) + 1) ≤ h x → 2 < ((k : ℝ) + 1) * H x := fun x hx ↦ by
      rw [div_le_iff₀ hk] at hx
      have := (hH1 x).1; linarith
    have hηs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x ↦ θ (((k : ℝ) + 1) * H x) :=
      hθ.comp (contDiff_const.mul hHs)
    have hfd : ∀ x, fderiv ℝ (fun x ↦ θ (((k : ℝ) + 1) * H x)) x =
        deriv θ (((k : ℝ) + 1) * H x) • (((k : ℝ) + 1) • fderiv ℝ H x) := fun x ↦ by
      have h1 : HasFDerivAt (fun x ↦ ((k : ℝ) + 1) * H x) (((k : ℝ) + 1) • fderiv ℝ H x) x :=
        ((hHs.differentiable (by simp)) x).hasFDerivAt.const_mul _
      exact (((hθ.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x h1).fderiv
    refine ⟨fun x ↦ θ (((k : ℝ) + 1) * H x), hηs, fun x ↦ hθ01 _, ?_, fun x hx ↦
      hθ1 _ (h3 x hx).le, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · have hcl : IsClosed {x | 1 ≤ ((k : ℝ) + 1) * H x} :=
        isClosed_le continuous_const (continuous_const.mul hHs.continuous)
      refine (closure_minimal (fun x hx ↦ ?_) hcl).trans fun x hx ↦ ?_
      · by_contra hcon
        exact hx (hθ0 _ (not_le.1 hcon).le)
      · have h1 : 1 ≤ ((k : ℝ) + 1) * H x := hx
        have h2 : 0 < ((k : ℝ) + 1) * h x := by linarith [(hH1 x).2]
        exact pos_of_mul_pos_right h2 hk.le
    · rw [hfd, norm_smul, norm_smul, Real.norm_of_nonneg hk.le, Real.norm_eq_abs]
      have h1 := norm_fderiv_le_of_lipschitz ℝ hHL (x₀ := x)
      calc |deriv θ (((k : ℝ) + 1) * H x)| * (((k : ℝ) + 1) * ‖fderiv ℝ H x‖)
          ≤ C * (((k : ℝ) + 1) * K) := by gcongr; exact hθC _
        _ = C * K * ((k : ℝ) + 1) := by ring
    · rw [hfd, hθ' _ (h3 x hx), zero_smul]
  choose η hηs hη01 hηt hη1 hηd hηd0 using hcut
  set V := (variation Ω f).toReal with hVdef
  -- the bound for each cutoff
  have hk : ∀ k, ∫ x, (Ω : Set E).indicator f x * (η k x * divCLM Φ x) ≤
      (1 + 3 * C * K * ‖e‖) * V := by
    intro k
    set Ψ : 𝓓((⊤ : Opens E), E) := smulSmooth (η k) (hηs k) Φ with hΨ
    have hΨn : ∀ x, ‖Ψ x‖ ≤ 1 := fun x ↦ by
      rw [hΨ, smulSmooth_apply, norm_smul, Real.norm_of_nonneg (hη01 k x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hη01 k x).2).trans (hΦ x)
    have hΨs : tsupport Ψ ⊆ Ω := by
      refine (closure_mono fun x hx ↦ ?_).trans (hηt k)
      exact left_ne_zero_of_smul hx
    have hA := integral_mul_divCLM_le_of_tsupport_subset (Ω := ⊤) (Ω' := Ω) hV Ψ hΨs
      zero_le_one hΨn
    rw [one_mul] at hA
    have hdiv : ∀ x, divCLM Ψ x = η k x * divCLM Φ x + fderiv ℝ (η k) x (Φ x) :=
      divCLM_smulSmooth (η k) (hηs k) Φ
    set S := {x | 0 < h x ∧ h x < 3 / ((k : ℝ) + 1)} with hS
    have hSm : MeasurableSet S := measurableSet_strip hc 0 _
    have hηc : Continuous fun x ↦ fderiv ℝ (η k) x (Φ x) :=
      ((hηs k).continuous_fderiv (by simp)).clm_apply Φ.continuous
    have hbd : ∀ x, ‖fderiv ℝ (η k) x (Φ x)‖ ≤ C * K * ((k : ℝ) + 1) := fun x ↦ by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      calc ‖fderiv ℝ (η k) x‖ * ‖Φ x‖ ≤ (C * K * ((k : ℝ) + 1)) * 1 := by
            gcongr
            · exact hηd k x
            · exact hΦ x
        _ = _ := mul_one _
    have hI2 : Integrable fun x ↦ (Ω : Set E).indicator f x * fderiv ℝ (η k) x (Φ x) :=
      hfi.mul_bdd hηc.aestronglyMeasurable (ae_of_all _ hbd)
    have hdc : Continuous fun x ↦ divCLM Φ x := (divCLM Φ).continuous
    obtain ⟨M, hM⟩ := (divCLM Φ).hasCompactSupport.exists_bound_of_continuous hdc
    have hI1 : Integrable fun x ↦ (Ω : Set E).indicator f x * (η k x * divCLM Φ x) := by
      refine hfi.mul_bdd (c := M) ((hηs k).continuous.mul hdc).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hη01 k x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hη01 k x).2).trans (hM x)
    have heq : ∫ x, f x * divCLM Ψ x = (∫ x, (Ω : Set E).indicator f x * (η k x * divCLM Φ x)) +
        ∫ x, (Ω : Set E).indicator f x * fderiv ℝ (η k) x (Φ x) := by
      rw [← integral_add hI1 hI2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      beta_reduce
      rw [← mul_add, ← hdiv]
      by_cases hx : x ∈ (Ω : Set E)
      · rw [indicator_of_mem hx]
      · rw [divCLM_eq_zero_of_notMem_tsupport Ψ fun h' ↦ hx (hΨs h'), mul_zero, mul_zero]
    have hstrip : -(∫ x, (Ω : Set E).indicator f x * fderiv ℝ (η k) x (Φ x)) ≤
        3 * C * K * ‖e‖ * V := by
      have h1 : ‖∫ x, (Ω : Set E).indicator f x * fderiv ℝ (η k) x (Φ x)‖ₑ ≤
          ENNReal.ofReal (C * K * ((k : ℝ) + 1)) * ∫⁻ x in S, ‖f x‖ₑ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hSm]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ (Ω : Set E) from hx.1), eNorm_mul,
            mul_comm]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hbd x)
        · rw [indicator_of_notMem hx]
          by_cases hxΩ : x ∈ (Ω : Set E)
          · have h3 : 3 / ((k : ℝ) + 1) ≤ h x := not_lt.1 fun h' ↦ hx ⟨hxΩ, h'⟩
            rw [hηd0 k x h3]; simp
          · rw [indicator_of_notMem hxΩ]; simp
      have h2 := h1.trans (mul_le_mul_right (hf.lintegral_strip_le hc hh (3 / ((k : ℝ) + 1))) _)
      have h4 : ENNReal.ofReal (C * K * ((k : ℝ) + 1)) * (ENNReal.ofReal (3 / ((k : ℝ) + 1)) *
          (‖e‖ₑ * variation Ω f)) = ENNReal.ofReal (3 * C * K * ‖e‖ * V) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← hVdef]
        field_simp
      rw [h4, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
      exact (neg_le_abs _).trans h2
    rw [heq] at hA
    linarith
  -- passage to the limit
  have hlim : Tendsto (fun k : ℕ ↦ ∫ x, (Ω : Set E).indicator f x * (η k x * divCLM Φ x)) atTop
      (𝓝 (∫ x, (Ω : Set E).indicator f x * divCLM Φ x)) := by
    have hdc : Continuous fun x ↦ divCLM Φ x := (divCLM Φ).continuous
    obtain ⟨M, hM⟩ := (divCLM Φ).hasCompactSupport.exists_bound_of_continuous hdc
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(Ω : Set E).indicator f x‖ * M)
      (fun k ↦ hfi.1.mul ((hηs k).continuous.mul hdc).aestronglyMeasurable) (hfi.norm.mul_const M)
      (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (hη01 k x).1]
      gcongr
      exact (mul_le_of_le_one_left (norm_nonneg _) (hη01 k x).2).trans (hM x)
    · by_cases hx : x ∈ (Ω : Set E)
      · refine tendsto_const_nhds.congr' ?_
        have h3 : Tendsto (fun k : ℕ ↦ 3 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (3 * 0)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3
        rw [mul_zero] at h3
        filter_upwards [h3.eventually_lt_const (show 0 < h x from hx)] with k hk'
        rw [hη1 k x (by rw [mul_one_div] at hk'; exact hk'.le), one_mul]
      · simp [indicator_of_notMem hx]
  have hfin := le_of_tendsto' hlim hk
  calc ENNReal.ofReal (∫ x, (Ω : Set E).indicator f x * divCLM Φ x)
      ≤ ENNReal.ofReal ((1 + 3 * C * K * ‖e‖) * V) := ENNReal.ofReal_le_ofReal hfin
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), hVdef, ENNReal.ofReal_toReal hV]

end BV
