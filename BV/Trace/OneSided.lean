/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.FedererVolpert

/-!
# One-sided traces of `BV` functions on the boundary of a set of finite perimeter

`f` has the trace `a` at `x` from inside `A` if `r⁻ⁿ ∫_{A ∩ B_r(x)} |f - a| → 0`.

Let `A` have finite perimeter in `Ω` and let `f 1_A ∈ BV(Ω)`. Then the trace `tr f` from inside `A`
exists at `μH[n-1]`-a.e. point of the essential boundary `Ω ∩ S_{1_A}` of `A` (which agrees with the
reduced boundary up to a null set), is integrable, and
`D(f 1_A) = c (tr f) ν_A μH[n-1]` there. The theorem is an application of the theorem of Federer and
Vol'pert to `f 1_A`: at a jump point of `f 1_A` in the boundary of `A` the normals of `f 1_A` and
`1_A` are parallel, and the limit of `f 1_A` from outside `A` is zero.

## Main declarations

* `HasTrace A f x a`, `traceOn A f x`, `HasTrace.unique`,
  `hasTrace_of_tendsto` (continuous functions); `hasTrace_iff`, `hasTrace_iff_setAverage`: the
  definition in terms of integrals and averages.
* `MemBV.ae_hasTrace`: existence of the trace, and its relation to the jump of `f 1_A`.
* `MemBV.varPush_restrict_trace`: `|D(f 1_A)| = c |tr f| μH[n-1]` on the essential boundary.
* `MemBV.integrableOn_traceOn`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- `f` has the trace `a` at `x` from inside `A`: `⨍_{B_r(x)} 1_A |f - a| → 0`. -/
def HasTrace (A : Set E) (f : E → ℝ) (x : E) (a : ℝ) : Prop :=
  HasApproxLimitVec (A.indicator fun y ↦ f y - a) x 0

theorem hasTrace_iff {A : Set E} (hA : MeasurableSet A) {f : E → ℝ} {x : E} {a : ℝ} :
    HasTrace A f x a ↔ Tendsto (fun r : ℝ ↦
      (volume.real (closedBall x r))⁻¹ * ∫ y in A ∩ closedBall x r, |f y - a|) (𝓝[>] 0) (𝓝 0) := by
  have h : ∀ r : ℝ, ⨍ y in closedBall x r, ‖A.indicator (fun y ↦ f y - a) y - 0‖ =
      (volume.real (closedBall x r))⁻¹ * ∫ y in A ∩ closedBall x r, |f y - a| := fun r ↦ by
    rw [setAverage_eq, smul_eq_mul]
    congr 1
    rw [← Measure.restrict_restrict hA, ← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    beta_reduce
    rw [sub_zero, norm_indicator_eq_indicator_norm]
    rfl
  rw [HasTrace, HasApproxLimitVec, tendsto_congr h]

/-- `HasTrace A f x a` as a limit of averages over balls: `⨍_{B_r(x)} 1_A |f - a| → 0`. -/
theorem hasTrace_iff_setAverage {A : Set E} {f : E → ℝ} {x : E} {a : ℝ} :
    HasTrace A f x a ↔ Tendsto (fun r : ℝ ↦
      ⨍ y in closedBall x r, A.indicator (fun y ↦ |f y - a|) y) (𝓝[>] 0) (𝓝 0) := by
  rw [HasTrace, HasApproxLimitVec]
  refine tendsto_congr fun r ↦ ?_
  congr 1
  funext y
  by_cases hy : y ∈ A <;> simp [hy]

theorem hasTrace_indicator_iff {A : Set E} {f : E → ℝ} {x : E} {a : ℝ} :
    HasTrace A (A.indicator f) x a ↔ HasTrace A f x a := by
  have : (A.indicator fun y ↦ A.indicator f y - a) = A.indicator fun y ↦ f y - a := by
    funext y
    by_cases hy : y ∈ A <;> simp [hy]
  rw [HasTrace, this, HasTrace]

/-- The trace is unique at points where `A` has positive upper density. -/
theorem HasTrace.unique [Nontrivial E] {A : Set E} (hA : MeasurableSet A) {f : E → ℝ} {x : E}
    (hf : IntegrableNear (A.indicator f) x) (hx : ¬ HasDensity 0 A x) {a b : ℝ}
    (ha : HasTrace A f x a) (hb : HasTrace A f x b) : a = b := by
  by_contra hne
  refine hx ?_
  have hd : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hne)
  have hlim : Tendsto (fun r : ℝ ↦ |a - b|⁻¹ *
      ((⨍ y in closedBall x r, ‖A.indicator (fun y ↦ f y - a) y - 0‖) +
        ⨍ y in closedBall x r, ‖A.indicator (fun y ↦ f y - b) y - 0‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Tendsto.add ha hb).const_mul (|a - b|⁻¹)
  refine squeeze_zero' (Eventually.of_forall fun r ↦
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hlim
  filter_upwards [hf, self_mem_nhdsWithin] with r hr hr0
  have hV : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr0).ne' measure_closedBall_lt_top.ne
  have hI : ∀ c : ℝ, IntegrableOn (fun y ↦ ‖A.indicator (fun y ↦ f y - c) y - 0‖)
      (closedBall x r) := fun c ↦ by
    refine integrableOn_norm_sub_closedBall ?_ 0
    have h1 : A.indicator (fun y ↦ f y - c) = A.indicator f - A.indicator fun _ ↦ c := by
      funext y
      by_cases hy : y ∈ A <;> simp [hy]
    rw [h1]
    exact hr.sub ((integrableOn_const measure_closedBall_lt_top.ne).indicator hA)
  rw [← volRatio_eq_closedBall A x r, ratioD, ← setAverage_add' (hI a) (hI b), setAverage_eq,
    smul_eq_mul, div_eq_mul_inv, ← mul_assoc, mul_comm _ (volume.real (closedBall x r))⁻¹,
    mul_assoc, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hV.le)
  rw [← div_eq_inv_mul, le_div_iff₀ hd]
  have h2 : (volume (A ∩ closedBall x r)).toReal * |a - b| =
      ∫ y in closedBall x r, A.indicator (fun _ ↦ |a - b|) y := by
    rw [integral_indicator hA, Measure.restrict_restrict hA, setIntegral_const, smul_eq_mul]
    rfl
  rw [h2]
  refine setIntegral_mono ((integrableOn_const measure_closedBall_lt_top.ne).indicator hA)
    ((hI a).add (hI b)) fun y ↦ ?_
  by_cases hy : y ∈ A
  · simp only [indicator_of_mem hy, sub_zero, Real.norm_eq_abs]
    calc |a - b| = |(f y - b) - (f y - a)| := by congr 1; ring
      _ ≤ |f y - b| + |f y - a| := abs_sub _ _
      _ = _ := add_comm _ _
  · simp [indicator_of_notMem hy]

/-- If `f` has the limit `a` at `x` within `A`, then `a` is the trace of `f`. -/
theorem hasTrace_of_tendsto [Nontrivial E] {A : Set E} (hA : MeasurableSet A) {f : E → ℝ} {x : E}
    {a : ℝ} (h : Tendsto f (𝓝[A] x) (𝓝 a)) : HasTrace A f x a := by
  rw [hasTrace_iff hA, Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.1 h) (ε / 2) (by positivity)
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhdsWithin_iff.1 h1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
  have hV : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne
  have hfin : volume (A ∩ closedBall x r) < ∞ :=
    (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top
  have h2 : ‖∫ y in A ∩ closedBall x r, |f y - a|‖ ≤ ε / 2 * volume.real (A ∩ closedBall x r) := by
    refine norm_setIntegral_le_of_norm_le_const hfin fun y hy ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    exact (hRs ⟨closedBall_subset_ball hrR hy.2, hy.1⟩ : dist (f y) a < ε / 2).le
  have h3 : volume.real (A ∩ closedBall x r) ≤ volume.real (closedBall x r) :=
    measureReal_mono inter_subset_right measure_closedBall_lt_top.ne
  rw [dist_zero_right, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hV.le), ← div_eq_inv_mul,
    div_lt_iff₀ hV]
  nlinarith

/-- The trace of `f` at `x` from inside `A` (`0` if it does not exist). -/
def traceOn (A : Set E) (f : E → ℝ) (x : E) : ℝ :=
  open Classical in if h : ∃ a, HasTrace A f x a then h.choose else 0

theorem hasTrace_traceOn {A : Set E} {f : E → ℝ} {x : E} (h : ∃ a, HasTrace A f x a) :
    HasTrace A f x (traceOn A f x) := by
  rw [traceOn, dite_eq_left h]
  exact h.choose_spec

theorem HasTrace.traceOn_eq [Nontrivial E] {A : Set E} (hA : MeasurableSet A) {f : E → ℝ} {x : E}
    (hf : IntegrableNear (A.indicator f) x) (hx : ¬ HasDensity 0 A x) {a : ℝ}
    (ha : HasTrace A f x a) : traceOn A f x = a :=
  (hasTrace_traceOn ⟨a, ha⟩).unique hA hf hx ha

/-- On a half ball where `A` has density zero, the limit of a function supported in `A` is zero. -/
theorem eq_zero_of_halfBall_density_zero [Nontrivial E] {A : Set E} (hA : MeasurableSet A)
    {g : E → ℝ} {x : E} (hg : IntegrableNear g x) (hgA : ∀ y ∉ A, g y = 0) {ν : E →L[ℝ] ℝ}
    (hν : ν ≠ 0) (hd : Tendsto (ratioD (fun r ↦ halfBall x ν r) A) (𝓝[>] 0) (𝓝 0)) {z : ℝ}
    (hz : HasApproxLimitHalfVec g x ν z) : z = 0 := by
  have hG := goodFam_halfBall hν x
  have h1 : Tendsto (fun r ↦ |z| * ratioD (fun r ↦ halfBall x ν r) Aᶜ r) (𝓝[>] 0)
      (𝓝 (|z| * (1 - 0))) := by
    refine Tendsto.const_mul _ ((tendsto_const_nhds.sub hd).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr using (ratioD_compl hG hA hr).symm
  have h2 : |z| * (1 - 0) ≤ 0 := by
    refine le_of_tendsto_of_tendsto h1 hz ?_
    filter_upwards [hg, self_mem_nhdsWithin] with r hr hr0
    obtain ⟨hm, h0, hfin⟩ := hG r hr0
    have hV : 0 < volume.real (halfBall x ν r) := ENNReal.toReal_pos h0.ne' hfin.ne
    have hI := (integrableOn_norm_sub_closedBall hr z).mono_set (halfBall_subset x ν r)
    rw [setAverage_eq, smul_eq_mul, ratioD, ← mul_div_assoc, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hV.le)
    have h3 : |z| * (volume (Aᶜ ∩ halfBall x ν r)).toReal =
        ∫ y in halfBall x ν r, Aᶜ.indicator (fun _ ↦ |z|) y := by
      rw [integral_indicator hA.compl, Measure.restrict_restrict hA.compl, setIntegral_const,
        smul_eq_mul, mul_comm]
      rfl
    rw [h3]
    refine setIntegral_mono ((integrableOn_const hfin.ne).indicator hA.compl) hI fun y ↦ ?_
    by_cases hy : y ∈ A
    · rw [indicator_of_notMem (by simpa using hy)]; exact norm_nonneg _
    · rw [indicator_of_mem (show y ∈ Aᶜ from hy), hgA y hy]; simp
  rw [sub_zero, mul_one] at h2
  exact abs_eq_zero.1 (le_antisymm h2 (abs_nonneg z))

section FinitePerimeter

variable {A : Set E} (hA : MeasurableSet A) (hAf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
  {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)

include hA hAf hp

/-- `1_A` has the limits `1` and `0` on the two sides of the reduced boundary. -/
theorem hasApproxLimitHalfVec_indicator_of_mem_reducedBoundary {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    IsApproxJump (A.indicator fun _ ↦ (1 : ℝ)) x 1 0
      (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) ∧
    Tendsto (ratioD (fun r ↦ halfBall x
      (-reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) r) A) (𝓝[>] 0) (𝓝 0) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set ν := reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x with hν
  have hν1 : ‖ν‖ = 1 := norm_reducedNormal hx
  have hν0 := ne_zero_of_norm_eq_one hν1
  have h1 : Tendsto (ratioD (fun r ↦ halfBall x ν r) A) (𝓝[>] 0) (𝓝 1) :=
    tendsto_halfBall_density_one hA hAf hx hp
  have h0 : Tendsto (ratioD (fun r ↦ halfBall x (-ν) r) A) (𝓝[>] 0) (𝓝 0) :=
    tendsto_halfBall_density_zero hA hAf hx hp
  have hm : Measurable (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA
  have hM : ∀ y, |A.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ A <;> simp [hy]
  refine ⟨⟨hν1, one_ne_zero, ?_, ?_⟩, h0⟩
  · refine tendsto_setAverage_abs_of_density (goodFam_halfBall hν0 x) hm hM 1 fun ε hε ↦ ?_
    refine tendsto_ratioD_mono_zero (goodFam_halfBall hν0 x) (S := Aᶜ) (fun y hy ↦ ?_)
      (tendsto_ratioD_compl (goodFam_halfBall hν0 x) hA h1)
    intro hyA
    have h3 : ε < |A.indicator (fun _ ↦ (1 : ℝ)) y - 1| := hy
    rw [indicator_of_mem hyA, sub_self, abs_zero] at h3
    exact lt_asymm h3 hε
  · refine tendsto_setAverage_abs_of_density (goodFam_halfBall (neg_ne_zero.2 hν0) x) hm hM 0
      fun ε hε ↦ ?_
    refine tendsto_ratioD_mono_zero (goodFam_halfBall (neg_ne_zero.2 hν0) x) (S := A)
      (fun y hy ↦ ?_) h0
    by_contra hyA
    have h3 : ε < |A.indicator (fun _ ↦ (1 : ℝ)) y - 0| := hy
    rw [indicator_of_notMem hyA, sub_self, abs_zero] at h3
    exact lt_asymm h3 hε

/-- At `μH[n-1]`-a.e. point of the essential boundary `S_{1_A}`, `x` is in the reduced boundary and
the normal is the polar density of `D1_A`. -/
theorem ae_mem_reducedBoundary_of_mem_approxDiscSet :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) →
      x ∈ approxDiscSet (A.indicator fun _ ↦ (1 : ℝ)) →
        x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) ∧
          reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x =
            polarExt Ω (A.indicator fun _ ↦ (1 : ℝ)) x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hm : Measurable (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA
  filter_upwards [hAf.hausdorff_approxDiscSet_diff_weakDiscSet hm hp,
    hAf.ae_weakDiscSet_of_ae_varPush hm hp hAf.ae_mem_reducedBoundary_varPush] with x h1 h2 hxΩ hxS
  exact h2 hxΩ (h1 hxΩ hxS)

variable {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω (A.indicator f))

include hf hfBV

/-- **Existence of the trace.** At `μH[n-1]`-a.e. point of the essential boundary of `A`, `f` has a
trace `a` from inside `A`, and the jump of `g = f 1_A` is given by `(g⁺ - g⁻) ν_g = a ν_A`, where
the left-hand side is zero if `g` has an approximate limit. -/
theorem MemBV.ae_hasTrace :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) →
      x ∈ approxDiscSet (A.indicator fun _ ↦ (1 : ℝ)) →
        HasTrace A f x (traceOn A f x) ∧
        |traceOn A f x| = ((Ω : Set E) ∩ approxDiscSet (A.indicator f)).indicator
          (fun x ↦ apLimsup (A.indicator f) x - apLiminf (A.indicator f) x) x ∧
        |traceOn A f x| • polarExt Ω (A.indicator f) x =
          traceOn A f x • polarExt Ω (A.indicator fun _ ↦ (1 : ℝ)) x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hm : Measurable (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA
  set g := A.indicator f with hg
  have hgm : Measurable g := hf.indicator hA
  have hgA : ∀ y ∉ A, g y = 0 := fun y hy ↦ indicator_of_notMem hy _
  filter_upwards [ae_mem_reducedBoundary_of_mem_approxDiscSet hA hAf hp,
    hfBV.ae_isApproxJump hgm hp, hfBV.ae_polarExt_eq_or_eq_neg hgm hp hm hAf]
    with x h1 h2 h3 hxΩ hxS
  obtain ⟨hxR, hνeq⟩ := h1 hxΩ hxS
  obtain ⟨hJA, hd0⟩ := hasApproxLimitHalfVec_indicator_of_mem_reducedBoundary hA hAf hp hxR
  rw [hνeq] at hJA hd0
  set ν := polarExt Ω (A.indicator fun _ ↦ (1 : ℝ)) x with hν
  have hν0 := ne_zero_of_norm_eq_one hJA.1
  have hIg := integrableNear_of_mem hfBV.1 hxΩ
  have hIA := integrableNear_of_mem hAf.1 hxΩ
  have hdens : ¬ HasDensity 0 A x :=
    not_hasDensity_zero_of_half (hasDensity_half_of_mem_reducedBoundary hA hAf hxR hp)
  -- one-sided limits of `g` give the trace
  have key : ∀ a : ℝ, HasApproxLimitHalfVec g x ν a → HasApproxLimitHalfVec g x (-ν) 0 →
      HasTrace A f x (traceOn A f x) ∧ traceOn A f x = a := by
    intro a ha ha0
    have hlip : LipschitzWith ‖a‖₊ fun t : ℝ ↦ -(a * t) := by
      refine LipschitzWith.of_dist_le_mul fun s t ↦ le_of_eq ?_
      rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← abs_mul, ← abs_neg]
      congr 1; ring
    have hI1 : IntegrableNear ((fun t : ℝ ↦ -(a * t)) ∘ A.indicator fun _ ↦ (1 : ℝ)) x := by
      filter_upwards [hIA] with r hr using (hr.const_mul a).neg
    have e : (A.indicator fun y ↦ f y - a) =
        g + (fun t : ℝ ↦ -(a * t)) ∘ A.indicator fun _ ↦ (1 : ℝ) := by
      funext y
      by_cases hy : y ∈ A <;> simp [hg, hy, sub_eq_add_neg]
    have hp1 := ha.add hIg hI1 (hJA.3.comp_lipschitz hIA hlip)
    have hp2 := ha0.add hIg hI1 (hJA.4.comp_lipschitz hIA hlip)
    rw [← e] at hp1 hp2
    have hI2 : IntegrableNear (A.indicator fun y ↦ f y - a) x := by
      rw [e]; filter_upwards [hIg, hI1] with r h h' using h.add h'
    have ht : HasTrace A f x a := by
      refine HasApproxLimitHalfVec.hasApproxLimitVec hI2 hν0 ?_ ?_
      · simpa using hp1
      · simpa using hp2
    exact ⟨hasTrace_traceOn ⟨a, ht⟩, ht.traceOn_eq hA hIg hdens⟩
  have hzero : ∀ {z : ℝ}, HasApproxLimitHalfVec g x (-ν) z → z = 0 := fun hz ↦
    eq_zero_of_halfBall_density_zero hA hIg hgA (neg_ne_zero.2 hν0) hd0 hz
  by_cases hxg : x ∈ approxDiscSet g
  · rw [indicator_of_mem (show x ∈ (Ω : Set E) ∩ approxDiscSet g from ⟨hxΩ, hxg⟩)]
    obtain ⟨hJ, hlt⟩ := h2 hxΩ hxg
    rcases h3 hxΩ hxg hxS with h4 | h4
    · rw [h4] at hJ ⊢
      have h5 := hzero hJ.4
      obtain ⟨h6, h7⟩ := key _ hJ.3 (by rw [← h5]; exact hJ.4)
      refine ⟨h6, ?_, ?_⟩
      · rw [h7, h5, sub_zero, abs_of_pos (by rw [← h5]; exact hlt)]
      · rw [h7, abs_of_pos (by rw [← h5]; exact hlt)]
    · rw [h4] at hJ ⊢
      have h5 := hzero hJ.3
      have h8 := hJ.4
      rw [neg_neg] at h8
      obtain ⟨h6, h7⟩ := key _ h8 (by rw [← h5]; exact hJ.3)
      have h9 : apLiminf g x < 0 := by rw [← h5]; exact hlt
      refine ⟨h6, ?_, ?_⟩
      · rw [h7, h5, zero_sub, abs_of_neg h9]
      · rw [h7, abs_of_neg h9, smul_neg, neg_smul, neg_neg]
  · rw [indicator_of_notMem (show x ∉ (Ω : Set E) ∩ approxDiscSet g from fun h ↦ hxg h.2)]
    obtain ⟨z, hz⟩ : ∃ z, HasApproxLimitVec g x z := not_not.1 hxg
    have hz0 := hzero (hz.half hIg (neg_ne_zero.2 hν0))
    rw [hz0] at hz
    obtain ⟨h6, h7⟩ := key 0 (hz.half hIg hν0) (hz.half hIg (neg_ne_zero.2 hν0))
    exact ⟨h6, by rw [h7, abs_zero], by rw [h7, abs_zero, zero_smul, zero_smul]⟩

/-- **`|D(f 1_A)| = c |tr f| μH[n-1]` on the essential boundary of `A`.** -/
theorem MemBV.varPush_restrict_trace :
    (varPush Ω (A.indicator f)).restrict
        ((Ω : Set E) ∩ approxDiscSet (A.indicator fun _ ↦ (1 : ℝ))) =
      (ENNReal.ofReal (gaussGreenConst E) • μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict
        ((Ω : Set E) ∩ approxDiscSet (A.indicator fun _ ↦ (1 : ℝ)))).withDensity
          fun x ↦ ‖traceOn A f x‖ₑ := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hm : Measurable (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA
  have hae := MemBV.ae_hasTrace hA hAf hp hf hfBV
  set g := A.indicator f with hg
  have hgm : Measurable g := hf.indicator hA
  set S := (Ω : Set E) ∩ approxDiscSet (A.indicator fun _ ↦ (1 : ℝ)) with hS
  have hSm : MeasurableSet S := hAf.measurableSet_inter_approxDiscSet
  set W := (Ω : Set E) ∩ weakDiscSet g with hW
  have hWm : MeasurableSet W := Ω.isOpen.measurableSet.inter (measurableSet_weakDiscSet hgm)
  have hσ := hAf.sigmaFinite_restrict_approxDiscSet hm hp
  refine Measure.ext fun B hB ↦ ?_
  have hBS := hB.inter hSm
  rw [Measure.restrict_apply hB, withDensity_apply _ hB, Measure.restrict_smul,
    Measure.restrict_restrict hB, lintegral_smul_measure]
  -- `|Dg|` lives on `W`
  have h0 : varPush Ω g ((B ∩ S) \ W) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null
      (hfBV.varPush_diff_approxDiscSet_eq_zero hgm hp hSm hσ)
      (hfBV.varPush_approxDiscSet_diff hgm hp))
    by_cases hxg : x ∈ approxDiscSet g
    · exact Or.inr ⟨hxg, fun h ↦ hx.2 ⟨hx.1.2.1, h⟩⟩
    · exact Or.inl ⟨hx.1.2, hxg⟩
  have h1 : varPush Ω g (B ∩ S) = varPush Ω g ((B ∩ S) ∩ W) := by
    rw [← measure_inter_add_sdiff (B ∩ S) hWm, h0, add_zero]
  have h2 := congrArg (fun m : Measure E ↦ m univ)
    (hfBV.varPush_restrict_weakDiscSet hgm hp (hBS.inter hWm) inter_subset_right)
  simp only [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_smul_measure] at h2
  rw [h1, h2]
  congr 1
  rw [inter_comm (B ∩ S) W, ← setLIntegral_indicator hWm]
  refine setLIntegral_congr_fun_ae hBS ?_
  filter_upwards [hae, hfBV.hausdorff_approxDiscSet_diff_weakDiscSet hgm hp] with x h3 h4 hx
  obtain ⟨-, h5, -⟩ := h3 hx.2.1 hx.2.2
  rw [← ofReal_norm, Real.norm_eq_abs, h5]
  by_cases hxg : x ∈ approxDiscSet g
  · rw [indicator_of_mem (show x ∈ W from ⟨hx.2.1, h4 hx.2.1 hxg⟩),
      indicator_of_mem (show x ∈ (Ω : Set E) ∩ approxDiscSet g from ⟨hx.2.1, hxg⟩)]
    rfl
  · rw [indicator_of_notMem fun h : x ∈ W ↦ hxg (weakDiscSet_subset hfBV.1 h),
      indicator_of_notMem fun h : x ∈ (Ω : Set E) ∩ approxDiscSet g ↦ hxg h.2, ENNReal.ofReal_zero]

/-- The trace is integrable on the essential boundary. -/
theorem MemBV.integrableOn_traceOn :
    IntegrableOn (traceOn A f) ((Ω : Set E) ∩ approxDiscSet (A.indicator fun _ ↦ (1 : ℝ)))
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hm : Measurable (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA
  have hae := MemBV.ae_hasTrace hA hAf hp hf hfBV
  have hfin := MemBV.varPush_restrict_trace hA hAf hp hf hfBV
  set g := A.indicator f with hg
  have hgm : Measurable g := hf.indicator hA
  set S := (Ω : Set E) ∩ approxDiscSet (A.indicator fun _ ↦ (1 : ℝ)) with hS
  have hSm : MeasurableSet S := hAf.measurableSet_inter_approxDiscSet
  set D := (Ω : Set E) ∩ approxDiscSet g with hD
  have hDm : MeasurableSet D := hfBV.measurableSet_inter_approxDiscSet
  set J := D.indicator fun x ↦ apLimsup g x - apLiminf g x with hJ
  have hJm : Measurable J := ((measurable_apLimsup hgm).sub (measurable_apLiminf hgm)).indicator hDm
  -- the trace is `(J ν_g, ν_A)` for the inner product on the dual space
  set N := polarExt Ω (A.indicator fun _ ↦ (1 : ℝ)) with hN
  have hmeas : AEStronglyMeasurable (traceOn A f)
      (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict S)
      := by
    have h1 : Measurable fun x ↦ inner ℝ ((InnerProductSpace.toDual ℝ E).symm (N x))
        ((InnerProductSpace.toDual ℝ E).symm (J x • polarExt Ω g x)) :=
      Measurable.inner ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
          hAf.measurable_polarExt)
        ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
          (hJm.smul hfBV.measurable_polarExt))
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hSm, ae_restrict_of_ae
      (ae_mem_reducedBoundary_of_mem_approxDiscSet hA hAf hp)] with x h2 h3 h4
    obtain ⟨-, h5, h6⟩ := h2 h3.1 h3.2
    obtain ⟨h7, h8⟩ := h4 h3.1 h3.2
    have h9 : ‖N x‖ = 1 := by rw [hN, ← h8]; exact norm_reducedNormal h7
    have h10 : J x = |traceOn A f x| := h5.symm
    rw [h10, h6, map_smul, inner_smul_right, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map, h9, one_pow, mul_one]
  refine ⟨hmeas, ?_⟩
  have h1 := congrArg (fun m : Measure E ↦ m univ) hfin
  simp only [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_smul_measure, smul_eq_mul] at h1
  by_contra hcon
  rw [HasFiniteIntegral, not_lt_top_iff] at hcon
  rw [hcon, ENNReal.mul_top (ENNReal.ofReal_pos.2 gaussGreenConst_pos).ne'] at h1
  exact measure_ne_top _ _ h1

end FinitePerimeter

end BV
