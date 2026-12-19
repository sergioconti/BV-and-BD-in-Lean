/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Trace.Boundary
import BV.Trace.OneSided

/-!
# The trace of a `BV` function on the boundary of a Lipschitz domain

Let `Ω` be a bounded Lipschitz domain and `f ∈ BV(Ω)`. Then at `μH[n-1]`-a.e. `x ∈ ∂Ω` there is
`tr f (x) = traceOn Ω f x` with `r⁻ⁿ ∫_{Ω ∩ B_r(x)} |f - tr f (x)| → 0`.
The extension by zero `f 1_Ω` is in `BV(E)`, with
`D(f 1_Ω) = Df ⌞ Ω + c (tr f) ν_Ω μH[n-1] ⌞ ∂Ω`,
where `ν_Ω` is the inner normal; tested with `ψ` this is the Gauss–Green formula. The trace operator
is bounded from `BV(Ω)` to `L¹(∂Ω)`.

## Main declarations

* `IsLipschitzDomain.ae_hasTrace`, `IsLipschitzDomain.integrableOn_trace`.
* `IsLipschitzDomain.traceOn_eq`: uniqueness of the trace on `∂Ω`.
* `IsLipschitzDomain.ae_tendsto_halfBall_density`: `ν_Ω` is the inner normal, `μH[n-1]`-a.e.
  on `∂Ω`.
* `IsLipschitzDomain.varPush_indicator_eq`: `|D(f 1_Ω)| = |Df| + c |tr f| μH[n-1] ⌞ ∂Ω`.
* `IsLipschitzDomain.exists_lintegral_trace_le`: `∫_{∂Ω} |tr f| ≤ C ‖f‖_{BV(Ω)}`.
* `IsLipschitzDomain.gaussGreen`.
* `IsLipschitzDomain.trace_add`, `IsLipschitzDomain.trace_smul`,
  `IsLipschitzDomain.trace_eq_of_tendsto`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem HasTrace.add {A : Set E} (hA : MeasurableSet A) {f g : E → ℝ} {x : E} {a b : ℝ}
    (hf : IntegrableNear (A.indicator f) x) (hg : IntegrableNear (A.indicator g) x)
    (ha : HasTrace A f x a) (hb : HasTrace A g x b) : HasTrace A (f + g) x (a + b) := by
  have hI : ∀ {f : E → ℝ} {a : ℝ}, IntegrableNear (A.indicator f) x →
      IntegrableNear (A.indicator fun y ↦ f y - a) x := fun {f a} h ↦ by
    filter_upwards [h] with r hr
    have h1 : A.indicator (fun y ↦ f y - a) = A.indicator f - A.indicator fun _ ↦ a := by
      funext y
      by_cases hy : y ∈ A <;> simp [hy]
    rw [h1]
    exact hr.sub ((integrableOn_const measure_closedBall_lt_top.ne).indicator hA)
  have e : (A.indicator fun y ↦ (f + g) y - (a + b)) =
      (A.indicator fun y ↦ f y - a) + A.indicator fun y ↦ g y - b := by
    funext y
    by_cases hy : y ∈ A
    · simp only [Pi.add_apply, indicator_of_mem hy]; ring
    · simp [hy]
  have hlim := Tendsto.add ha hb
  rw [add_zero] at hlim
  rw [HasTrace, e]
  refine squeeze_zero' (Eventually.of_forall fun r ↦ setAverage_norm_nonneg _ _ _) ?_ hlim
  filter_upwards [hI (a := a) hf, hI (a := b) hg] with r h1 h2
  rw [← setAverage_add' (integrableOn_norm_sub_closedBall h1 0)
    (integrableOn_norm_sub_closedBall h2 0)]
  refine setAverage_mono' (integrableOn_norm_sub_closedBall (h1.add h2) 0)
    ((integrableOn_norm_sub_closedBall h1 0).add (integrableOn_norm_sub_closedBall h2 0))
    fun y ↦ ?_
  rw [sub_zero, sub_zero, sub_zero]
  exact norm_add_le _ _

theorem HasTrace.const_mul {A : Set E} {f : E → ℝ} {x : E} {a : ℝ} (c : ℝ)
    (ha : HasTrace A f x a) : HasTrace A (fun y ↦ c * f y) x (c * a) := by
  have h := Tendsto.const_mul |c| ha
  rw [mul_zero] at h
  refine h.congr fun r ↦ ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ A
  · simp only [indicator_of_mem hy, sub_zero, Real.norm_eq_abs, ← abs_mul]
    congr 1; ring
  · simp [indicator_of_notMem hy]

/-- **Uniqueness of the trace** at the boundary of a Lipschitz domain: if `f` is integrable on `Ω`
and has the trace `a` at `x ∈ ∂Ω`, then `traceOn Ω f x = a`. -/
theorem IsLipschitzDomain.traceOn_eq [Nontrivial E] (hΩ : IsLipschitzDomain Ω) {f : E → ℝ}
    (hf : IntegrableOn f Ω) {x : E} (hx : x ∈ frontier (Ω : Set E)) {a : ℝ}
    (ha : HasTrace (Ω : Set E) f x a) : traceOn Ω f x = a := by
  have hI : Integrable ((Ω : Set E).indicator f) :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf
  exact ha.traceOn_eq Ω.isOpen.measurableSet (Eventually.of_forall fun _ ↦ hI.integrableOn)
    (hΩ.not_hasDensity_zero hx)

section Lipschitz

variable (hΩ : IsLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)

include hΩ hb hp

/-- The essential boundary of `Ω` is `∂Ω`, up to a null set. -/
theorem IsLipschitzDomain.approxDiscSet_ae_eq_frontier :
    ((((⊤ : Opens E) : Set E) ∩ approxDiscSet ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) : Set E))
      =ᵐ[μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]] frontier (Ω : Set E) := by
  have hBV := hΩ.memBV_indicator_one hb
  have hm := Ω.isOpen.measurableSet
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 (ae_mem_reducedBoundary_of_mem_approxDiscSet hm hBV hp))
    exact fun h ↦ hx.2 (reducedBoundary_subset_frontier hp hBV (h hx.1.1 hx.1.2).1)
  · refine measure_mono_null (fun x hx ↦ ?_)
      (hΩ.hausdorff_frontier_diff_reducedBoundary hb hp)
    refine ⟨hx.1, fun h ↦ hx.2 ⟨trivial, ?_⟩⟩
    exact mem_approxDiscSetVec_of_mem_jumpSetVec (integrableNear_of_mem hBV.1 trivial)
      ⟨_, _, _, (hasApproxLimitHalfVec_indicator_of_mem_reducedBoundary hm hBV hp h).1⟩

/-- **The inner normal of a bounded Lipschitz domain**: at `μH[n-1]`-a.e. `x ∈ ∂Ω`, the generalized
normal `ν = ν_Ω(x)` of `1_Ω` is a unit covector, and `Ω` has density `1` in the half balls
`B_r(x) ∩ {ν(y - x) > 0}` and density `0` in the half balls `B_r(x) ∩ {ν(y - x) < 0}`. -/
theorem IsLipschitzDomain.ae_tendsto_halfBall_density :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ frontier (Ω : Set E) →
      ‖reducedNormal ⊤ ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) x‖ = 1 ∧
      Tendsto (fun r : ℝ ↦ (volume ((Ω : Set E) ∩
        halfBall x (reducedNormal ⊤ ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) x) r)).toReal /
        (volume (halfBall x (reducedNormal ⊤ ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) x)
          r)).toReal) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r : ℝ ↦ (volume ((Ω : Set E) ∩
        halfBall x (-reducedNormal ⊤ ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) x) r)).toReal /
        (volume (halfBall x (-reducedNormal ⊤ ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) x)
          r)).toReal) (𝓝[>] 0) (𝓝 0) := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (hΩ.hausdorff_frontier_diff_reducedBoundary hb hp)
  simp only [mem_ofPred_eq, not_imp] at hx
  refine ⟨hx.1, fun hR ↦ hx.2 ?_⟩
  have hm := hΩ.memBV_indicator_one hb
  exact ⟨norm_reducedNormal hR, tendsto_halfBall_density_one Ω.isOpen.measurableSet hm hR hp,
    tendsto_halfBall_density_zero Ω.isOpen.measurableSet hm hR hp⟩

variable {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f)

include hf hfBV

/-- **Existence of the trace** at `μH[n-1]`-a.e. boundary point, with the relation to the jump of
`f 1_Ω`. -/
theorem IsLipschitzDomain.ae_hasTrace_aux :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ frontier (Ω : Set E) →
      HasTrace Ω f x (traceOn Ω f x) ∧
        |traceOn Ω f x| • polarExt ⊤ ((Ω : Set E).indicator f) x =
          traceOn Ω f x • reducedNormal ⊤ ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) x := by
  have hBV := hΩ.memBV_indicator_one hb
  have hm := Ω.isOpen.measurableSet
  filter_upwards [MemBV.ae_hasTrace hm hBV hp hf (hfBV.indicator_of_isLipschitzDomain hΩ hb),
    ae_mem_reducedBoundary_of_mem_approxDiscSet hm hBV hp,
    (hΩ.approxDiscSet_ae_eq_frontier hb hp).mem_iff] with x h1 h2 h3 hx
  obtain ⟨-, h4⟩ := h3.2 hx
  obtain ⟨h5, -, h6⟩ := h1 trivial h4
  exact ⟨h5, by rw [h6, (h2 trivial h4).2]⟩

/-- **Existence of the trace**: for `μH[n-1]`-a.e. `x ∈ ∂Ω`,
`r⁻ⁿ ∫_{Ω ∩ B_r(x)} |f - tr f (x)| → 0`. -/
theorem IsLipschitzDomain.ae_hasTrace :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ frontier (Ω : Set E) →
      HasTrace Ω f x (traceOn Ω f x) :=
  (hΩ.ae_hasTrace_aux hb hp hf hfBV).mono fun _ h hx ↦ (h hx).1

/-- The trace is in `L¹(∂Ω)`. -/
theorem IsLipschitzDomain.integrableOn_trace :
    IntegrableOn (traceOn Ω f) (frontier (Ω : Set E))
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] :=
  (integrableOn_congr_set_ae (hΩ.approxDiscSet_ae_eq_frontier hb hp)).1
    (MemBV.integrableOn_traceOn Ω.isOpen.measurableSet (hΩ.memBV_indicator_one hb) hp hf
      (hfBV.indicator_of_isLipschitzDomain hΩ hb))

/-- `|D(f 1_Ω)| = c |tr f| μH[n-1]` on `∂Ω`. -/
theorem IsLipschitzDomain.varPush_restrict_frontier :
    (varPush ⊤ ((Ω : Set E).indicator f)).restrict (frontier (Ω : Set E)) =
      (ENNReal.ofReal (gaussGreenConst E) • μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict
        (frontier (Ω : Set E))).withDensity fun x ↦ ‖traceOn Ω f x‖ₑ := by
  have hg := hfBV.indicator_of_isLipschitzDomain hΩ hb
  have h := MemBV.varPush_restrict_trace Ω.isOpen.measurableSet (hΩ.memBV_indicator_one hb) hp hf hg
  have hae := hΩ.approxDiscSet_ae_eq_frontier hb hp
  rw [Measure.restrict_congr_set hae] at h
  rw [← h]
  -- `|Dg|` does not charge `μH[n-1]`-null sets
  refine Measure.restrict_congr_set ?_
  obtain ⟨h1, h2⟩ := ae_eq_set.1 hae.symm
  exact ae_eq_set.2 ⟨hg.varPush_eq_zero_of_hausdorff_eq_zero
      (hf.indicator Ω.isOpen.measurableSet) hp h1,
    hg.varPush_eq_zero_of_hausdorff_eq_zero (hf.indicator Ω.isOpen.measurableSet) hp h2⟩

omit hp hf in
theorem IsLipschitzDomain.varPush_restrict_self :
    (varPush ⊤ ((Ω : Set E).indicator f)).restrict (Ω : Set E) = varPush Ω f ∧
      polarExt ⊤ ((Ω : Set E).indicator f) =ᵐ[varPush Ω f] polarExt Ω f := by
  have hg := hfBV.indicator_of_isLipschitzDomain hΩ hb
  have hae : f =ᵐ[volume.restrict Ω] (Ω : Set E).indicator f :=
    (indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet).symm
  obtain ⟨h1, h2⟩ := hfBV.varPush_congr_ae hae
  have h3 := hg.polarExt_of_le (Ω' := Ω) le_top
  rw [h1] at h3
  refine ⟨by rw [← hg.varPush_of_le le_top, h1], ?_⟩
  filter_upwards [h2, h3] with x h4 h5
  rw [← h5, h4]

/-- **The total variation of the extension by zero**:
`|D(f 1_Ω)| = |Df| + c |tr f| μH[n-1] ⌞ ∂Ω`. -/
theorem IsLipschitzDomain.varPush_indicator_eq :
    varPush ⊤ ((Ω : Set E).indicator f) = varPush Ω f +
      (ENNReal.ofReal (gaussGreenConst E) • μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict
        (frontier (Ω : Set E))).withDensity fun x ↦ ‖traceOn Ω f x‖ₑ := by
  have hg := hfBV.indicator_of_isLipschitzDomain hΩ hb
  rw [← hΩ.varPush_restrict_frontier hb hp hf hfBV, ← (hΩ.varPush_restrict_self hb hfBV).1]
  set ρ := varPush ⊤ ((Ω : Set E).indicator f) with hρ
  have hd : Disjoint (Ω : Set E) (frontier (Ω : Set E)) := by
    rw [Ω.isOpen.frontier_eq]; exact disjoint_sdiff_right
  rw [← Measure.restrict_union hd isClosed_frontier.measurableSet]
  -- nothing outside the closure
  refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
  set W : Opens E := ⟨(closure (Ω : Set E))ᶜ, isClosed_closure.isOpen_compl⟩ with hW
  have h0 : ρ (W : Set E) = 0 := by
    have h1 := hg.varPush_of_le (Ω' := W) le_top
    have h2 : (fun _ ↦ (0 : ℝ)) =ᵐ[volume.restrict W] (Ω : Set E).indicator f := by
      filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with x hx
      rw [indicator_of_notMem fun h ↦ hx (subset_closure h)]
    have h3 : MemBV W fun _ : E ↦ (0 : ℝ) :=
      ⟨integrableOn_zero, by rw [variation_const]; exact ENNReal.zero_lt_top⟩
    have h4 := h3.totalVariation_univ_eq_variation
    rw [variation_const] at h4
    have h5 : varPush W (fun _ : E ↦ (0 : ℝ)) = 0 := by
      rw [varPush, Measure.measure_univ_eq_zero.1 h4, Measure.map_zero]
    rw [(h3.varPush_congr_ae h2).1, h5] at h1
    have h6 := congrArg (fun m : Measure E ↦ m univ) h1
    simpa using h6.symm
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) h0
  intro hcl
  refine hx ?_
  by_cases hxΩ : x ∈ (Ω : Set E)
  · exact Or.inl hxΩ
  · right; rw [Ω.isOpen.frontier_eq]; exact ⟨hcl, hxΩ⟩

/-- **Gauss–Green formula on a Lipschitz domain**: for `f ∈ BV(Ω)` and `ψ ∈ C_c^∞(E)`,
`∫_Ω f ∂_v ψ = - ∫_Ω ψ ν_f v d|Df| - c ∫_{∂Ω} ψ (tr f) (ν_Ω v) dμH[n-1]`, with `ν_Ω` the inner
normal. -/
theorem IsLipschitzDomain.gaussGreen (ψ : 𝓓((⊤ : Opens E), ℝ)) (v : E) :
    ∫ y in (Ω : Set E), f y * lineDeriv ℝ ψ y v =
      -(∫ y, ψ y * polarExt Ω f y v ∂(varPush Ω f)) -
        gaussGreenConst E * ∫ y in frontier (Ω : Set E), ψ y * (traceOn Ω f y *
          reducedNormal ⊤ ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) y v)
            ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hg := hfBV.indicator_of_isLipschitzDomain hΩ hb
  have hdec := hΩ.varPush_indicator_eq hb hp hf hfBV
  obtain ⟨hself1, hself2⟩ := hΩ.varPush_restrict_self hb hfBV
  have hfr := hΩ.varPush_restrict_frontier hb hp hf hfBV
  have hti := hΩ.integrableOn_trace hb hp hf hfBV
  set g := (Ω : Set E).indicator f with hgdef
  set c := gaussGreenConst E with hc
  set σ : Measure E := μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict (frontier (Ω : Set E))
    with hσ
  have h1 := hg.integral_mul_lineDeriv_eq_polar ψ v
  have h0 : ∫ y in (Ω : Set E), f y * lineDeriv ℝ ψ y v = ∫ y, g y * lineDeriv ℝ ψ y v := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ (Ω : Set E) <;> simp [hgdef, hy]
  have h2 : ∫ z : (⊤ : Opens E), ψ z * polarDensity ⊤ g z v ∂(totalVariation ⊤ g) =
      ∫ y, ψ y * polarExt ⊤ g y v ∂(varPush ⊤ g) := by
    unfold varPush
    rw [measurableEmbedding_val.integral_map]
    simp only [polarExt_coe]
  obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hI : Integrable (fun y ↦ ψ y * polarExt ⊤ g y v) (varPush ⊤ g) := by
    refine Integrable.mono' (integrable_const (M * ‖v‖)) (ψ.continuous.aestronglyMeasurable.mul
      (hg.measurable_polarExt.apply_continuousLinearMap v).aestronglyMeasurable) ?_
    filter_upwards [hg.ae_norm_polarExt] with y hy
    rw [norm_mul]
    exact mul_le_mul (hM y) (by simpa [hy] using (polarExt ⊤ g y).le_opNorm v) (norm_nonneg _)
      ((norm_nonneg _).trans (hM y))
  rw [h0, h1, h2]
  have h3 : ∫ y, ψ y * polarExt ⊤ g y v ∂(varPush ⊤ g) =
      (∫ y, ψ y * polarExt ⊤ g y v ∂(varPush Ω f)) +
        ∫ y, ψ y * polarExt ⊤ g y v ∂((ENNReal.ofReal c • σ).withDensity
          fun x ↦ ‖traceOn Ω f x‖ₑ) := by
    have hI' := hI
    rw [hdec] at hI'
    conv_lhs => rw [hdec]
    exact integral_add_measure (hI'.mono_measure (Measure.le_add_right le_rfl))
      (hI'.mono_measure (Measure.le_add_left le_rfl))
  have h4 : ∫ y, ψ y * polarExt ⊤ g y v ∂(varPush Ω f) =
      ∫ y, ψ y * polarExt Ω f y v ∂(varPush Ω f) := by
    refine integral_congr_ae ?_
    filter_upwards [hself2] with y hy
    rw [hy]
  have h5 : ∫ y, ψ y * polarExt ⊤ g y v ∂((ENNReal.ofReal c • σ).withDensity
      fun x ↦ ‖traceOn Ω f x‖ₑ) = c * ∫ y, ψ y * (traceOn Ω f y *
        reducedNormal ⊤ ((Ω : Set E).indicator fun _ ↦ (1 : ℝ)) y v) ∂σ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hti.1.eNorm.smul_measure _)
      (ae_of_all _ fun x ↦ eNorm_lt_top), integral_smul_measure,
      ENNReal.toReal_ofReal gaussGreenConst_pos.le, smul_eq_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hΩ.ae_hasTrace_aux hb hp hf hfBV),
      ae_restrict_mem isClosed_frontier.measurableSet] with y hy hyF
    have h6 := congrArg (fun T : E →L[ℝ] ℝ ↦ T v) (hy hyF).2
    simp only [smul_apply, smul_eq_mul] at h6
    rw [toReal_eNorm, Real.norm_eq_abs, smul_eq_mul, ← h6]
    ring
  rw [h3, h4, h5]
  ring

omit hf hfBV in
/-- **The trace operator is bounded from `BV(Ω)` to `L¹(∂Ω)`.** -/
theorem IsLipschitzDomain.exists_lintegral_trace_le : ∃ C : ℝ≥0, ∀ {f : E → ℝ}, Measurable f →
    MemBV Ω f → ∫⁻ x in frontier (Ω : Set E), ‖traceOn Ω f x‖ₑ
      ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] ≤ C * bvNorm Ω f := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨C, hC⟩ := hΩ.exists_variation_indicator_le hb
  have hc := gaussGreenConst_pos (E := E)
  refine ⟨(gaussGreenConst E)⁻¹.toNNReal * C, fun {f} hf hfBV ↦ ?_⟩
  have hg := hfBV.indicator_of_isLipschitzDomain hΩ hb
  have h1 := congrArg (fun m : Measure E ↦ m univ) (hΩ.varPush_restrict_frontier hb hp hf hfBV)
  simp only [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_smul_measure, smul_eq_mul] at h1
  have h2 : varPush ⊤ ((Ω : Set E).indicator f) (frontier (Ω : Set E)) ≤
      C * bvNorm Ω f := by
    refine (measure_mono (subset_univ _)).trans (le_trans (le_of_eq ?_) (hC hfBV))
    rw [varPush, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      hg.totalVariation_univ_eq_variation]
  rw [h1] at h2
  have h3 : ENNReal.ofReal (gaussGreenConst E)⁻¹ * ENNReal.ofReal (gaussGreenConst E) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  calc _ = ENNReal.ofReal (gaussGreenConst E)⁻¹ * (ENNReal.ofReal (gaussGreenConst E) *
        ∫⁻ x in frontier (Ω : Set E), ‖traceOn Ω f x‖ₑ
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]) := by rw [← mul_assoc, h3, one_mul]
    _ ≤ ENNReal.ofReal (gaussGreenConst E)⁻¹ * (C * bvNorm Ω f) := mul_le_mul_right h2 _
    _ = _ := by rw [ENNReal.coe_mul, mul_assoc]; rfl

omit hp hf in
theorem IsLipschitzDomain.integrableNear_indicator (x : E) :
    IntegrableNear ((Ω : Set E).indicator f) x :=
  integrableNear_of_mem (hfBV.indicator_of_isLipschitzDomain hΩ hb).1 trivial

omit hb hf hfBV in
/-- If `f` has the limit `a` at `x ∈ ∂Ω` from inside `Ω`, the trace is `a`. -/
theorem IsLipschitzDomain.trace_eq_of_tendsto {x : E} (hx : x ∈ frontier (Ω : Set E))
    (hfi : IntegrableNear ((Ω : Set E).indicator f) x) {a : ℝ} (h : Tendsto f (𝓝[Ω] x) (𝓝 a)) :
    traceOn Ω f x = a := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  exact (hasTrace_of_tendsto Ω.isOpen.measurableSet h).traceOn_eq Ω.isOpen.measurableSet hfi
    (hΩ.not_hasDensity_zero hx)

/-- The trace is additive. -/
theorem IsLipschitzDomain.trace_add {g : E → ℝ} (hg : Measurable g) (hgBV : MemBV Ω g) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ frontier (Ω : Set E) →
      traceOn Ω (f + g) x = traceOn Ω f x + traceOn Ω g x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  filter_upwards [hΩ.ae_hasTrace hb hp hf hfBV, hΩ.ae_hasTrace hb hp hg hgBV] with x h1 h2 hx
  exact ((h1 hx).add Ω.isOpen.measurableSet (hΩ.integrableNear_indicator hb hfBV x)
    (hΩ.integrableNear_indicator hb hgBV x) (h2 hx)).traceOn_eq Ω.isOpen.measurableSet
      (hΩ.integrableNear_indicator hb (hfBV.add hgBV) x) (hΩ.not_hasDensity_zero hx)

/-- The trace is homogeneous. -/
theorem IsLipschitzDomain.trace_smul (c : ℝ) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ frontier (Ω : Set E) →
      traceOn Ω (fun y ↦ c * f y) x = c * traceOn Ω f x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  filter_upwards [hΩ.ae_hasTrace hb hp hf hfBV] with x h1 hx
  exact ((h1 hx).const_mul c).traceOn_eq Ω.isOpen.measurableSet
      (hΩ.integrableNear_indicator hb (hfBV.smul c) x) (hΩ.not_hasDensity_zero hx)

end Lipschitz

end BV
