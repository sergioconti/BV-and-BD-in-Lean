/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Trace
import BV.Trace.Reflection

/-!
# Extension operators on Lipschitz domains

A bounded Lipschitz domain `Ω` is a `BV` extension domain: there is a bounded linear extension
operator `T : BV(Ω) → BV(E)` with `|D(T f)|(∂Ω) = 0`. Near the boundary `T f` is defined by
reflection across the graph, so that the traces from the two sides agree; by the theorem of Federer
and Vol'pert, `D(T f)` does not charge `∂Ω`.

## Main declarations

* `IsLipschitzDomain.exists_extension`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-! ### Sums and products of approximate limits -/

theorem hasTrace_univ_iff {f : E → ℝ} {x : E} {a : ℝ} :
    HasTrace univ f x a ↔ HasApproxLimitVec f x a := by
  simp only [HasTrace, HasApproxLimitVec, indicator_univ, sub_zero]

theorem hasApproxLimitVec_add {f g : E → ℝ} {x : E} (hf : IntegrableNear f x)
    (hg : IntegrableNear g x) {a b : ℝ} (ha : HasApproxLimitVec f x a)
    (hb : HasApproxLimitVec g x b) : HasApproxLimitVec (f + g) x (a + b) := by
  rw [← hasTrace_univ_iff] at ha hb ⊢
  exact ha.add MeasurableSet.univ (by rwa [indicator_univ]) (by rwa [indicator_univ]) hb

theorem hasApproxLimitVec_zero_of_eventuallyEq {f : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] fun _ ↦ 0) :
    HasApproxLimitVec f x 0 := by
  refine HasApproxLimitVec.congr_nhds (u := fun _ ↦ (0 : ℝ)) ?_ h.symm
  simp [HasApproxLimitVec]

/-- Multiplication by a continuous function. -/
theorem HasApproxLimitVec.continuous_mul [Nontrivial E] {f χ : E → ℝ} {x : E}
    (hf : IntegrableNear f x) (hχ : Continuous χ) (hχ1 : ∀ y, |χ y| ≤ 1) {a : ℝ}
    (ha : HasApproxLimitVec f x a) : HasApproxLimitVec (fun y ↦ χ y * f y) x (χ x * a) := by
  have h1 : HasApproxLimitVec χ x (χ x) := hasTrace_univ_iff.1
    (hasTrace_of_tendsto MeasurableSet.univ (by rw [nhdsWithin_univ]; exact hχ.tendsto x))
  have hlim := Tendsto.add ha (h1.const_mul |a|)
  rw [mul_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun r ↦ setAverage_norm_nonneg _ _ _) ?_ hlim
  filter_upwards [hf] with r hr
  have hI1 := integrableOn_norm_sub_closedBall hr a
  have hI2 := (integrableOn_norm_sub_closedBall
    (hχ.continuousOn.integrableOn_compact (isCompact_closedBall x r)) (χ x)).const_mul |a|
  have e : |a| * ⨍ y in closedBall x r, ‖χ y - χ x‖ =
      ⨍ y in closedBall x r, |a| * ‖χ y - χ x‖ := by
    rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]; ring
  rw [e, ← setAverage_add' hI1 hI2]
  have hI3 : IntegrableOn (fun y ↦ χ y * f y) (closedBall x r) :=
    Integrable.bdd_mul (c := 1) hr hχ.aestronglyMeasurable (ae_of_all _ hχ1)
  refine setAverage_mono' (integrableOn_norm_sub_closedBall hI3 _) (hI1.add hI2) fun y ↦ ?_
  calc ‖χ y * f y - χ x * a‖ = ‖χ y * (f y - a) + a * (χ y - χ x)‖ := by congr 1; ring
    _ ≤ ‖χ y * (f y - a)‖ + ‖a * (χ y - χ x)‖ := norm_add_le _ _
    _ ≤ ‖f y - a‖ + |a| * ‖χ y - χ x‖ := by
        rw [norm_mul, norm_mul, Real.norm_eq_abs a]
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y)

/-! ### The extension operator -/

/-- The local extension operator `f ↦ χ · (ψ f extended by reflection)`. -/
def localExt (χ ψ : E → ℝ) (h : E → ℝ) (e : E) : (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f := fun y ↦ χ y * reflExt h e (fun z ↦ ψ z * f z) y
  map_add' f g := by
    funext y
    simp only [reflExt, Pi.add_apply, indicator, mem_ofPred_eq, Function.comp_apply]
    split_ifs <;> ring
  map_smul' c f := by
    funext y
    simp only [reflExt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, indicator, mem_ofPred_eq,
      Function.comp_apply, RingHom.id_apply]
    split_ifs <;> ring

/-- Multiplication by `ψ`, as a linear map. -/
def mulLin (ψ : E → ℝ) : (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f := fun y ↦ ψ y * f y
  map_add' f g := by funext y; simp [mul_add]
  map_smul' c f := by funext y; simp [mul_left_comm]

/-- `T` is a bounded extension operator for the functions `ψ f`, `f ∈ BV(Ω)`, and `T f` has
approximate limits a.e. on `∂Ω`. -/
def IsExtensionFor (Ω : Opens E) (ψ : E → ℝ) (T : (E → ℝ) →ₗ[ℝ] (E → ℝ)) (C : ℝ≥0) : Prop :=
  ∀ f : E → ℝ, Measurable f → MemBV Ω f → Measurable (T f) ∧
    bvNorm (⊤ : Opens E) (T f) ≤ C * bvNorm Ω f ∧ (∀ y ∈ Ω, T f y = ψ y * f y) ∧
      ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ frontier (Ω : Set E) →
        ∃ z, HasApproxLimitVec (T f) x z

variable (hΩ : IsLipschitzDomain Ω) (hb : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)

include hΩ hb hp

/-- The local extension operators. -/
theorem IsLipschitzDomain.exists_local_extension {x : E} (hx : x ∈ closure (Ω : Set E)) :
    ∃ (ψ : E → ℝ) (r : ℝ) (M C : ℝ≥0) (T : (E → ℝ) →ₗ[ℝ] (E → ℝ)), 0 < r ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) ∧
      (∀ y ∈ ball x r, ψ y = 1) ∧ (∀ y, ‖fderiv ℝ ψ y‖ ≤ M) ∧ IsExtensionFor Ω ψ T C := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have habs : ∀ {ψ : E → ℝ}, (∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) → ∀ y, |ψ y| ≤ 1 := fun h y ↦ by
    rw [abs_of_nonneg (h y).1]; exact (h y).2
  by_cases hxΩ : x ∈ (Ω : Set E)
  · obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hxΩ)
    obtain ⟨ψ, M, hψ, -, h01, h1, hM, hs⟩ := exists_smooth_cutoff (isCompact_closedBall x r) hrU
    refine ⟨ψ, r, M, 1 + M, mulLin ψ, hr, hψ, h01, fun y hy ↦ h1 y (ball_subset_closedBall hy), hM,
      fun f hf hfBV ↦ ⟨hψ.continuous.measurable.mul hf, ?_, fun y _ ↦ rfl,
        ae_of_all _ fun y hy ↦ ⟨0, ?_⟩⟩⟩
    · push_cast
      exact hfBV.bvNorm_smooth_mul_le_of_subset hψ (habs h01) hM fun y hy ↦ hs hy.2
    · refine hasApproxLimitVec_zero_of_eventuallyEq ?_
      have hy' : y ∉ tsupport ψ := fun h ↦ by
        rw [Ω.isOpen.frontier_eq] at hy; exact hy.2 (hs h)
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy'] with z hz
      change ψ z * f z = 0
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · have hxf : x ∈ frontier (Ω : Set E) := by
      rw [Ω.isOpen.frontier_eq]; exact ⟨hx, hxΩ⟩
    obtain ⟨U, h, e, K, hxU, hK, hh, hU⟩ := hΩ x hxf
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hxU)
    obtain ⟨ψ, M, hψ, hψc, h01, h1, hM, hs⟩ :=
      exists_smooth_cutoff (isCompact_closedBall x r) hrU
    obtain ⟨χ, M', hχ, -, hχ01, hχ1, hχM, hχs⟩ := exists_smooth_cutoff hψc.isCompact hs
    obtain ⟨C, hC⟩ := exists_bvNorm_reflExt_le hK hh
    set Ωh := epigraph hK.continuous with hΩh
    have hsub : (Ωh : Set E) ∩ tsupport ψ ⊆ Ω := fun y hy ↦ (hU y (hs hy.2)).2 hy.1
    refine ⟨ψ, r, M, (1 + M') * (C * (1 + M)), localExt χ ψ h e, hr, hψ, h01,
      fun y hy ↦ h1 y (ball_subset_closedBall hy), hM, fun f hf hfBV ↦ ?_⟩
    set v : E → ℝ := fun y ↦ ψ y * f y with hv
    have hvm : Measurable v := hψ.continuous.measurable.mul hf
    have hvn : bvNorm Ωh v ≤ (1 + M) * bvNorm Ω f :=
      hfBV.bvNorm_smooth_mul_le_of_subset hψ (habs h01) hM hsub
    have hvBV : MemBV Ωh v := memBV_of_bvNorm_lt_top hvm.aestronglyMeasurable
      (hvn.trans_lt (ENNReal.mul_lt_top (by finiteness) hfBV.bvNorm_lt_top))
    have hG := hC hvm hvBV
    have hGm : Measurable (reflExt h e v) := measurable_reflExt hK.continuous hvm
    have hGBV : MemBV (⊤ : Opens E) (reflExt h e v) :=
      memBV_of_bvNorm_lt_top hGm.aestronglyMeasurable
        (hG.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hvBV.bvNorm_lt_top))
    refine ⟨hχ.continuous.measurable.mul hGm, ?_, fun y hy ↦ ?_, ?_⟩
    · refine (hGBV.bvNorm_smooth_mul_le hχ (habs hχ01) hχM).trans ?_
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      exact hG.trans (by gcongr)
    · change χ y * reflExt h e v y = ψ y * f y
      by_cases hyU : y ∈ U
      · rw [reflExt_of_pos ((hU y hyU).1 hy)]
        by_cases hys : y ∈ tsupport ψ
        · rw [hχ1 y hys, one_mul]
        · simp only [hv]
          rw [image_eq_zero_of_notMem_tsupport hys, zero_mul, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hyU (hχs h'),
          image_eq_zero_of_notMem_tsupport fun h' ↦ hyU (hs h'), zero_mul, zero_mul]
    · filter_upwards [hΩ.ae_hasTrace hb hp hvm (hfBV.smooth_mul hψ (habs h01) hM)] with y hy hyf
      by_cases hyU : y ∈ U
      · have ht := (hy hyf).congr_nhds (A' := {x | 0 < h x}) (U.isOpen.mem_nhds hyU) hU
        have hl := ht.reflExt hK hh hvm hvBV.1 (eq_zero_of_mem_frontier hK.continuous hU hyU hyf)
        exact ⟨_, hl.continuous_mul (integrableNear_of_mem hGBV.1 trivial) hχ.continuous
          (habs hχ01)⟩
      · refine ⟨0, hasApproxLimitVec_zero_of_eventuallyEq ?_⟩
        have hy' : y ∉ tsupport χ := fun h' ↦ hyU (hχs h')
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy'] with z hz
        change χ z * reflExt h e v z = 0
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- **A bounded Lipschitz domain is an extension domain for `BV`**: there is a linear operator `T`
with `T f = f` in `Ω`, `‖T f‖_{BV(E)} ≤ C ‖f‖_{BV(Ω)}` and `|D(T f)|(∂Ω) = 0`. -/
theorem IsLipschitzDomain.exists_extension :
    ∃ (T : (E → ℝ) →ₗ[ℝ] (E → ℝ)) (C : ℝ≥0), ∀ f : E → ℝ, Measurable f → MemBV Ω f →
      Measurable (T f) ∧ MemBV (⊤ : Opens E) (T f) ∧ (∀ y ∈ Ω, T f y = f y) ∧
        bvNorm (⊤ : Opens E) (T f) ≤ C * bvNorm Ω f ∧
          varPush (⊤ : Opens E) (T f) (frontier (Ω : Set E)) = 0 := by
  classical
  choose! ψ r M C T hr hψ h01 h1 hM hT using fun x (hx : x ∈ closure (Ω : Set E)) ↦
    hΩ.exists_local_extension hb hp hx
  obtain ⟨t, ht⟩ := hb.isCompact_closure.elim_nhds_subcover' (fun x _ ↦ ball x (r x))
    fun x hx ↦ ball_mem_nhds x (hr x hx)
  have key : ∀ s : Finset (closure (Ω : Set E)), ∃ (T' : (E → ℝ) →ₗ[ℝ] (E → ℝ)) (C' : ℝ≥0)
      (θ : E → ℝ), IsExtensionFor Ω θ T' C' ∧
        ∀ y, (∃ x ∈ s, ψ x y = 1) → θ y = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, 0, fun _ ↦ 0, fun f _ _ ↦ ⟨measurable_const, ?_, fun y _ ↦ by simp,
        ae_of_all _ fun y _ ↦ ⟨0, hasApproxLimitVec_zero_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)⟩⟩, fun y hy ↦ by simp at hy⟩
      have h0 : bvNorm (⊤ : Opens E) (fun _ : E ↦ (0 : ℝ)) = 0 := by
        rw [bvNorm, variation_const]; simp
      exact (le_of_eq h0).trans bot_le
    | insert a s has ih =>
      obtain ⟨T', C', θ, hT', hθ⟩ := ih
      have hψ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y ↦ 1 - ψ a y :=
        contDiff_const.sub (hψ a a.2)
      have hψ1' : ∀ y, |1 - ψ a y| ≤ 1 := fun y ↦ by
        have := h01 a a.2 y
        rw [abs_of_nonneg (by linarith)]; linarith
      have hψM' : ∀ y, ‖fderiv ℝ (fun y ↦ 1 - ψ a y) y‖ ≤ M a := fun y ↦ by
        rw [fderiv_const_sub, norm_neg]; exact hM a a.2 y
      refine ⟨T a + T' ∘ₗ mulLin (fun y ↦ 1 - ψ a y), C a + C' * (1 + M a),
        fun y ↦ ψ a y + θ y * (1 - ψ a y), fun f hf hfBV ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨m1, n1, e1, l1⟩ := hT a a.2 f hf hfBV
        have hg := hfBV.smooth_mul hψ' hψ1' hψM'
        have hgn := hfBV.bvNorm_smooth_mul_le hψ' hψ1' hψM'
        obtain ⟨m2, n2, e2, l2⟩ := hT' (fun y ↦ (1 - ψ a y) * f y)
          (hψ'.continuous.measurable.mul hf) hg
        have b1 := memBV_of_bvNorm_lt_top (Ω := ⊤) m1.aestronglyMeasurable
          (n1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfBV.bvNorm_lt_top))
        have b2 := memBV_of_bvNorm_lt_top (Ω := ⊤) m2.aestronglyMeasurable
          (n2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.bvNorm_lt_top))
        refine ⟨m1.add m2, ?_, fun y hy ↦ ?_, ?_⟩
        · refine (bvNorm_add_le b1.1 b2.1).trans
            ((add_le_add n1 (n2.trans (mul_le_mul_right hgn _))).trans (le_of_eq ?_))
          push_cast; ring
        · change T a f y + T' (fun y ↦ (1 - ψ a y) * f y) y = _
          rw [e1 y hy, e2 y hy]; ring
        · filter_upwards [l1, l2] with y h1 h2 hy
          obtain ⟨z1, hz1⟩ := h1 hy
          obtain ⟨z2, hz2⟩ := h2 hy
          exact ⟨_, hasApproxLimitVec_add (integrableNear_of_mem b1.1 trivial)
            (integrableNear_of_mem b2.1 trivial) hz1 hz2⟩
      · obtain ⟨x, hx, hxy⟩ := hy
        beta_reduce
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [hxy]; ring
        · rw [hθ y ⟨x, hx, hxy⟩]; ring
  obtain ⟨T', C', θ, hT', hθ⟩ := key t
  refine ⟨T', C', fun f hf hfBV ↦ ?_⟩
  obtain ⟨m, hn, he, hl⟩ := hT' f hf hfBV
  have hBV : MemBV (⊤ : Opens E) (T' f) := memBV_of_bvNorm_lt_top m.aestronglyMeasurable
    (hn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfBV.bvNorm_lt_top))
  refine ⟨m, hBV, fun y hy ↦ ?_, hn, ?_⟩
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    rw [he y hy, hθ y ⟨x, hx, h1 x x.2 y hyx⟩, one_mul]
  · have hfin := hΩ.hausdorff_frontier_lt_top hb hp
    have hfm : IsFiniteMeasure (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict
        (frontier (Ω : Set E))) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null
      (hBV.varPush_diff_approxDiscSet_eq_zero m hp (B := frontier (Ω : Set E))
        isClosed_frontier.measurableSet inferInstance)
      (hBV.varPush_eq_zero_of_hausdorff_eq_zero m hp (ae_iff.1 hl)))
    by_cases hxS : x ∈ approxDiscSet (T' f)
    · exact Or.inr fun h ↦ hxS (h hx)
    · exact Or.inl ⟨hx, hxS⟩

end BV
