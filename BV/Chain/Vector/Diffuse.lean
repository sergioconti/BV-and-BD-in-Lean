/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.Volpert
import BV.ForMathlib.SignedMeasureCover
import BV.Vector.ApproxLimit
import BV.Vector.LipschitzComp

/-!
# The chain rule for vector-valued functions: the diffuse part

For `u ∈ BV(Ω; F)` and `φ : F → ℝ` of class `C¹` and Lipschitz,
`D_v(φ ∘ u) = ∑ ∂_i φ(ũ) D_v u^i` on `Ω ∖ S_u`.

The proof uses locality: two `BV` functions whose approximate limits differ by a constant on `A`
have the same derivative on `A`, because `|Dw|({w̃ = c}) = 0`. Hence, where `ũ` lies in a small
ball, `φ` can be replaced by its linearization plus a function with small Lipschitz constant.

## Main declarations

* `MemBV.lineDerivMeasure_congr_of_approxLimit`: locality.
* `vapLim`: the approximate limit `ũ`, componentwise.
* `MemBVVec.clm_derivMeasureVec_apply`, `MemBVVec.derivMeasureVec_apply_coord`: `T(Du) = D(T ∘ u)`
  for linear `T`; the coordinates of `Du` on `ℝ^ι`.
* `lineDerivMeasure_comp_vec_diffuse`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace BV

/-! ### Approximate limits in `Ω` -/

theorem locallyIntegrable_indicator_of_integrableOn {G : Type*} [NormedAddCommGroup G]
    {u : E → G} (hu : IntegrableOn u Ω) : LocallyIntegrable ((Ω : Set E).indicator u) :=
  ((integrable_indicator_iff Ω.isOpen.measurableSet).2 hu).locallyIntegrable

/-- If `f` has an approximate limit at `x ∈ Ω`, it is `f⁻(x)`. -/
theorem HasApproxLimit.apLiminf_eq [Nontrivial E] {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) {x : E} (hx : x ∈ (Ω : Set E)) {z : ℝ} (hz : HasApproxLimit f x z) :
    apLiminf f x = z := by
  have hloc := locallyIntegrable_indicator_of_integrableOn hfi
  have h := ((hasApproxLimit_indicator_iff f hx).2 hz).comp_lipschitz hloc lipschitzWith_arctan
  rw [indicator_arctan_comp, hasApproxLimit_indicator_iff _ hx] at h
  have hg := Real.measurable_arctan.comp hf
  have hgloc : LocallyIntegrable (Real.arctan ∘ f) := fun x ↦
    ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
      Measure.integrableOn_of_bounded (M := Real.pi / 2) measure_closedBall_lt_top.ne
        hg.aestronglyMeasurable (ae_of_all _ fun y ↦ by simpa using abs_arctan_le f y)⟩
  have hn : x ∉ approxDiscSet (Real.arctan ∘ f) := fun hS ↦ hS ⟨_, h⟩
  rw [apLiminf_eq_tan, (hasApproxLimit_apLiminf hg (abs_arctan_le f) hn).unique h hgloc,
    Real.tan_arctan]

theorem hasApproxLimit_apLiminf_of_notMem [Nontrivial E] {f : E → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) {x : E} (hx : x ∈ (Ω : Set E)) (hxS : x ∉ approxDiscSet f) :
    HasApproxLimit f x (apLiminf f x) := by
  obtain ⟨z, hz⟩ := not_not.1 hxS
  rwa [hz.apLiminf_eq hf hfi hx]

theorem HasApproxLimit.sub_of_integrableOn {f g : E → ℝ} (hf : IntegrableOn f Ω)
    (hg : IntegrableOn g Ω) {x : E} (hx : x ∈ (Ω : Set E)) {a b : ℝ} (ha : HasApproxLimit f x a)
    (hb : HasApproxLimit g x b) : HasApproxLimit (f - g) x (a - b) := by
  have hfl := locallyIntegrable_indicator_of_integrableOn hf
  have hgl := locallyIntegrable_indicator_of_integrableOn hg
  have ha' := (hasApproxLimit_indicator_iff f hx).2 ha
  have hb' := (hasApproxLimit_indicator_iff g hx).2 hb
  rw [← hasApproxLimit_indicator_iff (f - g) hx, Set.indicator_sub']
  refine squeeze_zero' (Eventually.of_forall fun r ↦ ballAvg_nonneg _ _)
    (Eventually.of_forall fun r ↦ ?_) (by simpa using ha'.add hb')
  have h1 := integrableOn_abs_sub (x := x) hfl a r
  have h2 := integrableOn_abs_sub (x := x) hgl b r
  rw [← setAverage_add' h1 h2]
  refine setAverage_mono' (integrableOn_abs_sub (hfl.sub hgl) _ r) (h1.add h2) fun y ↦ ?_
  simp only [Pi.sub_apply]
  calc |(Ω : Set E).indicator f y - (Ω : Set E).indicator g y - (a - b)|
      = |((Ω : Set E).indicator f y - a) - ((Ω : Set E).indicator g y - b)| := by ring_nf
    _ ≤ _ := abs_sub _ _

/-! ### Locality -/

theorem lineDerivMeasure_eq_zero_of_varPush {w : E → ℝ} (v : E) {A : Set E}
    (hA : MeasurableSet A) (h : varPush Ω w A = 0) :
    lineDerivMeasure Ω w v (Subtype.val ⁻¹' A) = 0 := by
  have h1 := abs_lineDerivMeasure_le (Ω := Ω) w v (measurable_subtype_coe hA)
  rw [varPush, Measure.map_apply measurable_subtype_coe hA] at h
  rw [measureReal_def, h, ENNReal.toReal_zero, mul_zero] at h1
  exact abs_nonpos_iff.1 h1

/-- **Locality of the derivative**: if the approximate limits of `w₁` and `w₂` differ by a constant
on `A`, then `D_v w₁ = D_v w₂` on `A`. -/
theorem MemBV.lineDerivMeasure_congr_of_approxLimit {w₁ w₂ : E → ℝ} (hm₁ : Measurable w₁)
    (hm₂ : Measurable w₂) (h₁ : MemBV Ω w₁) (h₂ : MemBV Ω w₂) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {c : ℝ} (v : E) {A : Set E}
    (hA : MeasurableSet A) (h : ∀ x ∈ A, x ∈ (Ω : Set E) →
      ∃ a b, HasApproxLimit w₁ x a ∧ HasApproxLimit w₂ x b ∧ a - b = c) :
    lineDerivMeasure Ω w₁ v (Subtype.val ⁻¹' A) = lineDerivMeasure Ω w₂ v (Subtype.val ⁻¹' A) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hw := h₁.sub h₂
  have hwm : Measurable (w₁ - w₂) := hm₁.sub hm₂
  have hz : varPush Ω (w₁ - w₂) A = 0 := by
    have h0 := hw.varPush_preimage_diff_approxDiscSet_eq_zero hwm hp (N := {c}) (by simp)
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0 (varPush_compl (w₁ - w₂)))
    by_cases hxΩ : x ∈ (Ω : Set E)
    · obtain ⟨a, b, ha, hb, hab⟩ := h x hx hxΩ
      have hl := ha.sub_of_integrableOn h₁.1 h₂.1 hxΩ hb
      exact Or.inl ⟨(hl.apLiminf_eq hwm hw.1 hxΩ).trans hab, fun hS ↦ hS ⟨_, hl⟩⟩
    · exact Or.inr hxΩ
  have h3 := lineDerivMeasure_eq_zero_of_varPush v hA hz
  rw [h₁.lineDerivMeasure_sub h₂, sub_apply, sub_eq_zero] at h3
  exact h3

/-! ### Vector-valued functions -/

/-- The approximate limit `ũ` (componentwise; the lower limits on `S_u`). -/
def vapLim (u : E → F) : E → F := vofComp fun i ↦ apLiminf (vcomp u i)

theorem inner_vofComp (w : Fin (Module.finrank ℝ F) → E → ℝ) (i : Fin (Module.finrank ℝ F))
    (x : E) : inner ℝ (vbasis F i) (vofComp w x : F) = w i x := by
  simp [vofComp, inner_sum, inner_smul_right, orthonormal_iff_ite.1 (vbasis F).orthonormal]

theorem vcomp_vapLim (u : E → F) (i : Fin (Module.finrank ℝ F)) (x : E) :
    inner ℝ (vbasis F i) (vapLim u x) = apLiminf (vcomp u i) x := inner_vofComp _ i x

theorem measurable_vapLim [Nontrivial E] [MeasurableSpace F] [BorelSpace F] {u : E → F}
    (hum : ∀ i, Measurable (vcomp u i)) : Measurable (vapLim u) := by
  have h : ∀ i, Measurable fun x ↦ apLiminf (vcomp u i) x • vbasis F i := fun i ↦
    (measurable_apLiminf (hum i)).smul_const _
  exact Finset.measurable_fun_sum Finset.univ fun i _ ↦ h i

theorem hasApproxLimitVec_indicator_iff (u : E → F) {x : E} (hx : x ∈ (Ω : Set E)) {z : F} :
    HasApproxLimitVec ((Ω : Set E).indicator u) x z ↔ HasApproxLimitVec u x z := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with r hr
  refine setAverage_congr_fun measurableSet_closedBall (ae_of_all _ fun y hy ↦ ?_)
  have : y ∈ (Ω : Set E) :=
    hεΩ (lt_of_le_of_lt (mem_closedBall.1 hy) (hr.2.trans (half_lt_self hε)))
  simp [Set.indicator_of_mem this]

theorem MemBVVec.integrableOn {u : E → F} (hu : MemBVVec Ω u) : IntegrableOn u Ω := by
  rw [← vofComp_vcomp u]
  exact integrable_finsetSum _ fun i _ ↦ (hu i).1.smul_const _

theorem vcomp_indicator (u : E → F) (i : Fin (Module.finrank ℝ F)) :
    vcomp ((Ω : Set E).indicator u) i = (Ω : Set E).indicator (vcomp u i) := by
  funext x
  by_cases hx : x ∈ (Ω : Set E) <;> simp [vcomp, hx]

/-- In `Ω`, `S_u` is the union of the `S_{u^i}`. -/
theorem mem_approxDiscSetVec_iff {u : E → F} (hu : MemBVVec Ω u) {x : E}
    (hx : x ∈ (Ω : Set E)) : x ∈ approxDiscSetVec u ↔ ∃ i, x ∈ approxDiscSet (vcomp u i) := by
  have h := approxDiscSetVec_eq_iUnion (locallyIntegrable_indicator_of_integrableOn hu.integrableOn)
  have h1 : x ∈ approxDiscSetVec u ↔ x ∈ approxDiscSetVec ((Ω : Set E).indicator u) := by
    simp only [approxDiscSetVec, mem_ofPred_eq, hasApproxLimitVec_indicator_iff u hx]
  rw [h1, h, mem_iUnion]
  simp only [vcomp_indicator, approxDiscSet, mem_ofPred_eq, hasApproxLimit_indicator_iff _ hx]

theorem hasApproxLimitVec_vapLim [Nontrivial E] {u : E → F} (hum : ∀ i, Measurable (vcomp u i))
    (hu : MemBVVec Ω u) {x : E} (hx : x ∈ (Ω : Set E)) (hxS : x ∉ approxDiscSetVec u) :
    HasApproxLimitVec u x (vapLim u x) := by
  rw [← hasApproxLimitVec_indicator_iff u hx,
    hasApproxLimitVec_iff (locallyIntegrable_indicator_of_integrableOn hu.integrableOn)]
  intro i
  rw [vcomp_indicator, hasApproxLimit_indicator_iff _ hx, vcomp_vapLim]
  exact hasApproxLimit_apLiminf_of_notMem (hum i) (hu i).1 hx
    fun h ↦ hxS ((mem_approxDiscSetVec_iff hu hx).2 ⟨i, h⟩)

/-- A Lipschitz function preserves approximate limits. -/
theorem HasApproxLimitVec.comp_lipschitz {u : E → F} (hui : IntegrableOn u Ω) {x : E}
    (hx : x ∈ (Ω : Set E)) {z : F} (hz : HasApproxLimitVec u x z) {φ : F → ℝ} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) : HasApproxLimit (φ ∘ u) x (φ z) := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  refine squeeze_zero' (Eventually.of_forall fun r ↦ ballAvg_nonneg (u := φ ∘ u) _ _) ?_
    (by simpa using hz.const_mul (K : ℝ))
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hI : IntegrableOn (fun y ↦ ‖u y - z‖) (closedBall x r) :=
    ((hui.mono_set ((closedBall_subset_ball hr.2).trans hεΩ)).sub
      (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hle : ∀ y, |(φ ∘ u) y - φ z| ≤ K * ‖u y - z‖ := fun y ↦ by
    simpa [dist_eq_norm] using hφ.dist_le_mul (u y) z
  calc ⨍ y in closedBall x r, |(φ ∘ u) y - φ z|
      ≤ ⨍ y in closedBall x r, (K : ℝ) * ‖u y - z‖ := by
        have hI' : IntegrableOn (fun y ↦ |(φ ∘ u) y - φ z|) (closedBall x r) := by
          refine Integrable.mono' (hI.const_mul (K : ℝ)) ?_ (ae_of_all _ fun y ↦ ?_)
          · exact ((hφ.continuous.comp_aestronglyMeasurable
              (hui.mono_set ((closedBall_subset_ball hr.2).trans hεΩ)).1).sub
              aestronglyMeasurable_const).norm
          · rw [Real.norm_eq_abs, abs_abs]; exact hle y
        refine setAverage_mono' hI' (hI.const_mul _) hle
    _ = (K : ℝ) * ⨍ y in closedBall x r, ‖u y - z‖ := by
        rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]; ring

theorem HasApproxLimitVec.add_comp_lipschitz {u : E → F} (hui : IntegrableOn u Ω) {x : E}
    (hx : x ∈ (Ω : Set E)) {z : F} (hz : HasApproxLimitVec u x z) {f g : F → ℝ} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    HasApproxLimit (f ∘ u + g ∘ u) x (f z + g z) :=
  hz.comp_lipschitz (φ := fun y ↦ f y + g y) hui hx (hf.add hg)

/-- `D_v (T ∘ u) = ∑ T(b_i) D_v u^i` for linear `T`. -/
theorem MemBVVec.lineDerivMeasure_clm_comp {u : E → F} (hu : MemBVVec Ω u) (T : F →L[ℝ] ℝ)
    (v : E) : MemBV Ω (T ∘ u) ∧
      lineDerivMeasure Ω (T ∘ u) v = ∑ i, T (vbasis F i) • lineDerivMeasure Ω (vcomp u i) v := by
  have h : T ∘ u = ∑ i, T (vbasis F i) • vcomp u i := by
    funext x
    conv_lhs => rw [Function.comp_apply, ← (vbasis F).sum_repr' (u x)]
    simp [vcomp, map_sum, mul_comm]
  rw [h]
  have h0 : lineDerivMeasure Ω (0 : E → ℝ) v = 0 := by
    have := (memBV_zero (Ω := Ω)).lineDerivMeasure_const_smul 0 v
    simpa using this
  suffices ∀ s : Finset (Fin (Module.finrank ℝ F)),
      MemBV Ω (∑ i ∈ s, T (vbasis F i) • vcomp u i) ∧
        lineDerivMeasure Ω (∑ i ∈ s, T (vbasis F i) • vcomp u i) v =
          ∑ i ∈ s, T (vbasis F i) • lineDerivMeasure Ω (vcomp u i) v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using memBV_zero, by simpa using h0⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨((hu a).smul _).add ih.1, ?_⟩
    rw [((hu a).smul _).lineDerivMeasure_add ih.1, ih.2, (hu a).lineDerivMeasure_const_smul]

/-- **`Du` against a functional**: `T(Du(A) v) = D_v (T ∘ u)(A)` for linear `T : F → ℝ`. -/
theorem MemBVVec.clm_derivMeasureVec_apply {u : E → F} (hu : MemBVVec Ω u) (T : F →L[ℝ] ℝ)
    (A : Set Ω) (v : E) : T (derivMeasureVec Ω u A v) = lineDerivMeasure Ω (T ∘ u) v A := by
  rw [(hu.lineDerivMeasure_clm_comp T v).2, derivMeasureVec_apply_apply]
  simp [map_sum, mul_comm]

/-- **The coordinates of `Du`**: for `u : E → ℝ^ι`, `(Du(A) v)_i = D_v u_i (A)`. -/
theorem MemBVVec.derivMeasureVec_apply_coord {ι : Type*} [Fintype ι] {u : E → EuclideanSpace ℝ ι}
    (hu : MemBVVec Ω u) (A : Set Ω) (v : E) (i : ι) :
    derivMeasureVec Ω u A v i = lineDerivMeasure Ω (fun x ↦ u x i) v A :=
  hu.clm_derivMeasureVec_apply (EuclideanSpace.proj i) A v

/-! ### The diffuse part of the chain rule -/

theorem MemBVVec.measurableSet_inter_approxDiscSetVec {u : E → F} (hu : MemBVVec Ω u) :
    MeasurableSet ((Ω : Set E) ∩ approxDiscSetVec u) := by
  have h : (Ω : Set E) ∩ approxDiscSetVec u =
      ⋃ i, (Ω : Set E) ∩ approxDiscSet (vcomp u i) := by
    ext x
    rw [← inter_iUnion]
    refine and_congr_right fun hx ↦ ?_
    rw [mem_approxDiscSetVec_iff hu hx, mem_iUnion]
  rw [h]
  exact MeasurableSet.iUnion fun i ↦ (hu i).measurableSet_inter_approxDiscSet

section Diffuse

variable {u : E → F} (hum : ∀ i, Measurable (vcomp u i)) (hu : MemBVVec Ω u) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {φ : F → ℝ} {K : ℝ≥0}
  (hφ1 : ContDiff ℝ 1 φ) (hφ : LipschitzWith K φ) (v : E)
include hum hu hp hφ1 hφ

theorem integrable_fderiv_mul_polarDensity (i : Fin (Module.finrank ℝ F)) :
    Integrable (fun z : Ω ↦ fderiv ℝ φ (vapLim u z) (vbasis F i) *
      polarDensity Ω (vcomp u i) z v) (totalVariation Ω (vcomp u i)) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  borelize F
  obtain ⟨hνm, hν1, -⟩ := (hu i).polarDensity_spec
  have hm1 : Measurable fun z : Ω ↦ fderiv ℝ φ (vapLim u z) (vbasis F i) :=
    ((hφ1.continuous_fderiv (by simp)).clm_apply continuous_const).measurable.comp
      ((measurable_vapLim hum).comp measurable_subtype_coe)
  have hm2 : Measurable fun z : Ω ↦ polarDensity Ω (vcomp u i) z v :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hνm
  refine Integrable.mono' (integrable_const (K * ‖v‖)) (hm1.mul hm2).aestronglyMeasurable ?_
  filter_upwards [hν1] with z hz
  rw [norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) K.coe_nonneg
  · refine ((fderiv ℝ φ (vapLim u z)).le_opNorm _).trans ?_
    rw [(vbasis F).orthonormal.1 i, mul_one]
    exact norm_fderiv_le_of_lipschitz ℝ hφ
  · simpa [hz] using (polarDensity Ω (vcomp u i) z).le_opNorm v

/-- The chain rule where `ũ` is in a small ball, up to a small multiple of `∑ |Du^i|`. -/
theorem abs_lineDerivMeasure_comp_sub_le (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) {y : F}
    {δ : ℝ} {ε : ℝ≥0} (hy : ∀ y' ∈ ball y δ, ‖fderiv ℝ φ y' - fderiv ℝ φ y‖ ≤ ε) {A : Set Ω}
    (hA : MeasurableSet A) (hAS : ∀ z ∈ A, (z : E) ∉ approxDiscSetVec u)
    (hAy : ∀ z ∈ A, vapLim u (z : E) ∈ ball y δ) :
    |lineDerivMeasure Ω (φ ∘ u) v A - ∑ i, ∫ z in A, fderiv ℝ φ (vapLim u z) (vbasis F i) *
      polarDensity Ω (vcomp u i) z v ∂(totalVariation Ω (vcomp u i))| ≤
      (2 * ‖v‖ * ε) * (∑ i, totalVariation Ω (vcomp u i)).real A := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  borelize F
  have hd : Differentiable ℝ φ := hφ1.differentiable (by simp)
  set T := fderiv ℝ φ y with hT
  -- the remainder
  have hL : LipschitzOnWith ε (fun y' ↦ φ y' - T y') (ball y δ) := by
    refine (convex_ball y δ).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y' _ ↦ (hd y').sub T.differentiableAt) fun y' hy' ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, fderiv_fun_sub (hd y') T.differentiableAt,
      ContinuousLinearMap.fderiv]
    exact hy y' hy'
  obtain ⟨r₀, hr₀L, hr₀0, c, hc⟩ : ∃ r₀ : F → ℝ, LipschitzWith ε r₀ ∧ r₀ 0 = 0 ∧
      ∃ c, ∀ y' ∈ ball y δ, φ y' - (T y' + r₀ y') = c := by
    obtain ⟨r, hrL, hr⟩ := hL.extend_real
    refine ⟨fun y' ↦ r y' - r 0, by simpa using hrL.sub (LipschitzWith.const (r 0)), sub_self _,
      r 0, fun y' hy' ↦ ?_⟩
    have h1 := hr hy'
    simp only at h1
    linarith
  have hum' : Measurable u := by
    have h : ∀ i, Measurable fun x ↦ vcomp u i x • vbasis F i := fun i ↦ (hum i).smul_const _
    rw [← vofComp_vcomp u]
    exact Finset.measurable_fun_sum Finset.univ fun i _ ↦ h i
  have hw₁ := hu.comp_lipschitz hum hφ h0
  have hR := hu.comp_lipschitz hum hr₀L (Or.inl hr₀0)
  obtain ⟨hTBV, hTD⟩ := hu.lineDerivMeasure_clm_comp T v
  have hw₂ := hTBV.add hR
  -- locality
  have hloc : lineDerivMeasure Ω (φ ∘ u) v A = lineDerivMeasure Ω (T ∘ u + r₀ ∘ u) v A := by
    have hAi : MeasurableSet (Subtype.val '' A : Set E) :=
      Ω.isOpen.measurableSet.subtype_image hA
    have h := hw₁.lineDerivMeasure_congr_of_approxLimit (hφ.continuous.measurable.comp hum')
      ((T.continuous.measurable.comp hum').add (hr₀L.continuous.measurable.comp hum')) hw₂ hp
      (c := c) v hAi ?_
    · rwa [Subtype.val_injective.preimage_image A] at h
    · rintro _ ⟨z, hz, rfl⟩ -
      have hl := hasApproxLimitVec_vapLim hum hu z.2 (hAS z hz)
      exact ⟨φ (vapLim u z), T (vapLim u z) + r₀ (vapLim u z),
        hl.comp_lipschitz hu.integrableOn z.2 hφ,
        hl.add_comp_lipschitz hu.integrableOn z.2 T.lipschitzWith hr₀L, hc _ (hAy z hz)⟩
  have hsplit : lineDerivMeasure Ω (T ∘ u + r₀ ∘ u) v A =
      (∑ i, T (vbasis F i) * lineDerivMeasure Ω (vcomp u i) v A) +
        lineDerivMeasure Ω (r₀ ∘ u) v A := by
    rw [hTBV.lineDerivMeasure_add hR, add_apply, hTD, sum_apply]
    simp only [smul_apply, smul_eq_mul]
  -- the estimates
  have hfin : ∀ i, totalVariation Ω (vcomp u i) A ≠ ∞ := fun i ↦ measure_ne_top _ _
  have hmsum : (∑ i, totalVariation Ω (vcomp u i)).real A =
      ∑ i, (totalVariation Ω (vcomp u i)).real A := by
    rw [measureReal_def, sum_apply, ENNReal.toReal_sum fun i _ ↦ hfin i]
    rfl
  have e1 : |lineDerivMeasure Ω (r₀ ∘ u) v A| ≤
      ‖v‖ * ε * (∑ i, totalVariation Ω (vcomp u i)).real A := by
    refine (abs_lineDerivMeasure_le _ v hA).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
    have h := totalVariation_comp_lipschitz_vec_le hu hum hr₀L (Or.inl hr₀0) A
    rw [smul_apply, smul_eq_mul] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) h
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h'
  have e2 : |∑ i, T (vbasis F i) * lineDerivMeasure Ω (vcomp u i) v A -
      ∑ i, ∫ z in A, fderiv ℝ φ (vapLim u z) (vbasis F i) *
        polarDensity Ω (vcomp u i) z v ∂(totalVariation Ω (vcomp u i))| ≤
      ‖v‖ * ε * (∑ i, totalVariation Ω (vcomp u i)).real A := by
    rw [← Finset.sum_sub_distrib, hmsum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    obtain ⟨hνm, hν1, hν2⟩ := (hu i).polarDensity_spec
    have hνi : Integrable (fun z ↦ polarDensity Ω (vcomp u i) z v)
        (totalVariation Ω (vcomp u i)) := by
      refine Integrable.mono' (integrable_const ‖v‖)
        (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hνm).aestronglyMeasurable ?_
      filter_upwards [hν1] with z hz
      simpa [hz] using (polarDensity Ω (vcomp u i) z).le_opNorm v
    rw [hν2 v hA, ← integral_const_mul, ← integral_sub (hνi.const_mul _).integrableOn
      (integrable_fderiv_mul_polarDensity hum hu hp hφ1 hφ v i).integrableOn, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const_ae' (hfin i).lt_top ?_
    filter_upwards [hν1] with z hz hzA
    rw [← sub_mul, norm_mul, mul_comm]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg v)
    · simpa [hz] using (polarDensity Ω (vcomp u i) z).le_opNorm v
    · rw [← sub_apply]
      refine ((T - fderiv ℝ φ (vapLim u z)).le_opNorm _).trans ?_
      rw [(vbasis F).orthonormal.1 i, mul_one, norm_sub_rev]
      exact hy _ (hAy z hzA)
  rw [hloc, hsplit]
  calc |_ + lineDerivMeasure Ω (r₀ ∘ u) v A - _|
      = |(∑ i, T (vbasis F i) * lineDerivMeasure Ω (vcomp u i) v A -
          ∑ i, ∫ z in A, fderiv ℝ φ (vapLim u z) (vbasis F i) *
            polarDensity Ω (vcomp u i) z v ∂(totalVariation Ω (vcomp u i))) +
          lineDerivMeasure Ω (r₀ ∘ u) v A| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **The diffuse part of the vector-valued chain rule**: on `Ω ∖ S_u`,
`D_v(φ ∘ u) = ∑ ∂_i φ(ũ) D_v u^i`. -/
theorem lineDerivMeasure_comp_vec_diffuse (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) {B : Set E}
    (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ u) v (Subtype.val ⁻¹' (B ∩ ((Ω : Set E) \ approxDiscSetVec u))) =
      ∑ i, ∫ x in B ∩ ((Ω : Set E) \ approxDiscSetVec u),
        fderiv ℝ φ (vapLim u x) (vbasis F i) * polarExt Ω (vcomp u i) x v
          ∂(varPush Ω (vcomp u i)) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  borelize F
  have hC : MeasurableSet (B ∩ ((Ω : Set E) \ approxDiscSetVec u)) := by
    rw [← sdiff_self_inter]
    exact hB.inter (Ω.isOpen.measurableSet.diff hu.measurableSet_inter_approxDiscSetVec)
  set S : Set Ω := Subtype.val ⁻¹' (B ∩ ((Ω : Set E) \ approxDiscSetVec u)) with hS
  have hSm : MeasurableSet S := measurable_subtype_coe hC
  set G : Fin (Module.finrank ℝ F) → Ω → ℝ := fun i z ↦
    fderiv ℝ φ (vapLim u z) (vbasis F i) * polarDensity Ω (vcomp u i) z v with hG
  have hGi := integrable_fderiv_mul_polarDensity hum hu hp hφ1 hφ v
  have hrhs : ∀ i, ∫ x in B ∩ ((Ω : Set E) \ approxDiscSetVec u),
      fderiv ℝ φ (vapLim u x) (vbasis F i) * polarExt Ω (vcomp u i) x v
        ∂(varPush Ω (vcomp u i)) = ∫ z in S, G i z ∂(totalVariation Ω (vcomp u i)) := fun i ↦ by
    rw [setIntegral_varPush]
    simp only [polarExt_coe, hG, hS]
  simp_rw [hrhs]
  set s : SignedMeasure Ω := lineDerivMeasure Ω (φ ∘ u) v -
    ∑ i, (totalVariation Ω (vcomp u i)).withDensityᵥ (G i) with hs
  have hsA : ∀ {A : Set Ω}, MeasurableSet A → s A = lineDerivMeasure Ω (φ ∘ u) v A -
      ∑ i, ∫ z in A, G i z ∂(totalVariation Ω (vcomp u i)) := fun {A} hA ↦ by
    rw [hs, sub_apply, sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ withDensityᵥ_apply (hGi i) hA
  set m := ∑ i, totalVariation Ω (vcomp u i) with hm
  have hsmall : ∀ ε : ℝ≥0, 0 < ε → |s S| ≤ (2 * ‖v‖ * ε) * m.real S := by
    intro ε hε
    have hcont := hφ1.continuous_fderiv (by simp)
    have hδ : ∀ y : F, ∃ δ > 0, ∀ y' ∈ ball y δ, ‖fderiv ℝ φ y' - fderiv ℝ φ y‖ ≤ ε := fun y ↦ by
      obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hcont y ε (by exact_mod_cast hε)
      exact ⟨δ, hδ, fun y' hy' ↦ by rw [← dist_eq_norm]; exact (h y' hy').le⟩
    choose δ hδ0 hδ1 using hδ
    obtain ⟨t, htc, htu⟩ := TopologicalSpace.countable_cover_nhds fun y ↦ ball_mem_nhds y (hδ0 y)
    have htne : t.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h, biUnion_empty] at htu
      exact empty_ne_univ htu
    obtain ⟨c, rfl⟩ := htc.exists_eq_range htne
    refine abs_signedMeasure_le_of_cover s m hSm
      (U := fun j ↦ {z : Ω | vapLim u (z : E) ∈ ball (c j) (δ (c j))}) (fun j ↦ ?_)
      (fun z _ ↦ ?_) fun j A hA hAS ↦ ?_
    · exact ((measurable_vapLim hum).comp measurable_subtype_coe) measurableSet_ball
    · have h : vapLim u (z : E) ∈ ⋃ x ∈ range c, ball x (δ x) := by rw [htu]; exact mem_univ _
      rw [biUnion_range] at h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨j, hj⟩
    · rw [hsA hA]
      exact abs_lineDerivMeasure_comp_sub_le hum hu hp hφ1 hφ v h0 (hδ1 (c j)) hA
        (fun z hz ↦ (hAS hz).1.2.2) fun z hz ↦ (hAS hz).2
  have hlim : Tendsto (fun ε : ℝ≥0 ↦ (2 * ‖v‖ * ε) * m.real S) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun ε : ℝ≥0 ↦ (2 * ‖v‖ * (ε : ℝ)) * m.real S := by fun_prop
    have h' := h.tendsto 0
    simp only [NNReal.coe_zero, mul_zero, zero_mul] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have h1 : |s S| ≤ 0 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hsmall)
  have h2 := abs_nonpos_iff.1 h1
  rw [hsA hSm, sub_eq_zero] at h2
  exact h2

end Diffuse

end BV
