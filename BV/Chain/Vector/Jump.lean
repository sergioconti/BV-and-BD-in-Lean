/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.FedererVolpert
import BV.Chain.Vector.Diffuse

/-!
# The jump set of a vector-valued `BV` function and the jump part of the chain rule

Let `u ∈ BV(Ω; F)`.

## Main declarations

* **Federer–Vol'pert**: `μH[n-1]`-a.e. point of `S_u` is a jump point
  (`MemBVVec.ae_mem_jumpSetVec`). Indeed, the normals of the components agree up to the sign at
  common jump points.
* For `φ : F → ℝ` Lipschitz, `D_v(φ ∘ u) = (φ(u⁺) - φ(u⁻)) ν_u v c μH[n-1]` on `S_u`
  (`lineDerivMeasure_comp_vec_jump`): the one-sided limits of `φ ∘ u` are `φ(u⁺)`, `φ(u⁻)`.
* **Vol'pert's chain rule** for `φ ∈ C¹` Lipschitz: `lineDerivMeasure_comp_vec_eq`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace BV

variable {u : E → F} (hum : ∀ i, Measurable (vcomp u i)) (hu : MemBVVec Ω u) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
include hum hu hp

/-- At `μH[n-1]`-a.e. point of `S_{u^i}`, `u` has a jump with normal `ν_{u^i}`. -/
theorem MemBVVec.ae_isApproxJump :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) →
      ∀ i, x ∈ approxDiscSet (vcomp u i) →
        ∃ a b : F, IsApproxJump u x a b (polarExt Ω (vcomp u i) x) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  filter_upwards [ae_all_iff.2 fun i ↦ (hu i).ae_isApproxJump (hum i) hp,
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      (hu i).ae_polarExt_eq_or_eq_neg (hum i) hp (hum j) (hu j)] with x h1 h2 hxΩ i hi
  obtain ⟨hJi, hlti⟩ := h1 i hxΩ hi
  set ν := polarExt Ω (vcomp u i) x with hν
  have hν0 := ne_zero_of_norm_eq_one hJi.1
  have key : ∀ j, ∃ a b : ℝ, HasApproxLimitHalf (vcomp u j) x ν a ∧
      HasApproxLimitHalf (vcomp u j) x (-ν) b := fun j ↦ by
    by_cases hj : x ∈ approxDiscSet (vcomp u j)
    · obtain ⟨hJj, -⟩ := h1 j hxΩ hj
      rcases h2 i j hxΩ hi hj with h | h
      · refine ⟨apLimsup (vcomp u j) x, apLiminf (vcomp u j) x, ?_, ?_⟩
        · rw [hν, h]; exact hJj.3
        · rw [hν, h]; exact hJj.4
      · refine ⟨apLiminf (vcomp u j) x, apLimsup (vcomp u j) x, ?_, ?_⟩
        · rw [hν, h]; exact hJj.4
        · rw [hν, h, neg_neg]; exact hJj.3
    · have hl := hasApproxLimit_apLiminf_of_notMem (hum j) (hu j).1 hxΩ hj
      have hI := integrableNear_of_mem (hu j).1 hxΩ
      exact ⟨_, _, HasApproxLimitVec.half hI hl hν0,
        HasApproxLimitVec.half hI hl (neg_ne_zero.2 hν0)⟩
  choose a b ha hb using key
  have hI := integrableNear_of_mem hu.integrableOn hxΩ
  have hin : ∀ (c : Fin (Module.finrank ℝ F) → ℝ) j,
      inner ℝ (vbasis F j) (∑ i, c i • vbasis F i) = c j := fun c j ↦
    inner_vofComp (fun i (_ : E) ↦ c i) j x
  refine ⟨∑ j, a j • vbasis F j, ∑ j, b j • vbasis F j, hJi.1, fun heq ↦ ?_,
    hasApproxLimitHalfVec_of_vcomp hI fun j ↦ by rw [hin]; exact ha j,
    hasApproxLimitHalfVec_of_vcomp hI fun j ↦ by rw [hin]; exact hb j⟩
  have hab : a i = b i := by rw [← hin a i, heq, hin b i]
  have hIi := integrableNear_of_mem (hu i).1 hxΩ
  refine notMem_approxDiscSetVec_of_half hIi hν0 (ha i) ?_ hi
  rw [hab]; exact hb i

/-- **Federer–Vol'pert**: `μH[n-1]`-a.e. point of `S_u` is a jump point. -/
theorem MemBVVec.ae_mem_jumpSetVec :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → x ∈ approxDiscSetVec u →
      x ∈ jumpSetVec u := by
  filter_upwards [hu.ae_isApproxJump hum hp] with x h hxΩ hxS
  obtain ⟨i, hi⟩ := (mem_approxDiscSetVec_iff hu hxΩ).1 hxS
  obtain ⟨a, b, hJ⟩ := h hxΩ i hi
  exact ⟨a, b, _, hJ⟩

/-- **`S_u` is countably `(n-1)`-rectifiable.** -/
theorem MemBVVec.exists_rectifiable_approxDiscSetVec :
    ∃ R : Set E, IsCountablyRectifiable R ∧
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (((Ω : Set E) ∩ approxDiscSetVec u) \ R) = 0 := by
  rcases isEmpty_or_nonempty (Fin (Module.finrank ℝ F)) with he | hne
  · obtain ⟨R, hR, -⟩ := (memBV_zero (Ω := Ω)).exists_rectifiable_approxDiscSet
      measurable_const hp
    refine ⟨R, hR, measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
    obtain ⟨i, -⟩ := (mem_approxDiscSetVec_iff hu hx.1.1).1 hx.1.2
    exact he.elim i
  · choose R hR hR0 using fun i ↦ (hu i).exists_rectifiable_approxDiscSet (hum i) hp
    refine ⟨⋃ i, R i, isCountablyRectifiable_iUnion R hR,
      measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hR0)⟩
    obtain ⟨i, hi⟩ := (mem_approxDiscSetVec_iff hu hx.1.1).1 hx.1.2
    exact mem_iUnion.2 ⟨i, ⟨hx.1.1, hi⟩, fun h ↦ hx.2 (mem_iUnion.2 ⟨i, h⟩)⟩

theorem MemBVVec.measurable_comp {φ : F → ℝ} (hφ : Continuous φ) : Measurable (φ ∘ u) := by
  borelize F
  have h : ∀ i, Measurable fun x ↦ vcomp u i x • vbasis F i := fun i ↦ (hum i).smul_const _
  have hum' : Measurable u := by
    rw [← vofComp_vcomp u]
    exact Finset.measurable_fun_sum Finset.univ fun i _ ↦ h i
  exact hφ.measurable.comp hum'

/-- **The jump of `w = φ ∘ u`**: `(φ(u⁺) - φ(u⁻)) ν_u = (w⁺ - w⁻) ν_w` at `μH[n-1]`-a.e. point of
`S_u ∩ S_w`, and `φ(u⁺) = φ(u⁻)` at a.e. point of `S_u ∖ S_w`. -/
theorem MemBVVec.ae_jump_comp_eq {φ : F → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → x ∈ approxDiscSetVec u →
      (φ (upperTrace u x) - φ (lowerTrace u x)) • jumpNormal u x =
        ((Ω : Set E) ∩ approxDiscSet (φ ∘ u)).indicator
          (fun x ↦ (apLimsup (φ ∘ u) x - apLiminf (φ ∘ u) x) • polarExt Ω (φ ∘ u) x) x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set w := φ ∘ u with hw
  have hwBV : MemBV Ω w := hu.comp_lipschitz hum hφ h0
  have hwm : Measurable w := hu.measurable_comp hum hp hφ.continuous
  filter_upwards [hu.ae_mem_jumpSetVec hum hp, hwBV.ae_isApproxJump hwm hp] with x hxJ hxw hxΩ hxS
  have hJ := isApproxJump_of_mem (hxJ hxΩ hxS)
  have hIu := integrableNear_of_mem hu.integrableOn hxΩ
  have hI := integrableNear_of_mem hwBV.1 hxΩ
  have h3 : HasApproxLimitHalfVec w x (jumpNormal u x) (φ (upperTrace u x)) :=
    hJ.3.comp_lipschitz hIu hφ
  have h4 : HasApproxLimitHalfVec w x (-jumpNormal u x) (φ (lowerTrace u x)) :=
    hJ.4.comp_lipschitz hIu hφ
  by_cases hx : x ∈ approxDiscSet w
  · rw [indicator_of_mem (show x ∈ (Ω : Set E) ∩ approxDiscSet w from ⟨hxΩ, hx⟩)]
    have hne : φ (upperTrace u x) ≠ φ (lowerTrace u x) := fun heq ↦
      notMem_approxDiscSetVec_of_half hI (ne_zero_of_norm_eq_one hJ.1) h3 (by rw [heq]; exact h4) hx
    rcases (hxw hxΩ hx).1.unique hI ⟨hJ.1, hne, h3, h4⟩ with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · rw [e1, e2, e3]
    · rw [e1, e2, e3, smul_neg, ← neg_smul, neg_sub]
  · rw [indicator_of_notMem (show x ∉ (Ω : Set E) ∩ approxDiscSet w from fun h ↦ hx h.2)]
    have heq : φ (upperTrace u x) = φ (lowerTrace u x) := by
      by_contra hne
      exact hx (mem_approxDiscSetVec_of_mem_jumpSetVec hI ⟨_, _, _, hJ.1, hne, h3, h4⟩)
    rw [heq, sub_self, zero_smul]

/-- **The jump part of the vector-valued chain rule**, for every Lipschitz `φ`:
`D_v(φ ∘ u)(B ∩ S_u) = c ∫_{B ∩ S_u} (φ(u⁺) - φ(u⁻)) ν_u v dμH[n-1]`. -/
theorem lineDerivMeasure_comp_vec_jump {φ : F → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) (v : E) {B : Set E} (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ u) v (Subtype.val ⁻¹' (B ∩ ((Ω : Set E) ∩ approxDiscSetVec u))) =
      gaussGreenConst E * ∫ x in B ∩ ((Ω : Set E) ∩ approxDiscSetVec u),
        (φ (upperTrace u x) - φ (lowerTrace u x)) * jumpNormal u x v
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set w := φ ∘ u with hw
  have hwBV : MemBV Ω w := hu.comp_lipschitz hum hφ h0
  have hwm : Measurable w := hu.measurable_comp hum hp hφ.continuous
  have hWm := hwBV.measurableSet_inter_approxDiscSet
  set S := B ∩ ((Ω : Set E) ∩ approxDiscSetVec u) with hS
  have hSm : MeasurableSet S := hB.inter hu.measurableSet_inter_approxDiscSetVec
  -- `|Dw|` does not charge `S_u ∖ S_w`
  have hzero : varPush Ω w (S \ ((Ω : Set E) ∩ approxDiscSet w)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun i ↦
      hwBV.varPush_diff_approxDiscSet_eq_zero hwm hp (hu i).measurableSet_inter_approxDiscSet
        ((hu i).sigmaFinite_restrict_approxDiscSet (hum i) hp))
    obtain ⟨i, hi⟩ := (mem_approxDiscSetVec_iff hu hx.1.2.1).1 hx.1.2.2
    exact mem_iUnion.2 ⟨i, ⟨hx.1.2.1, hi⟩, fun h ↦ hx.2 ⟨hx.1.2.1, h⟩⟩
  have h1 : lineDerivMeasure Ω w v (Subtype.val ⁻¹' S) =
      lineDerivMeasure Ω w v (Subtype.val ⁻¹' (S ∩ ((Ω : Set E) ∩ approxDiscSet w))) := by
    conv_lhs => rw [← inter_union_sdiff S ((Ω : Set E) ∩ approxDiscSet w), preimage_union]
    rw [VectorMeasure.of_union (disjoint_sdiff_inter.symm.preimage _)
      (measurable_subtype_coe (hSm.inter hWm)) (measurable_subtype_coe (hSm.diff hWm)),
      lineDerivMeasure_eq_zero_of_varPush v (hSm.diff hWm) hzero, add_zero]
  rw [h1, hwBV.lineDerivMeasure_jump hwm hp v (hSm.inter hWm) inter_subset_right]
  congr 1
  rw [← setIntegral_indicator hWm]
  refine setIntegral_congr_ae hSm ?_
  filter_upwards [hu.ae_jump_comp_eq hum hp hφ h0] with x hx hxS
  have h := congrArg (fun T : E →L[ℝ] ℝ ↦ T v) (hx hxS.2.1 hxS.2.2)
  simp only [smul_apply, smul_eq_mul] at h
  rw [h]
  by_cases hxW : x ∈ (Ω : Set E) ∩ approxDiscSet w
  · rw [indicator_of_mem hxW, indicator_of_mem hxW]; rfl
  · rw [indicator_of_notMem hxW, indicator_of_notMem hxW]; rfl

/-- **Vol'pert's chain rule for vector-valued functions.** For `u ∈ BV(Ω; F)` and `φ : F → ℝ` of
class `C¹` and Lipschitz,
`D_v(φ ∘ u)(B) = ∑ ∫_{B ∖ S_u} ∂_i φ(ũ) dD_v u^i + c ∫_{B ∩ S_u} (φ(u⁺) - φ(u⁻)) ν_u v dμH[n-1]`. -/
theorem lineDerivMeasure_comp_vec_eq {φ : F → ℝ} {K : ℝ≥0} (hφ1 : ContDiff ℝ 1 φ)
    (hφ : LipschitzWith K φ) (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) (v : E) {B : Set E}
    (hB : MeasurableSet B) :
    lineDerivMeasure Ω (φ ∘ u) v (Subtype.val ⁻¹' B) =
      (∑ i, ∫ x in B ∩ ((Ω : Set E) \ approxDiscSetVec u),
        fderiv ℝ φ (vapLim u x) (vbasis F i) * polarExt Ω (vcomp u i) x v
          ∂(varPush Ω (vcomp u i))) +
      gaussGreenConst E * ∫ x in B ∩ ((Ω : Set E) ∩ approxDiscSetVec u),
        (φ (upperTrace u x) - φ (lowerTrace u x)) * jumpNormal u x v
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hSm := hu.measurableSet_inter_approxDiscSetVec
  have hm1 : MeasurableSet (B ∩ ((Ω : Set E) \ approxDiscSetVec u)) := by
    rw [← sdiff_self_inter]; exact hB.inter (Ω.isOpen.measurableSet.diff hSm)
  have hd : Disjoint (B ∩ ((Ω : Set E) \ approxDiscSetVec u))
      (B ∩ ((Ω : Set E) ∩ approxDiscSetVec u)) :=
    disjoint_left.2 fun x hx hx' ↦ hx.2.2 hx'.2.2
  rw [← lineDerivMeasure_comp_vec_diffuse hum hu hp hφ1 hφ v h0 hB,
    ← lineDerivMeasure_comp_vec_jump hum hu hp hφ h0 v hB, ← VectorMeasure.of_union (hd.preimage _)
      (measurable_subtype_coe hm1) (measurable_subtype_coe (hB.inter hSm))]
  congr 1
  ext x
  by_cases hx : (x : E) ∈ approxDiscSetVec u <;> simp [hx]

end BV
