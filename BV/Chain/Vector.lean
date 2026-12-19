/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.Vector.Jump
import BV.Vector.PolarDecomp

/-!
# Vol'pert's chain rule for vector-valued functions, and the jump part of `Du`

Let `u ∈ BV(Ω; F)` with polar decomposition `Du = σ |Du|`, and `φ : F → G` Lipschitz.

## Main declarations

* `derivMeasureVec_comp_eq`: if `φ` is of class `C¹`, then
  `D(φ ∘ u)(B) v = ∫_{B ∖ S_u} Dφ(ũ)(σ v) d|Du| + c ∫_{B ∩ S_u} (ν_u v) (φ(u⁺) - φ(u⁻)) dμH[n-1]`.
* `MemBVVec.derivMeasureVec_jump`: `Du = c (u⁺ - u⁻) ⊗ ν_u μH[n-1]` on `S_u`.
* `MemBVVec.varPushVec_restrict_jump`: `|Du| = c ‖u⁺ - u⁻‖ μH[n-1]` on `S_u`.
* `MemBVVec.ae_polarExtVec_jump`: `‖u⁺ - u⁻‖ σ = (u⁺ - u⁻) ⊗ ν_u` on `S_u` (so `σ` has rank one).
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

namespace BV

/-- The rank-one map `(φ(u⁺) - φ(u⁻)) ⊗ ν_u` at a jump point of `u`. -/
def jumpTensor (φ : F → G) (u : E → F) (x : E) : E →L[ℝ] G :=
  (jumpNormal u x).smulRight (φ (upperTrace u x) - φ (lowerTrace u x))

theorem jumpTensor_apply (φ : F → G) (u : E → F) (x v : E) :
    jumpTensor φ u x v = jumpNormal u x v • (φ (upperTrace u x) - φ (lowerTrace u x)) := rfl

/-- The `j`-th component of `φ`. -/
theorem lipschitzWith_inner_comp {φ : F → G} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (j : Fin (Module.finrank ℝ G)) :
    LipschitzWith K fun y ↦ inner ℝ (vbasis G j) (φ y) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [Real.dist_eq, ← inner_sub_right]
  exact (abs_inner_le_norm' j _).trans (by rw [← dist_eq_norm]; exact hφ.dist_le_mul y z)

theorem fderiv_clm_comp_apply {φ : F → G} (hφ1 : ContDiff ℝ 1 φ) (ℓ : G →L[ℝ] ℝ) (y w : F) :
    fderiv ℝ (fun y ↦ ℓ (φ y)) y w = ℓ (fderiv ℝ φ y w) := by
  have hd : HasFDerivAt φ (fderiv ℝ φ y) y := ((hφ1.differentiable (by simp)) y).hasFDerivAt
  exact congrArg (fun T : F →L[ℝ] ℝ ↦ T w) (ℓ.hasFDerivAt.comp y hd).fderiv

theorem fderiv_inner_comp_apply {φ : F → G} (hφ1 : ContDiff ℝ 1 φ)
    (j : Fin (Module.finrank ℝ G)) (y w : F) :
    fderiv ℝ (fun y ↦ inner ℝ (vbasis G j) (φ y)) y w =
      inner ℝ (vbasis G j) (fderiv ℝ φ y w) :=
  fderiv_clm_comp_apply hφ1 (innerSL ℝ (vbasis G j)) y w

theorem stronglyMeasurable_comp_pair [MeasurableSpace F] [BorelSpace F] {g : F × F → G}
    (hg : Continuous g) {X : Type*} [MeasurableSpace X] {a w : X → F} (ha : Measurable a)
    (hw : Measurable w) : StronglyMeasurable fun x ↦ g (a x, w x) :=
  hg.comp_stronglyMeasurable (ha.stronglyMeasurable.prodMk hw.stronglyMeasurable)

theorem norm_fderiv_apply_le {φ : F → G} {K : ℝ≥0} (hφ : LipschitzWith K φ) {C : ℝ} (a : F)
    {w : F} (hw : ‖w‖ ≤ C) : ‖fderiv ℝ φ a w‖ ≤ K * C :=
  ((fderiv ℝ φ a).le_opNorm _).trans
    (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hφ) hw (norm_nonneg _) K.coe_nonneg)

theorem integrable_fderiv_apply [MeasurableSpace F] [BorelSpace F] {φ : F → G}
    (hφ1 : ContDiff ℝ 1 φ) {K : ℝ≥0} (hφ : LipschitzWith K φ) {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {a w : X → F} (ha : Measurable a) (hw : Measurable w)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) : Integrable (fun x ↦ fderiv ℝ φ (a x) (w x)) μ := by
  have hm := stronglyMeasurable_comp_pair (g := fun q ↦ fderiv ℝ φ q.1 q.2)
    (hφ1.continuous_fderiv_apply one_ne_zero) ha hw
  refine Integrable.mono' (integrable_const (K * C)) hm.aestronglyMeasurable ?_
  filter_upwards [hC] with x hx using norm_fderiv_apply_le hφ _ hx

variable {u : E → F} (hum : ∀ i, Measurable (vcomp u i)) (hu : MemBVVec Ω u) {p : ℝ≥0}
  (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {φ : F → G} {K : ℝ≥0}
  (hφ : LipschitzWith K φ) (h0 : φ 0 = 0 ∨ volume (Ω : Set E) ≠ ∞)

include hum hu hφ h0 in
/-- **Lipschitz maps preserve vector-valued `BV` functions.** -/
theorem MemBVVec.comp_lipschitz_vec : MemBVVec Ω (φ ∘ u) := fun j ↦
  hu.comp_lipschitz hum (lipschitzWith_inner_comp hφ j)
    (h0.imp_left fun h ↦ by rw [h, inner_zero_right])

include hum hu hp hφ h0 in
theorem MemBVVec.integrableOn_jumpTensor :
    IntegrableOn (jumpTensor φ u) ((Ω : Set E) ∩ approxDiscSetVec u)
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  set S := (Ω : Set E) ∩ approxDiscSetVec u with hS
  have hSm : MeasurableSet S := hu.measurableSet_inter_approxDiscSetVec
  have hφj := lipschitzWith_inner_comp hφ
  have h0j : ∀ j, inner ℝ (vbasis G j) (φ 0) = 0 ∨ volume (Ω : Set E) ≠ ∞ := fun j ↦
    h0.imp_left fun h ↦ by rw [h, inner_zero_right]
  have hint : ∀ j, Integrable (((Ω : Set E) ∩ approxDiscSet (vcomp (φ ∘ u) j)).indicator
      fun x ↦ (apLimsup (vcomp (φ ∘ u) j) x - apLiminf (vcomp (φ ∘ u) j) x) •
        polarExt Ω (vcomp (φ ∘ u) j) x) μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := fun j ↦ by
    have hw := hu.comp_lipschitz hum (hφj j) (h0j j)
    exact (integrable_indicator_iff hw.measurableSet_inter_approxDiscSet).2
      (hw.integrableOn_jump (hu.measurable_comp hum hp (hφj j).continuous) hp)
  refine (integrable_finsetSum Finset.univ fun j _ ↦
    (vemb G j).integrable_comp (hint j)).integrableOn.congr ?_
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 fun j ↦
    hu.ae_jump_comp_eq hum hp (hφj j) (h0j j)), ae_restrict_mem hSm] with x hx hxS
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_vbasis fun i ↦ ?_
  rw [sum_apply, inner_sum]
  have h := fun j ↦ hx j hxS.1 hxS.2
  calc ∑ j, inner ℝ (vbasis G i) (vemb G j (((Ω : Set E) ∩ approxDiscSet
          (vcomp (φ ∘ u) j)).indicator (fun x ↦ (apLimsup (vcomp (φ ∘ u) j) x -
            apLiminf (vcomp (φ ∘ u) j) x) • polarExt Ω (vcomp (φ ∘ u) j) x) x) v)
      = ∑ j, inner ℝ (vbasis G i) (vemb G j ((inner ℝ (vbasis G j) (φ (upperTrace u x)) -
          inner ℝ (vbasis G j) (φ (lowerTrace u x))) • jumpNormal u x) v) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [h j]; rfl
    _ = inner ℝ (vbasis G i) (jumpTensor φ u x v) := by
        simp only [inner_vemb, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_apply,
          smul_eq_mul, jumpTensor_apply, inner_smul_right, inner_sub_right]
        ring

include hum hu hp hφ h0 in
/-- **The jump part of `D(φ ∘ u)`**: `D(φ ∘ u) = c (φ(u⁺) - φ(u⁻)) ⊗ ν_u μH[n-1]` on `S_u`. -/
theorem derivMeasureVec_comp_jump (v : E) {B : Set E} (hB : MeasurableSet B) :
    derivMeasureVec Ω (φ ∘ u) (Subtype.val ⁻¹' (B ∩ ((Ω : Set E) ∩ approxDiscSetVec u))) v =
      gaussGreenConst E • ∫ x in B ∩ ((Ω : Set E) ∩ approxDiscSetVec u), jumpTensor φ u x v
        ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hi := ((hu.integrableOn_jumpTensor hum hp hφ h0).mono_set
    (inter_subset_right (s := B))).apply_continuousLinearMap v
  refine ext_inner_vbasis fun j ↦ ?_
  have h1 := ((innerSL ℝ (vbasis G j)).integral_comp_comm hi).symm
  rw [inner_derivMeasureVec_apply_apply, inner_smul_right]
  refine (lineDerivMeasure_comp_vec_jump hum hu hp (lipschitzWith_inner_comp hφ j)
    (h0.imp_left fun h ↦ by rw [h, inner_zero_right]) v hB).trans ?_
  congr 1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)) h1.symm
  simp only [innerSL_apply_apply, jumpTensor_apply, inner_smul_right, inner_sub_right]
  ring

include hum hu hp hφ h0 in
/-- **Vol'pert's chain rule for vector-valued functions**: for `φ : F → G` of class `C¹` and
Lipschitz, and `Du = σ |Du|`,
`D(φ ∘ u)(B) v = ∫_{B ∖ S_u} Dφ(ũ)(σ v) d|Du| + c ∫_{B ∩ S_u} (ν_u v) (φ(u⁺) - φ(u⁻)) dμH[n-1]`. -/
theorem derivMeasureVec_comp_eq (hφ1 : ContDiff ℝ 1 φ) (v : E) {B : Set E} (hB : MeasurableSet B) :
    derivMeasureVec Ω (φ ∘ u) (Subtype.val ⁻¹' B) v =
      (∫ x in B ∩ ((Ω : Set E) \ approxDiscSetVec u),
        fderiv ℝ φ (vapLim u x) (polarExtVec Ω u x v) ∂(varPushVec Ω u)) +
      gaussGreenConst E • ∫ x in B ∩ ((Ω : Set E) ∩ approxDiscSetVec u),
        jumpNormal u x v • (φ (upperTrace u x) - φ (lowerTrace u x))
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  borelize F
  have hSm := hu.measurableSet_inter_approxDiscSetVec
  have hm1 : MeasurableSet (B ∩ ((Ω : Set E) \ approxDiscSetVec u)) := by
    rw [← sdiff_self_inter]; exact hB.inter (Ω.isOpen.measurableSet.diff hSm)
  set D := B ∩ ((Ω : Set E) \ approxDiscSetVec u) with hD
  have hd : Disjoint D (B ∩ ((Ω : Set E) ∩ approxDiscSetVec u)) :=
    disjoint_left.2 fun x hx hx' ↦ hx.2.2 hx'.2.2
  have hun : B ∩ (Ω : Set E) = D ∪ (B ∩ ((Ω : Set E) ∩ approxDiscSetVec u)) := by
    ext x
    by_cases hx : x ∈ approxDiscSetVec u <;> simp [hD, hx]
  have hpre : (Subtype.val ⁻¹' B : Set Ω) = Subtype.val ⁻¹' (B ∩ (Ω : Set E)) := by
    ext x; simp
  rw [hpre, hun, preimage_union, VectorMeasure.of_union (hd.preimage _) (measurable_subtype_coe hm1)
    (measurable_subtype_coe (hB.inter hSm)), add_apply,
    derivMeasureVec_comp_jump hum hu hp hφ h0 v hB]
  congr 1
  -- the diffuse part, componentwise
  have hσv : Measurable fun x ↦ polarExtVec Ω u x v :=
    (ContinuousLinearMap.apply ℝ F v).continuous.measurable.comp hu.measurable_polarExtVec
  have hσn : ∀ᵐ x ∂(varPushVec Ω u), ‖polarExtVec Ω u x v‖ ≤ ‖v‖ := by
    filter_upwards [hu.ae_norm_polarExtVec_le] with x hx
    exact ((polarExtVec Ω u x).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hx)
  have hi := integrable_fderiv_apply hφ1 hφ (measurable_vapLim hum) hσv hσn
  refine ext_inner_vbasis fun j ↦ ?_
  have h1 := ((innerSL ℝ (vbasis G j)).integral_comp_comm (hi.integrableOn (s := D))).symm
  rw [inner_derivMeasureVec_apply_apply]
  refine Eq.trans ?_ h1.symm
  have hφj1 : ContDiff ℝ 1 fun y ↦ inner ℝ (vbasis G j) (φ y) :=
    (innerSL ℝ (vbasis G j)).contDiff.comp hφ1
  refine (lineDerivMeasure_comp_vec_diffuse hum hu hp hφj1 (lipschitzWith_inner_comp hφ j) v
    (h0.imp_left fun h ↦ by rw [h, inner_zero_right]) hB).trans ?_
  have hterm : ∀ i, ∫ x in D, fderiv ℝ (fun y ↦ inner ℝ (vbasis G j) (φ y)) (vapLim u x)
        (vbasis F i) * polarExt Ω (vcomp u i) x v ∂(varPush Ω (vcomp u i)) =
      ∫ x in D, inner ℝ (vbasis G j) (fderiv ℝ φ (vapLim u x)
        (inner ℝ (vbasis F i) (polarExtVec Ω u x v) • vbasis F i)) ∂(varPushVec Ω u) := fun i ↦ by
    rw [setIntegral_varPush, setIntegral_varPushVec]
    simp only [polarExt_coe, polarExtVec_coe]
    rw [hu.setIntegral_mul_polarDensity i (fun z : Ω ↦
      fderiv ℝ (fun y ↦ inner ℝ (vbasis G j) (φ y)) (vapLim u z) (vbasis F i)) v
        (measurable_subtype_coe hm1)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [fderiv_inner_comp_apply hφ1, map_smul, inner_smul_right]
    ring
  refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
  rw [← integral_finsetSum _ fun i _ ↦ ?_]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    beta_reduce
    rw [← inner_sum, ← map_sum, (vbasis F).sum_repr', innerSL_apply_apply]
  · refine Integrable.integrableOn ((innerSL ℝ (vbasis G j)).integrable_comp ?_)
    have hwm : Measurable fun x ↦ inner ℝ (vbasis F i) (polarExtVec Ω u x v) • vbasis F i :=
      ((innerSL ℝ (vbasis F i)).continuous.measurable.comp hσv).smul_const _
    refine integrable_fderiv_apply hφ1 hφ (measurable_vapLim hum) hwm (C := ‖v‖) ?_
    filter_upwards [hσn] with x hx
    rw [norm_smul, (vbasis F).orthonormal.1 i, mul_one]
    exact (abs_inner_le_norm' i _).trans hx

/-! ### The jump part of `Du` -/

include hum hu hp

theorem MemBVVec.integrableOn_jumpTensor_id :
    IntegrableOn (jumpTensor id u) ((Ω : Set E) ∩ approxDiscSetVec u)
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] :=
  hu.integrableOn_jumpTensor hum hp LipschitzWith.id (Or.inl rfl)

/-- **The jump part of `Du`**: `Du = c (u⁺ - u⁻) ⊗ ν_u μH[n-1]` on `S_u`. -/
theorem MemBVVec.derivMeasureVec_jump (v : E) {B : Set E} (hB : MeasurableSet B) :
    derivMeasureVec Ω u (Subtype.val ⁻¹' (B ∩ ((Ω : Set E) ∩ approxDiscSetVec u))) v =
      gaussGreenConst E • ∫ x in B ∩ ((Ω : Set E) ∩ approxDiscSetVec u),
        jumpNormal u x v • (upperTrace u x - lowerTrace u x)
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] :=
  derivMeasureVec_comp_jump hum hu hp LipschitzWith.id (Or.inl rfl) v hB

/-- The two descriptions of `Du` on `S_u` as vector measures with density. -/
theorem MemBVVec.withDensityᵥ_jump :
    ((varPushVec Ω u).restrict ((Ω : Set E) ∩ approxDiscSetVec u)).withDensityᵥ
        (polarExtVec Ω u) =
      (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict
        ((Ω : Set E) ∩ approxDiscSetVec u)).withDensityᵥ
          (gaussGreenConst E • jumpTensor id u) := by
  have hSm := hu.measurableSet_inter_approxDiscSetVec
  have hi : Integrable (polarExtVec Ω u) (varPushVec Ω u) := by
    refine Integrable.mono' (integrable_const 1)
      hu.measurable_polarExtVec.aestronglyMeasurable ?_
    filter_upwards [hu.ae_norm_polarExtVec_le] with x hx using hx
  have hJ := hu.integrableOn_jumpTensor_id hum hp
  refine VectorMeasure.ext fun B hB ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [withDensityᵥ_apply hi.integrableOn hB, withDensityᵥ_apply (hJ.smul _) hB,
    Measure.restrict_restrict hB, Measure.restrict_restrict hB,
    ContinuousLinearMap.integral_apply hi.integrableOn v,
    ← hu.derivMeasureVec_preimage v (hB.inter hSm), hu.derivMeasureVec_jump hum hp v hB]
  simp only [Pi.smul_apply]
  rw [integral_smul, smul_apply,
    ContinuousLinearMap.integral_apply (hJ.mono_set inter_subset_right) v]
  rfl

theorem frobNorm_jumpTensor_id {x : E} (hx : x ∈ jumpSetVec u) :
    frobNorm (jumpTensor id u x) = ‖upperTrace u x - lowerTrace u x‖ := by
  rw [jumpTensor, frobNorm_smulRight, (isApproxJump_of_mem hx).1, one_mul]
  rfl

theorem norm_jumpTensor_id {x : E} (hx : x ∈ jumpSetVec u) :
    ‖jumpTensor id u x‖ = ‖upperTrace u x - lowerTrace u x‖ := by
  rw [jumpTensor, ContinuousLinearMap.norm_smulRight_apply, (isApproxJump_of_mem hx).1, one_mul]
  rfl

/-- **`|Du| = c ‖u⁺ - u⁻‖ μH[n-1]` on `S_u`.** -/
theorem MemBVVec.varPushVec_restrict_jump :
    (varPushVec Ω u).restrict ((Ω : Set E) ∩ approxDiscSetVec u) =
      (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict
        ((Ω : Set E) ∩ approxDiscSetVec u)).withDensity
          fun x ↦ ENNReal.ofReal (gaussGreenConst E * ‖upperTrace u x - lowerTrace u x‖) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hSm := hu.measurableSet_inter_approxDiscSetVec
  have hi : Integrable (polarExtVec Ω u) (varPushVec Ω u) := by
    refine Integrable.mono' (integrable_const 1)
      hu.measurable_polarExtVec.aestronglyMeasurable ?_
    filter_upwards [hu.ae_norm_polarExtVec_le] with x hx using hx
  have hJ := hu.integrableOn_jumpTensor_id hum hp
  have h := congrArg (fun m : VectorMeasure E (E →L[ℝ] F) ↦
    (m.mapRangeL (frobCLM E F)).variation (V := PiLp 2 fun _ : Fin (Module.finrank ℝ E) ↦ F))
    (hu.withDensityᵥ_jump hum hp)
  beta_reduce at h
  rw [variation_mapRangeL_frobCLM_withDensityᵥ hi.integrableOn,
    variation_mapRangeL_frobCLM_withDensityᵥ (hJ.smul _)] at h
  have h1 : ((varPushVec Ω u).restrict ((Ω : Set E) ∩ approxDiscSetVec u)).withDensity
      (fun x ↦ ENNReal.ofReal (frobNorm (polarExtVec Ω u x))) =
        (varPushVec Ω u).restrict ((Ω : Set E) ∩ approxDiscSetVec u) := by
    conv_rhs => rw [← withDensity_one (μ := (varPushVec Ω u).restrict _)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hu.ae_frobNorm_polarExtVec] with x hx
    rw [hx, ENNReal.ofReal_one]; rfl
  rw [h1] at h
  rw [h]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hu.ae_mem_jumpSetVec hum hp), ae_restrict_mem hSm] with x h2 h3
  rw [Pi.smul_apply, frobNorm_smul, frobNorm_jumpTensor_id hum hu hp (h2 h3.1 h3.2),
    abs_of_pos gaussGreenConst_pos]

/-- **On the jump set the polar density has rank one**: `‖u⁺ - u⁻‖ σ = (u⁺ - u⁻) ⊗ ν_u`. -/
theorem MemBVVec.ae_polarExtVec_jump :
    ∀ᵐ x ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)], x ∈ (Ω : Set E) → x ∈ approxDiscSetVec u →
      ∀ v, ‖upperTrace u x - lowerTrace u x‖ • polarExtVec Ω u x v =
        jumpNormal u x v • (upperTrace u x - lowerTrace u x) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have hSm := hu.measurableSet_inter_approxDiscSetVec
  set S := (Ω : Set E) ∩ approxDiscSetVec u with hS
  set μ := μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict S with hμ
  have hJ : Integrable (jumpTensor id u) μ := hu.integrableOn_jumpTensor_id hum hp
  have hc := gaussGreenConst_pos (E := E)
  set ρ : E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (gaussGreenConst E * ‖upperTrace u x - lowerTrace u x‖) with hρ
  have hρJ : (fun x ↦ ENNReal.ofReal (gaussGreenConst E * ‖jumpTensor id u x‖)) =ᵐ[μ] ρ := by
    filter_upwards [ae_restrict_of_ae (hu.ae_mem_jumpSetVec hum hp), ae_restrict_mem hSm] with
      x h2 h3
    rw [hρ, norm_jumpTensor_id hum hu hp (h2 h3.1 h3.2)]
  have hρm : AEMeasurable ρ μ :=
    (hJ.1.norm.aemeasurable.const_mul _).ennreal_ofReal.congr hρJ
  have hσi : Integrable (polarExtVec Ω u) (μ.withDensity ρ) := by
    rw [← hu.varPushVec_restrict_jump hum hp]
    refine Integrable.mono' (integrable_const 1)
      hu.measurable_polarExtVec.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hu.ae_norm_polarExtVec_le] with x hx using hx
  have hi : Integrable (fun x ↦ (ρ x).toReal • polarExtVec Ω u x) μ :=
    (integrable_withDensity_iff_integrable_smul₀' hρm
      (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)).1 hσi
  have h1 := hu.withDensityᵥ_jump hum hp
  rw [hu.varPushVec_restrict_jump hum hp, ← withDensityᵥ_smul_eq_withDensityᵥ_withDensity' hρm
    (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top) hi] at h1
  have h2 := (ae_restrict_iff' hSm).1 ((hi.withDensityᵥ_eq_iff (hJ.smul _)).1 h1)
  filter_upwards [h2] with x hx hxΩ hxS v
  have h3 := congrArg (fun T : E →L[ℝ] F ↦ T v) (hx ⟨hxΩ, hxS⟩)
  simp only [smul_apply, Pi.smul_apply, jumpTensor_apply, id] at h3
  rw [hρ, ENNReal.toReal_ofReal (by positivity), mul_smul] at h3
  exact smul_right_injective F hc.ne' h3

end BV
