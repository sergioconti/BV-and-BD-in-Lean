/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.ReducedBoundary
import BV.Vector.TotalVariation

/-!
# Polar decomposition of the derivative of a vector-valued `BV` function

For `u ∈ BV(Ω; F)` there is a Borel `σ : Ω → (E →L[ℝ] F)` with `|σ|_F = 1` `|Du|`-a.e. and
`Du = σ |Du|`. Here `|·|_F` is the Frobenius norm (`frobNorm`), and `|Du|` the total variation with
respect to this norm. For the operator norm, `|Du|_op = ‖σ‖ |Du|`.

## Main declarations

* `MemBVVec.exists_polar`, `polarDensityVec`, `MemBVVec.polarDensityVec_spec`.
* `MemBVVec.setIntegral_mul_polarDensity`: `∫ h dD_v u^i = ∫ h ⟪b_i, σ v⟫ d|Du|`.
* `MemBVVec.opVariationVec_eq`, `MemBVVec.exists_polar_op`: the version for the operator norm.
* `varPushVec`, `polarExtVec`: `|Du|` and `σ` as a measure and a function on `E`;
  `MemBVVec.polarExtVec_spec`, `MemBVVec.polarExtVec_unique`: its properties and uniqueness.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace BV

theorem ext_inner_vbasis {a b : F} (h : ∀ i, inner ℝ (vbasis F i) a = inner ℝ (vbasis F i) b) :
    a = b := by
  rw [← (vbasis F).sum_repr' a, ← (vbasis F).sum_repr' b]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

theorem inner_vemb (i j : Fin (Module.finrank ℝ F)) (T : E →L[ℝ] ℝ) (v : E) :
    inner ℝ (vbasis F j) (vemb F i T v) = if i = j then T v else 0 := by
  simp [vemb, inner_smul_right, orthonormal_iff_ite.1 (vbasis F).orthonormal, eq_comm]

variable (Ω) in
/-- The density `⟪b_i, σ ·⟫` of `D u^i` with respect to `|Du|`. -/
def polarComp (u : E → F) (i : Fin (Module.finrank ℝ F)) (x : Ω) : E →L[ℝ] ℝ :=
  ((totalVariation Ω (vcomp u i)).rnDeriv (totalVariationVec Ω u) x).toReal •
    polarDensity Ω (vcomp u i) x

variable (Ω) in
/-- **The polar density `σ` of `Du`.** -/
def polarDensityVec (u : E → F) (x : Ω) : E →L[ℝ] F := ∑ i, vemb F i (polarComp Ω u i x)

theorem inner_polarDensityVec (u : E → F) (x : Ω) (v : E) (i : Fin (Module.finrank ℝ F)) :
    inner ℝ (vbasis F i) (polarDensityVec Ω u x v) =
      ((totalVariation Ω (vcomp u i)).rnDeriv (totalVariationVec Ω u) x).toReal *
        polarDensity Ω (vcomp u i) x v := by
  rw [polarDensityVec, sum_apply, inner_sum]
  simp [inner_vemb, polarComp, inner_smul_right]

variable {u : E → F} (hu : MemBVVec Ω u)
include hu

/-- `∫_A h dD_v u^i = ∫_A h ⟪b_i, σ v⟫ d|Du|`. -/
theorem MemBVVec.setIntegral_mul_polarDensity (i : Fin (Module.finrank ℝ F)) (h : Ω → ℝ) (v : E)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∫ x in A, h x * polarDensity Ω (vcomp u i) x v ∂(totalVariation Ω (vcomp u i)) =
      ∫ x in A, h x * inner ℝ (vbasis F i) (polarDensityVec Ω u x v)
        ∂(totalVariationVec Ω u) := by
  have hac := Measure.absolutelyContinuous_of_le (totalVariation_comp_le (Ω := Ω) u i)
  rw [← setIntegral_rnDeriv_smul hac hA]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [inner_polarDensityVec, smul_eq_mul]
  ring

theorem MemBVVec.integrable_polarComp (i : Fin (Module.finrank ℝ F)) :
    Measurable (polarComp Ω u i) ∧ Integrable (polarComp Ω u i) (totalVariationVec Ω u) := by
  obtain ⟨hνm, hν1, -⟩ := (hu i).polarDensity_spec
  have hac := Measure.absolutelyContinuous_of_le (totalVariation_comp_le (Ω := Ω) u i)
  have hm : Measurable (polarComp Ω u i) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.smul hνm
  refine ⟨hm, (integrable_rnDeriv_smul_iff hac).2 ?_⟩
  refine Integrable.mono' (integrable_const 1) hνm.aestronglyMeasurable ?_
  filter_upwards [hν1] with x hx using hx.le

theorem MemBVVec.measurable_polarDensityVec : Measurable (polarDensityVec Ω u) :=
  Finset.measurable_fun_sum Finset.univ fun i _ ↦
    (vemb F i).continuous.measurable.comp (hu.integrable_polarComp i).1

theorem MemBVVec.integrable_polarDensityVec :
    Integrable (polarDensityVec Ω u) (totalVariationVec Ω u) :=
  integrable_finsetSum _ fun i _ ↦ (vemb F i).integrable_comp (hu.integrable_polarComp i).2

theorem MemBVVec.derivMeasureVec_eq_withDensityᵥ :
    derivMeasureVec Ω u = (totalVariationVec Ω u).withDensityᵥ (polarDensityVec Ω u) := by
  have hi := hu.integrable_polarDensityVec
  refine VectorMeasure.ext fun A hA ↦ ContinuousLinearMap.ext fun v ↦ ?_
  refine ext_inner_vbasis fun i ↦ ?_
  have h1 := ((innerSL ℝ (vbasis F i)).integral_comp_comm
    ((hi.integrableOn (s := A)).apply_continuousLinearMap v)).symm
  rw [inner_derivMeasureVec_apply_apply, withDensityᵥ_apply hi hA,
    ContinuousLinearMap.integral_apply hi.integrableOn v, (hu i).polarDensity_spec.2.2 v hA]
  refine Eq.trans ?_ h1.symm
  simpa using hu.setIntegral_mul_polarDensity i (fun _ ↦ 1) v hA

/-- **Polar decomposition of `Du`**: `Du = σ |Du|` with `|σ|_F = 1` `|Du|`-a.e. -/
theorem MemBVVec.polarDensityVec_spec :
    Measurable (polarDensityVec Ω u) ∧
      (∀ᵐ x ∂(totalVariationVec Ω u), frobNorm (polarDensityVec Ω u x) = 1) ∧
      ∀ {A : Set Ω}, MeasurableSet A →
        derivMeasureVec Ω u A = ∫ x in A, polarDensityVec Ω u x ∂(totalVariationVec Ω u) := by
  have hi := hu.integrable_polarDensityVec
  have hm := hu.measurable_polarDensityVec
  have hD := hu.derivMeasureVec_eq_withDensityᵥ
  refine ⟨hm, ?_, fun {A} hA ↦ by rw [hD, withDensityᵥ_apply hi hA]⟩
  set μ := totalVariationVec Ω u with hμ
  have hvar : μ = μ.withDensity fun x ↦ ENNReal.ofReal (frobNorm (polarDensityVec Ω u x)) := by
    conv_lhs => rw [hμ, totalVariationVec, hD, variation_mapRangeL_frobCLM_withDensityᵥ hi]
  have hfm : Measurable fun x ↦ ENNReal.ofReal (frobNorm (polarDensityVec Ω u x)) :=
    (measurable_frobNorm.comp hm).ennreal_ofReal
  have hae : (fun x ↦ ENNReal.ofReal (frobNorm (polarDensityVec Ω u x))) =ᵐ[μ] fun _ ↦ 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (μ := μ) hfm.aemeasurable
      aemeasurable_const fun A hA _ ↦ ?_
    rw [← withDensity_apply _ hA, ← hvar]; simp
  filter_upwards [hae] with x hx
  exact ENNReal.ofReal_eq_one.1 hx

/-- The operator norm of the polar density is at most one. -/
theorem MemBVVec.ae_norm_polarDensityVec_le :
    ∀ᵐ x ∂(totalVariationVec Ω u), ‖polarDensityVec Ω u x‖ ≤ 1 := by
  filter_upwards [hu.polarDensityVec_spec.2.1] with x hx
  exact (norm_le_frobNorm _).trans hx.le

/-- **The variation with respect to the operator norm**: `|Du|_op = ‖σ‖ |Du|`. -/
theorem MemBVVec.opVariationVec_eq :
    opVariationVec Ω u = (totalVariationVec Ω u).withDensity fun x ↦ ‖polarDensityVec Ω u x‖ₑ := by
  rw [opVariationVec, hu.derivMeasureVec_eq_withDensityᵥ,
    Measure.variation_withDensityᵥ hu.integrable_polarDensityVec]

/-- **Polar decomposition for the operator norm**: `Du = σ' |Du|_op` with `‖σ'‖ = 1`. -/
theorem MemBVVec.exists_polar_op : ∃ σ' : Ω → (E →L[ℝ] F), Measurable σ' ∧
    (∀ᵐ x ∂(opVariationVec Ω u), ‖σ' x‖ = 1) ∧ ∀ {A : Set Ω}, MeasurableSet A →
      derivMeasureVec Ω u A = ∫ x in A, σ' x ∂(opVariationVec Ω u) := by
  obtain ⟨hm, -, hD⟩ := hu.polarDensityVec_spec
  set σ := polarDensityVec Ω u with hσ
  have hne : Measurable fun x ↦ ‖σ x‖ₑ := hm.eNorm
  refine ⟨fun x ↦ ‖σ x‖⁻¹ • σ x, hm.norm.inv.smul hm, ?_, fun {A} hA ↦ ?_⟩
  · rw [hu.opVariationVec_eq, ae_withDensity_iff hne]
    refine ae_of_all _ fun x hx ↦ ?_
    have h0 : ‖σ x‖ ≠ 0 := fun h ↦ hx (by rw [← ofReal_norm, h, ENNReal.ofReal_zero])
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · rw [hD hA, hu.opVariationVec_eq, restrict_withDensity hA,
      integral_withDensity_eq_integral_toReal_smul hne (ae_of_all _ fun x ↦ eNorm_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    beta_reduce
    rw [toReal_eNorm, smul_smul]
    by_cases h0 : ‖σ x‖ = 0
    · rw [norm_eq_zero.1 h0, smul_zero]
    · rw [mul_inv_cancel₀ h0, one_smul]

omit hu

/-! ### Extension to `E` -/

variable (Ω) in
/-- `|Du|` (Frobenius norm) as a measure on `E`. -/
def varPushVec (u : E → F) : Measure E := (totalVariationVec Ω u).map Subtype.val

instance (u : E → F) : IsFiniteMeasure (varPushVec Ω u) := by
  unfold varPushVec; infer_instance

variable (Ω) in
/-- The polar density `σ` as a function on `E` (`0` outside of `Ω`). -/
def polarExtVec (u : E → F) : E → (E →L[ℝ] F) :=
  Function.extend Subtype.val (polarDensityVec Ω u) 0

theorem polarExtVec_coe (u : E → F) (x : Ω) : polarExtVec Ω u x = polarDensityVec Ω u x :=
  Subtype.val_injective.extend_apply _ _ _

theorem MemBVVec.measurable_polarExtVec (hu : MemBVVec Ω u) : Measurable (polarExtVec Ω u) :=
  measurableEmbedding_val.measurable_extend hu.measurable_polarDensityVec measurable_const

theorem MemBVVec.ae_frobNorm_polarExtVec (hu : MemBVVec Ω u) :
    ∀ᵐ x ∂(varPushVec Ω u), frobNorm (polarExtVec Ω u x) = 1 := by
  refine measurableEmbedding_val.ae_map_iff.2 ?_
  filter_upwards [hu.polarDensityVec_spec.2.1] with x hx
  rw [polarExtVec_coe, hx]

theorem MemBVVec.ae_norm_polarExtVec_le (hu : MemBVVec Ω u) :
    ∀ᵐ x ∂(varPushVec Ω u), ‖polarExtVec Ω u x‖ ≤ 1 := by
  filter_upwards [hu.ae_frobNorm_polarExtVec] with x hx
  exact (norm_le_frobNorm _).trans hx.le

theorem setIntegral_varPushVec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (u : E → F)
    (f : E → G) (B : Set E) :
    ∫ x in B, f x ∂(varPushVec Ω u) =
      ∫ z in Subtype.val ⁻¹' B, f z ∂(totalVariationVec Ω u) := by
  rw [varPushVec, measurableEmbedding_val.setIntegral_map]

/-- `Du(B) v = ∫_B σ v d|Du|`. -/
theorem MemBVVec.derivMeasureVec_preimage (hu : MemBVVec Ω u) (v : E) {B : Set E}
    (hB : MeasurableSet B) : derivMeasureVec Ω u (Subtype.val ⁻¹' B) v =
      ∫ x in B, polarExtVec Ω u x v ∂(varPushVec Ω u) := by
  have hA : MeasurableSet (Subtype.val ⁻¹' B : Set Ω) := measurable_subtype_coe hB
  rw [setIntegral_varPushVec, hu.polarDensityVec_spec.2.2 hA,
    ContinuousLinearMap.integral_apply hu.integrable_polarDensityVec.integrableOn v]
  simp only [polarExtVec_coe]

/-- The polar density on `E`: measurable, `|σ|_F = 1` `|Du|`-a.e., `0` outside `Ω`, and
`Du = σ |Du|`. -/
theorem MemBVVec.polarExtVec_spec (hu : MemBVVec Ω u) :
    Measurable (polarExtVec Ω u) ∧
      (∀ᵐ x ∂(varPushVec Ω u), frobNorm (polarExtVec Ω u x) = 1) ∧
      (∀ x ∉ (Ω : Set E), polarExtVec Ω u x = 0) ∧
      ∀ (v : E) {B : Set E}, MeasurableSet B →
        derivMeasureVec Ω u (Subtype.val ⁻¹' B) v =
          ∫ x in B, polarExtVec Ω u x v ∂(varPushVec Ω u) := by
  refine ⟨hu.measurable_polarExtVec, hu.ae_frobNorm_polarExtVec, fun x hx ↦ ?_,
    fun v _ hB ↦ hu.derivMeasureVec_preimage v hB⟩
  rw [polarExtVec, Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)]
  rfl

/-- **Uniqueness of the polar density**: any integrable `σ'` with `Du = σ' |Du|` agrees with
`polarExtVec Ω u` `|Du|`-a.e. -/
theorem MemBVVec.polarExtVec_unique (hu : MemBVVec Ω u) {σ' : E → E →L[ℝ] F}
    (hσ' : Integrable σ' (varPushVec Ω u))
    (h : ∀ (v : E) {B : Set E}, MeasurableSet B →
      derivMeasureVec Ω u (Subtype.val ⁻¹' B) v = ∫ x in B, σ' x v ∂(varPushVec Ω u)) :
    σ' =ᵐ[varPushVec Ω u] polarExtVec Ω u := by
  have hσ : Integrable (polarExtVec Ω u) (varPushVec Ω u) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      hu.measurable_polarExtVec.aestronglyMeasurable ?_
    filter_upwards [hu.ae_norm_polarExtVec_le] with x hx using hx
  set b := Module.finBasis ℝ E
  have hv : ∀ j, (fun x ↦ σ' x (b j)) =ᵐ[varPushVec Ω u] fun x ↦ polarExtVec Ω u x (b j) :=
    fun j ↦ Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hσ'.apply_continuousLinearMap _)
      (hσ.apply_continuousLinearMap _) fun B hB _ ↦ by
        rw [← h _ hB, hu.derivMeasureVec_preimage _ hB]
  filter_upwards [ae_all_iff.2 hv] with x hx
  exact ContinuousLinearMap.coe_injective (b.ext fun j ↦ by simpa using hx j)

end BV
