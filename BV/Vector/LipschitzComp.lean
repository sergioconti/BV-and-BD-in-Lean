/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.ForMathlib.LipschitzApprox
import BV.Inequalities.LipschitzBV
import BV.Inequalities.SmoothVariation
import BV.Vector.Basic

/-!
# Lipschitz functions of vector-valued `BV` functions

For `u ∈ BV(Ω; F)` and `r : F → ℝ` Lipschitz with constant `L` (and `r 0 = 0` if `|Ω| = ∞`) the
composition `r ∘ u` is in `BV(Ω)` and `|D(r ∘ u)| ≤ L ∑ |Du^i|`. The proof mollifies both `r` and
`u`.

## Main declarations

* `variation_comp_lipschitz_vec_le`: `V(r ∘ u, Ω) ≤ L ∑ V(u^i, Ω)`.
* `MemBVVec.comp_lipschitz`, `totalVariation_comp_lipschitz_vec_le`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω Ω' : Opens E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

open TestFunction

namespace BV

/-- The function with components `w i` in the standard basis. -/
def vofComp (w : Fin (Module.finrank ℝ F) → E → ℝ) : E → F := fun x ↦ ∑ i, w i x • vbasis F i

theorem vofComp_vcomp (u : E → F) : vofComp (vcomp u) = u := by
  funext x; exact (vbasis F).sum_repr' (u x)

theorem norm_vofComp_sub_le (w w' : Fin (Module.finrank ℝ F) → E → ℝ) (x : E) :
    ‖(vofComp w x : F) - vofComp w' x‖ ≤ ∑ i, |w i x - w' i x| := by
  rw [vofComp, vofComp, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← sub_smul, norm_smul, (vbasis F).orthonormal.1 i, mul_one, Real.norm_eq_abs]

/-- For smooth `w` and `R`, `‖∇(R ∘ w)‖ ≤ L ∑ ‖∇w^i‖`. -/
theorem enorm_fderiv_comp_vofComp_le {R : F → ℝ} (hR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) R)
    {L : ℝ≥0} (hRL : LipschitzWith L R) {w : Fin (Module.finrank ℝ F) → E → ℝ}
    (hw : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w i)) (x : E) :
    ‖fderiv ℝ (R ∘ vofComp w) x‖ₑ ≤ L * ∑ i, ‖fderiv ℝ (w i) x‖ₑ := by
  have hd : HasFDerivAt (vofComp w : E → F)
      (∑ i, (fderiv ℝ (w i) x).smulRight (vbasis F i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      (((hw i).differentiable (by simp)) x).hasFDerivAt.smul_const (vbasis F i)
  have hc := ((hR.differentiable (by simp)) (vofComp w x)).hasFDerivAt.comp x hd
  rw [hc.fderiv]
  have h1 : ‖(fderiv ℝ R (vofComp w x)).comp
      (∑ i, (fderiv ℝ (w i) x).smulRight (vbasis F i))‖ ≤ L * ∑ i, ‖fderiv ℝ (w i) x‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hRL) ?_ (norm_nonneg _) L.coe_nonneg
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, (vbasis F).orthonormal.1 i, mul_one]
  calc ‖(fderiv ℝ R (vofComp w x)).comp (∑ i, (fderiv ℝ (w i) x).smulRight (vbasis F i))‖ₑ
      ≤ ENNReal.ofReal (L * ∑ i, ‖fderiv ℝ (w i) x‖) := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h1
    _ = L * ∑ i, ‖fderiv ℝ (w i) x‖ₑ := by
        rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ norm_nonneg _]
        simp only [ofReal_norm]

variable {r : F → ℝ} {L : ℝ≥0} (hr : LipschitzWith L r) {u : E → F}

/-- **`V(r ∘ u, Ω) ≤ L ∑ V(u^i, Ω)`** for an `L`-Lipschitz `r`. -/
theorem variation_comp_lipschitz_vec_le (hr : LipschitzWith L r) (hu : MemBVVec Ω u) :
    variation Ω (r ∘ u) ≤ L * ∑ i, variation Ω (vcomp u i) := by
  have hSfin : (L : ℝ≥0∞) * ∑ i, variation Ω (vcomp u i) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 fun i _ ↦ (hu i).2.ne)
  refine variation_le_iff.2 fun Φ hΦ ↦ ?_
  rw [← ENNReal.ofReal_toReal hSfin]
  refine ENNReal.ofReal_le_ofReal ?_
  set S := ((L : ℝ≥0∞) * ∑ i, variation Ω (vcomp u i)).toReal
  -- the geometry
  set K₀ : Set E := tsupport Φ with hK₀
  have hK₀c : IsCompact K₀ := Φ.hasCompactSupport
  obtain ⟨δ, hδ, hδΩ⟩ := hK₀c.exists_cthickening_subset_open Ω.isOpen Φ.tsupport_subset
  set V : Opens E := ⟨thickening (δ / 2) K₀, isOpen_thickening⟩ with hV
  set K₁ : Set E := cthickening (δ / 4) K₀ with hK₁
  have hK₁c : IsCompact K₁ := hK₀c.cthickening
  have hK₁V : K₁ ⊆ V := cthickening_subset_thickening' (by linarith) (by linarith) _
  set U : Opens E := ⟨interior K₁, isOpen_interior⟩ with hU
  have hK₀U : K₀ ⊆ U := (self_subset_thickening (by linarith : 0 < δ / 4) K₀).trans
    (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  have hUΩ : (U : Set E) ⊆ Ω := interior_subset.trans (hK₁V.trans
    ((thickening_subset_cthickening _ _).trans ((cthickening_mono (by linarith) _).trans hδΩ)))
  have hVball : ∀ x ∈ V, closedBall x (δ / 2) ⊆ (Ω : Set E) := fun x hx y hy ↦ hδΩ (by
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
    refine mem_cthickening_of_dist_le y z δ K₀ hz ?_
    have := dist_triangle y x z
    have := mem_closedBall.1 hy
    linarith)
  -- the test field, seen on `U`
  set ΦU : 𝓓(U, E) := ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, hK₀U⟩ with hΦU
  have hdivU : ∀ x, divCLM ΦU x = divCLM Φ x := fun x ↦ by
    have : (⇑ΦU : E → E) = ⇑Φ := rfl
    exact divCLM_congr this x
  obtain ⟨C, hC⟩ := (divCLM Φ).hasCompactSupport.exists_bound_of_continuous (divCLM Φ).continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set f₁ : Fin (Module.finrank ℝ F) → E → ℝ := fun i ↦ (Ω : Set E).indicator (vcomp u i)
  have hf₁ : ∀ i, Integrable (f₁ i) := fun i ↦
    (integrable_indicator_iff Ω.isOpen.measurableSet).2 (hu i).1
  set m : ℝ := (volume K₀).toReal
  set d : ℝ := (Module.finrank ℝ F : ℝ)
  -- the `ε`-estimate
  have key : ∀ ε : ℝ, 0 < ε → ∫ x, (r ∘ u) x * divCLM Φ x ≤ S + C * (ε * m + L * (d * ε)) := by
    intro ε hε
    choose η hη hηf using fun i ↦ exists_integral_norm_mollifyFun_sub_le volume (hf₁ i) hε
    obtain ⟨ηm, hηm, hηle⟩ : ∃ ηm > 0, ∀ i, ηm ≤ η i := by
      rcases isEmpty_or_nonempty (Fin (Module.finrank ℝ F)) with he | hne
      · exact ⟨1, one_pos, fun i ↦ he.elim i⟩
      · obtain ⟨i₀, hi₀⟩ := Finite.exists_min η
        exact ⟨η i₀, hη i₀, hi₀⟩
    obtain ⟨ρ, hρ⟩ := exists_bump_rOut_lt (E := E) (lt_min hηm (half_pos hδ))
    obtain ⟨R, hRs, hRL, hRr⟩ := hr.exists_contDiff_approx hε
    set w : Fin (Module.finrank ℝ F) → E → ℝ := fun i ↦ mollifyFun ρ volume (f₁ i)
    have hws : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w i) := fun i ↦
      contDiff_mollifyFun ρ (hf₁ i)
    have hwf : ∀ i, ∫ x, ‖w i x - f₁ i x‖ ≤ ε := fun i ↦
      hηf i ρ (hρ.trans_le ((min_le_left _ _).trans (hηle i)))
    have hwi : ∀ i, Integrable (w i) := fun i ↦ integrable_mollifyFun volume ρ (hf₁ i)
    have hWs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (R ∘ vofComp w) :=
      hRs.comp (ContDiff.sum fun i _ ↦ (hws i).smul contDiff_const)
    -- the smooth function
    have h1 : ∫ x, (R ∘ vofComp w) x * divCLM Φ x ≤ S := by
      have hle : ENNReal.ofReal (∫ x, (R ∘ vofComp w) x * divCLM Φ x) ≤
          (L : ℝ≥0∞) * ∑ i, variation Ω (vcomp u i) := by
        calc ENNReal.ofReal (∫ x, (R ∘ vofComp w) x * divCLM Φ x)
            = ENNReal.ofReal (∫ x, (R ∘ vofComp w) x * divCLM ΦU x) := by simp only [hdivU]
          _ ≤ variation U (R ∘ vofComp w) := le_variation ΦU hΦ
          _ ≤ ∫⁻ x in U, ‖fderiv ℝ (R ∘ vofComp w) x‖ₑ :=
              variation_le_lintegral_enorm_fderiv_of_contDiffOn
                (hWs.of_le (by simp)).contDiffOn
          _ ≤ ∫⁻ x in U, L * ∑ i, ‖fderiv ℝ (w i) x‖ₑ :=
              lintegral_mono fun x ↦ enorm_fderiv_comp_vofComp_le hRs hRL hws x
          _ = L * ∑ i, ∫⁻ x in U, ‖fderiv ℝ (w i) x‖ₑ := by
              rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_finsetSum _ fun i _ ↦
                ((hws i).continuous_fderiv (by simp)).measurable.eNorm]
          _ ≤ L * ∑ i, variation Ω (vcomp u i) := by
              gcongr with i _
              refine (lintegral_enorm_fderiv_le_variation_of_contDiff (hws i) hK₁c hK₁V).trans ?_
              exact variation_mollifyFun_le (hu i).1 ρ fun x hx ↦
                (closedBall_subset_closedBall ((hρ.trans_le (min_le_right _ _)).le)).trans
                  (hVball x hx)
      have := ENNReal.toReal_mono hSfin hle
      exact (le_max_left _ _).trans (by rwa [ENNReal.toReal_ofReal'] at this)
    -- the error
    have hdiff : ∀ x, ‖(r ∘ u) x * divCLM Φ x - (R ∘ vofComp w) x * divCLM Φ x‖ ≤
        C * (K₀.indicator (fun _ ↦ ε) x + L * ∑ i, ‖w i x - f₁ i x‖) := fun x ↦ by
      rw [← sub_mul, norm_mul, mul_comm]
      by_cases hx : x ∈ K₀
      · refine mul_le_mul (hC x) ?_ (norm_nonneg _) hC0
        have hxΩ : x ∈ (Ω : Set E) := Φ.tsupport_subset hx
        rw [Set.indicator_of_mem hx, Function.comp_apply, Function.comp_apply, Real.norm_eq_abs]
        have e1 : |r (u x) - r (vofComp w x)| ≤ L * ∑ i, ‖w i x - f₁ i x‖ := by
          have h := hr.dist_le_mul (u x) (vofComp w x)
          rw [Real.dist_eq, dist_comm, dist_eq_norm] at h
          refine h.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
          conv_lhs => rw [← vofComp_vcomp u]
          refine (norm_vofComp_sub_le _ _ x).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
          rw [Real.norm_eq_abs]; simp only [f₁, Set.indicator_of_mem hxΩ]
        have e2 := hRr (vofComp w x)
        calc |r (u x) - R (vofComp w x)|
            = |(r (u x) - r (vofComp w x)) - (R (vofComp w x) - r (vofComp w x))| := by ring_nf
          _ ≤ |r (u x) - r (vofComp w x)| + |R (vofComp w x) - r (vofComp w x)| := abs_sub _ _
          _ ≤ _ := by linarith
      · have : divCLM Φ x = 0 := divCLM_eq_zero_of_notMem_tsupport Φ hx
        rw [this, norm_zero, zero_mul, Set.indicator_of_notMem hx, zero_add]
        exact mul_nonneg hC0 (mul_nonneg L.coe_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _))
    have hI : Integrable fun x ↦ ∑ i, ‖w i x - f₁ i x‖ :=
      integrable_finsetSum _ fun i _ ↦ ((hwi i).sub (hf₁ i)).norm
    have hK₀i : Integrable (K₀.indicator fun _ ↦ ε) :=
      (integrable_indicator_iff hK₀c.measurableSet).2 (integrableOn_const hK₀c.measure_lt_top.ne)
    have hbi : Integrable fun x ↦ C * (K₀.indicator (fun _ ↦ ε) x + L * ∑ i, ‖w i x - f₁ i x‖) :=
      (hK₀i.add (hI.const_mul _)).const_mul _
    have hRi : Integrable fun x ↦ (R ∘ vofComp w) x * divCLM Φ x :=
      (hWs.continuous.mul (divCLM Φ).continuous).integrable_of_hasCompactSupport
        (divCLM Φ).hasCompactSupport.mul_left
    by_cases hri : Integrable fun x ↦ (r ∘ u) x * divCLM Φ x
    swap
    · rw [integral_undef hri]
      have hm : 0 ≤ m := ENNReal.toReal_nonneg
      have hd : 0 ≤ d := Nat.cast_nonneg _
      have hS : 0 ≤ S := ENNReal.toReal_nonneg
      have := L.coe_nonneg
      positivity
    have h2 := norm_integral_le_of_norm_le hbi (ae_of_all _ hdiff)
    rw [integral_sub hri hRi, integral_const_mul, integral_add hK₀i (hI.const_mul _),
      integral_const_mul, integral_indicator hK₀c.measurableSet, setIntegral_const,
      integral_finsetSum (f := fun i x ↦ ‖w i x - f₁ i x‖) _
        fun i _ ↦ ((hwi i).sub (hf₁ i)).norm, smul_eq_mul] at h2
    have h3 : ∑ i, ∫ x, ‖w i x - f₁ i x‖ ≤ d * ε := by
      refine (Finset.sum_le_sum fun i _ ↦ hwf i).trans (le_of_eq ?_)
      simp [d]
    have h4 : C * (volume.real K₀ * ε + L * ∑ i, ∫ x, ‖w i x - f₁ i x‖) ≤
        C * (ε * m + L * (d * ε)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (le_of_eq (mul_comm _ _)) ?_) hC0
      exact mul_le_mul_of_nonneg_left h3 L.coe_nonneg
    have h5 := (le_abs_self _).trans (h2.trans h4)
    linarith
  -- `ε → 0`
  have hlim : Tendsto (fun ε : ℝ ↦ S + C * (ε * m + L * (d * ε))) (𝓝[>] 0) (𝓝 S) := by
    have : Continuous fun ε : ℝ ↦ S + C * (ε * m + L * (d * ε)) := by fun_prop
    have h := this.tendsto 0
    simp only [zero_mul, mul_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ key ε hε)

theorem integrableOn_comp_lipschitz_vec (hr : LipschitzWith L r)
    (h0 : r 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) (hum : ∀ i, Measurable (vcomp u i))
    (hu : MemBVVec Ω u) : IntegrableOn (r ∘ u) Ω := by
  have hum' : StronglyMeasurable u := by
    rw [← vofComp_vcomp u]
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (hum i).stronglyMeasurable.smul_const _
  have hui : IntegrableOn u Ω := by
    rw [← vofComp_vcomp u]
    exact integrable_finsetSum _ fun i _ ↦ (hu i).1.smul_const _
  have h1 : IntegrableOn (fun x ↦ r (u x) - r 0) Ω := by
    refine Integrable.mono' (hui.norm.const_mul L)
      ((hr.continuous.comp_stronglyMeasurable hum').aestronglyMeasurable.sub
        aestronglyMeasurable_const) (ae_of_all _ fun x ↦ ?_)
    have := hr.dist_le_mul (u x) 0
    rwa [dist_zero_right, dist_eq_norm] at this
  rcases h0 with h0 | h0
  · simpa [h0, Function.comp_def] using h1
  · refine (h1.add (integrableOn_const (C := r 0) h0)).congr (ae_of_all _ fun x ↦ ?_)
    simp

/-- **Lipschitz functions of `BV(Ω; F)` functions are in `BV(Ω)`.** -/
theorem MemBVVec.comp_lipschitz (hu : MemBVVec Ω u) (hum : ∀ i, Measurable (vcomp u i))
    (hr : LipschitzWith L r) (h0 : r 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) : MemBV Ω (r ∘ u) :=
  ⟨integrableOn_comp_lipschitz_vec hr h0 hum hu, (variation_comp_lipschitz_vec_le hr hu).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.sum_lt_top.2 fun i _ ↦ (hu i).2))⟩

theorem MemBVVec.mono (hu : MemBVVec Ω u) (h : Ω' ≤ Ω) : MemBVVec Ω' u := fun i ↦ (hu i).mono h

/-- **`|D(r ∘ u)| ≤ L ∑ |Du^i|`.** -/
theorem totalVariation_comp_lipschitz_vec_le (hu : MemBVVec Ω u)
    (hum : ∀ i, Measurable (vcomp u i)) (hr : LipschitzWith L r)
    (h0 : r 0 = 0 ∨ volume (Ω : Set E) ≠ ∞) :
    totalVariation Ω (r ∘ u) ≤ (L : ℝ≥0∞) • ∑ i, totalVariation Ω (vcomp u i) := by
  have hru := hu.comp_lipschitz hum hr h0
  set ν : Measure Ω := (L : ℝ≥0∞) • ∑ i, totalVariation Ω (vcomp u i) with hν
  have hνf : IsFiniteMeasure ν := by
    rw [hν]
    exact Measure.smul_finite _ ENNReal.coe_ne_top
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [A.measure_eq_iInf_isOpen ν]
  refine le_iInf₂ fun W hW ↦ le_iInf fun hWo ↦ (measure_mono hW).trans ?_
  -- open sets
  obtain ⟨W', hW'o, rfl⟩ := hWo
  set Ω' : Opens E := ⟨(Ω : Set E) ∩ W', Ω.isOpen.inter hW'o⟩ with hΩ'
  have hle : Ω' ≤ Ω := inter_subset_left
  have hpre : (Subtype.val ⁻¹' W' : Set Ω) = Subtype.val ⁻¹' (Ω' : Set E) := by
    ext x; simp [hΩ']
  rw [hpre, hru.totalVariation_eq_variation_of_le hle, hν, smul_apply,
    sum_apply, smul_eq_mul]
  simp_rw [fun i ↦ (hu i).totalVariation_eq_variation_of_le hle]
  exact variation_comp_lipschitz_vec_le hr (hu.mono hle)

end BV
