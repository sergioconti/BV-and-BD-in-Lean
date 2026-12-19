/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Structure.ThetaIndependence
import BV.DeGiorgi.PerimeterDensityLimit

/-!
# The half-space density is `κ ω_{n-1}`

`thetaConst E = volumeScale E * ω_{n-1}`, where `volumeScale E` is the `volume` of an orthonormal
parallelepiped (`= 1` for the standard Lebesgue measure) and `ω_{n-1}` is the volume of the unit
ball of `ℝ^{n-1}`. The computation is a Fubini argument in orthonormal coordinates.

## Main declarations

* `volumeScale E`: the volume `κ` of an orthonormal parallelepiped; `volumeScale_eq_one`.
* `thetaConst_eq`: `thetaConst E = κ ω_{n-1}`.
* `thetaConst_eq_omega_of_volumeScale_eq_one`: `thetaConst E = ω_{n-1}` if `κ = 1`.
-/

open MeasureTheory Set Metric Filter Topology LineDeriv
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace BV

section Pi

theorem fin_cons_eq_add {m : ℕ} (t : ℝ) (y : Fin m → ℝ) :
    (Fin.cons t y : Fin (m + 1) → ℝ) = (Fin.cons 0 y : Fin (m + 1) → ℝ) + t • Pi.single 0 1 := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

theorem hasDerivAt_comp_cons {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (Fin.cons s y))
      (lineDeriv ℝ f (Fin.cons t y) (Pi.single 0 1)) t := by
  have hd : DifferentiableAt ℝ f (Fin.cons t y : Fin (m + 1) → ℝ) :=
    (hf.differentiable (by simp)) _
  have h1 : HasDerivAt (fun s : ℝ ↦ (Fin.cons s y : Fin (m + 1) → ℝ))
      (Pi.single 0 1 : Fin (m + 1) → ℝ) t := by
    have : (fun s : ℝ ↦ (Fin.cons s y : Fin (m + 1) → ℝ)) =
        fun s ↦ (Fin.cons 0 y : Fin (m + 1) → ℝ) + s • Pi.single 0 1 := by
      funext s; exact fin_cons_eq_add s y
    rw [this]
    simpa using ((hasDerivAt_id t).smul_const (Pi.single 0 1 : Fin (m + 1) → ℝ)).const_add
      (Fin.cons 0 y : Fin (m + 1) → ℝ)
  have := hd.hasFDerivAt.comp_hasDerivAt t h1
  rwa [← hd.lineDeriv_eq_fderiv] at this

theorem exists_cons_eq_zero {m : ℕ} {g : (Fin (m + 1) → ℝ) → ℝ} (hg : HasCompactSupport g) :
    ∃ R : ℝ, ∀ (y : Fin m → ℝ) (t : ℝ), R < |t| → g (Fin.cons t y) = 0 := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun y t ht ↦ ?_⟩
  by_contra hne
  have hmem : (Fin.cons t y : Fin (m + 1) → ℝ) ∈ tsupport g :=
    subset_closure (Function.mem_support.2 hne)
  have h1 := hR hmem
  rw [mem_closedBall_zero_iff] at h1
  have h2 : |t| ≤ ‖(Fin.cons t y : Fin (m + 1) → ℝ)‖ := by
    have := norm_le_pi_norm (Fin.cons t y : Fin (m + 1) → ℝ) 0
    simpa using this
  linarith

/-- Fubini in `ℝ^{m+1}`: `-∫ 1_{x₀>0} ∂_{e₀} f = ∫ f(0, y) dy`. -/
theorem integral_halfSpace_lineDeriv_pi {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    ∫ x, ({x : Fin (m + 1) → ℝ | 0 < x 0} : Set _).indicator (fun _ ↦ (1 : ℝ)) x *
        lineDeriv ℝ f x (Pi.single 0 1) = -∫ y : Fin m → ℝ, f (Fin.cons 0 y) := by
  set h : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
    ({x : Fin (m + 1) → ℝ | 0 < x 0} : Set _).indicator (fun _ ↦ (1 : ℝ)) x *
      lineDeriv ℝ f x (Pi.single 0 1) with hh
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 with he
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  -- integrability of `h`
  have hcont : Continuous fun x ↦ lineDeriv ℝ f x (Pi.single 0 1 : Fin (m + 1) → ℝ) := by
    have : (fun x ↦ lineDeriv ℝ f x (Pi.single 0 1 : Fin (m + 1) → ℝ)) =
        fun x ↦ fderiv ℝ f x (Pi.single 0 1) := by
      funext x; exact ((hf.differentiable (by simp)) x).lineDeriv_eq_fderiv
    rw [this]
    exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcs : HasCompactSupport fun x ↦ lineDeriv ℝ f x (Pi.single 0 1 : Fin (m + 1) → ℝ) := by
    have : (fun x ↦ lineDeriv ℝ f x (Pi.single 0 1 : Fin (m + 1) → ℝ)) =
        fun x ↦ fderiv ℝ f x (Pi.single 0 1) := by
      funext x; exact ((hf.differentiable (by simp)) x).lineDeriv_eq_fderiv
    rw [this]
    exact hc.fderiv_apply (𝕜 := ℝ) _
  have hint : Integrable h := by
    refine Integrable.mono' (hcont.integrable_of_hasCompactSupport hcs).norm ?_ ?_
    · exact ((measurable_const.indicator (measurableSet_lt measurable_const
        (measurable_pi_apply 0))).mul hcont.measurable).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ ({x : Fin (m + 1) → ℝ | 0 < x 0} : Set _)
      · simp [hh, hx]
      · simp [hh, hx]
  have h1 : ∫ x, h x = ∫ p : ℝ × (Fin m → ℝ), h (e.symm p) := by
    have := hmp.integral_comp' (g := fun p ↦ h (e.symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at this
    exact this
  have hint2 : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ h (e.symm p)) volume := by
    refine (hmp.integrable_comp_emb e.measurableEmbedding).1 ?_
    simpa [Function.comp_def] using hint
  rw [h1, Measure.volume_eq_prod, integral_prod_symm _ hint2]
  have hinner : ∀ y : Fin m → ℝ, ∫ t : ℝ, h (e.symm (t, y)) = -f (Fin.cons 0 y) := by
    intro y
    have hsymm : ∀ t : ℝ, e.symm (t, y) = (Fin.cons t y : Fin (m + 1) → ℝ) := by
      intro t
      simp [he, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hsymm]
    set φ' : ℝ → ℝ := fun t ↦ lineDeriv ℝ f (Fin.cons t y) (Pi.single 0 1) with hφ'
    have hfun : ∀ t : ℝ, h (Fin.cons t y) = (Ioi (0 : ℝ)).indicator φ' t := by
      intro t
      by_cases ht : 0 < t
      · simp [hh, hφ', ht]
      · simp [hh, hφ', ht]
    simp_rw [hfun]
    rw [integral_indicator measurableSet_Ioi]
    obtain ⟨R, hR⟩ := exists_cons_eq_zero hc
    obtain ⟨R', hR'⟩ := exists_cons_eq_zero hcs
    have hcc : Continuous fun t : ℝ ↦ (Fin.cons t y : Fin (m + 1) → ℝ) := by
      have : (fun t : ℝ ↦ (Fin.cons t y : Fin (m + 1) → ℝ)) =
          fun t ↦ (Fin.cons 0 y : Fin (m + 1) → ℝ) + t • Pi.single 0 1 := by
        funext t; exact fin_cons_eq_add t y
      rw [this]; fun_prop
    have hφint : IntegrableOn φ' (Ioi 0) := by
      have hco : Continuous φ' := hcont.comp hcc
      have hcs' : HasCompactSupport φ' := by
        refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R') fun t ht ↦ ?_
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at ht
        exact hR' y t ht
      exact (hco.integrable_of_hasCompactSupport hcs').integrableOn
    have hlim : Tendsto (fun t : ℝ ↦ f (Fin.cons t y)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop R] with t ht
      exact (hR y t (lt_of_lt_of_le ht (le_abs_self t))).symm
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t : ℝ ↦ f (Fin.cons t y))
      (f' := φ') (a := 0) (m := 0) (fun t _ ↦ hasDerivAt_comp_cons hf y t) hφint hlim
    rw [this]; simp
  simp_rw [hinner, integral_neg]

end Pi

section Coord

open MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

variable {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E)

/-- Coordinates with respect to an orthonormal basis. -/
def coordEquiv : E ≃L[ℝ] (Fin (m + 1) → ℝ) := b.toBasis.equivFun.toContinuousLinearEquiv

theorem coordEquiv_apply (y : E) (i : Fin (m + 1)) : coordEquiv b y i = inner ℝ (b i) y := by
  simp [coordEquiv, OrthonormalBasis.repr_apply_apply]

theorem coordEquiv_symm_norm_sq (x : Fin (m + 1) → ℝ) :
    ‖(coordEquiv b).symm x‖ ^ 2 = ∑ i, x i ^ 2 := by
  have h : (coordEquiv b).symm x = b.repr.symm (WithLp.toLp 2 x) := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    ext i
    rw [coordEquiv_apply, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [h, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
  simp [sq_abs]

theorem coordEquiv_basis (i j : Fin (m + 1)) :
    coordEquiv b (b i) j = if j = i then 1 else 0 := by
  rw [coordEquiv_apply]
  simp [OrthonormalBasis.inner_eq_ite]

theorem coordEquiv_preimage_piIcc01 :
    (coordEquiv b) ⁻¹' (TopologicalSpace.PositiveCompacts.piIcc01 (Fin (m + 1)) : Set _) =
      parallelepiped b := by
  rw [← OrthonormalBasis.coe_toBasis b, parallelepiped_basis_eq]
  ext y
  simp [coordEquiv, TopologicalSpace.PositiveCompacts.piIcc01, Pi.le_def, forall_and]

theorem map_coordEquiv_volume :
    (volume : Measure E).map (coordEquiv b) = volume (parallelepiped b) • volume := by
  have : IsAddHaarMeasure ((volume : Measure E).map (coordEquiv b)) :=
    (coordEquiv b).isAddHaarMeasure_map _
  have := addHaarMeasure_unique ((volume : Measure E).map (coordEquiv b))
    (TopologicalSpace.PositiveCompacts.piIcc01 (Fin (m + 1)))
  rw [addHaarMeasure_eq_volume_pi] at this
  rw [this, Measure.map_apply (coordEquiv b).continuous.measurable
    (TopologicalSpace.PositiveCompacts.piIcc01 (Fin (m + 1))).isCompact.measurableSet,
    coordEquiv_preimage_piIcc01]

theorem lineDeriv_comp_coordEquiv {g : (Fin (m + 1) → ℝ) → ℝ} (y v : E) :
    lineDeriv ℝ (g ∘ coordEquiv b) y v = lineDeriv ℝ g (coordEquiv b y) (coordEquiv b v) := by
  unfold lineDeriv
  simp [map_add, map_smul]

theorem halfSpacePairing_coord {ψ : E → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hc : HasCompactSupport ψ) :
    halfSpacePairing (innerSL ℝ (b 0)) (b 0) ψ = (volume (parallelepiped b)).toReal *
      ∫ y : Fin m → ℝ, ψ ((coordEquiv b).symm (Fin.cons 0 y)) := by
  set Φ := coordEquiv b with hΦ
  set ψ' : (Fin (m + 1) → ℝ) → ℝ := ψ ∘ Φ.symm with hψ'def
  have hψ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ' := hψ.comp Φ.symm.contDiff
  have hc' : HasCompactSupport ψ' := hc.comp_homeomorph Φ.symm.toHomeomorph
  have hψeq : ψ = ψ' ∘ Φ := by
    funext y; simp [hψ'def]
  have hb0 : Φ (b 0) = Pi.single 0 1 := by
    ext j; rw [hΦ, coordEquiv_basis]; simp [Pi.single_apply]
  set G : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
    ({x : Fin (m + 1) → ℝ | 0 < x 0} : Set _).indicator (fun _ ↦ (1 : ℝ)) x *
      lineDeriv ℝ ψ' x (Pi.single 0 1) with hG
  have hint : ∀ y : E, ({y : E | 0 < innerSL ℝ (b 0) y} : Set E).indicator (fun _ ↦ (1 : ℝ)) y *
      lineDeriv ℝ ψ y (b 0) = G (Φ y) := by
    intro y
    have h1 : lineDeriv ℝ ψ y (b 0) = lineDeriv ℝ ψ' (Φ y) (Pi.single 0 1) := by
      rw [hψeq, lineDeriv_comp_coordEquiv, hb0]
    rw [h1]
    change _ = ({x : Fin (m + 1) → ℝ | 0 < x 0} : Set _).indicator (fun _ ↦ (1 : ℝ)) (Φ y) *
      lineDeriv ℝ ψ' (Φ y) (Pi.single 0 1)
    have h2 : innerSL ℝ (b 0) y = Φ y 0 := by rw [hΦ, coordEquiv_apply]; rfl
    by_cases hy : 0 < Φ y 0
    · have hy' : 0 < innerSL ℝ (b 0) y := by rwa [h2]
      rw [Set.indicator_of_mem (show y ∈ {y : E | 0 < innerSL ℝ (b 0) y} from hy'),
        Set.indicator_of_mem (show Φ y ∈ {x : Fin (m + 1) → ℝ | 0 < x 0} from hy)]
    · have hy' : ¬ 0 < innerSL ℝ (b 0) y := by rwa [h2]
      rw [Set.indicator_of_notMem (show y ∉ {y : E | 0 < innerSL ℝ (b 0) y} from hy'),
        Set.indicator_of_notMem (show Φ y ∉ {x : Fin (m + 1) → ℝ | 0 < x 0} from hy)]
  have hcont : Continuous fun x ↦ lineDeriv ℝ ψ' x (Pi.single 0 1 : Fin (m + 1) → ℝ) := by
    have : (fun x ↦ lineDeriv ℝ ψ' x (Pi.single 0 1 : Fin (m + 1) → ℝ)) =
        fun x ↦ fderiv ℝ ψ' x (Pi.single 0 1) := by
      funext x; exact ((hψ'.differentiable (by simp)) x).lineDeriv_eq_fderiv
    rw [this]
    exact ((hψ'.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hGm : Measurable G :=
    (measurable_const.indicator (measurableSet_lt measurable_const
      (measurable_pi_apply 0))).mul hcont.measurable
  unfold halfSpacePairing
  simp_rw [hint]
  rw [← integral_map (coordEquiv b).continuous.measurable.aemeasurable hGm.aestronglyMeasurable,
    map_coordEquiv_volume, integral_smul_measure, integral_halfSpace_lineDeriv_pi hψ' hc']
  simp [ENNReal.toReal, hψ'def]

end Coord

section Slice

/-- The Euclidean ball of radius `R` in `ℝ^m`, as a subset of `Fin m → ℝ`. -/
def sliceSet (m : ℕ) (R : ℝ) : Set (Fin m → ℝ) := {y | ∑ j, y j ^ 2 < R ^ 2}

theorem measurableSet_sliceSet (m : ℕ) (R : ℝ) : MeasurableSet (sliceSet m R) :=
  measurableSet_lt (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2)
    measurable_const

theorem volume_sliceSet {m : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume (sliceSet m R) = volume (ball (0 : EuclideanSpace ℝ (Fin m)) R) := by
  have h : ball (0 : EuclideanSpace ℝ (Fin m)) R =
      (@WithLp.ofLp 2 (Fin m → ℝ)) ⁻¹' sliceSet m R := by
    rw [EuclideanSpace.ball_zero_eq R hR]; rfl
  rw [h, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (measurableSet_sliceSet m R).nullMeasurableSet]

theorem volume_sliceSet_of_pos {m : ℕ} {R : ℝ} (hR : 0 < R) :
    volume (sliceSet m R) =
      ENNReal.ofReal (R ^ m) * volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  rw [volume_sliceSet hR.le, Measure.addHaar_ball_of_pos _ _ hR, finrank_euclideanSpace_fin]

theorem volume_sliceSet_ne_top (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : volume (sliceSet m R) ≠ ∞ := by
  rw [volume_sliceSet hR]; exact measure_ball_lt_top.ne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E)

theorem norm_sq_symm_cons (y : Fin m → ℝ) :
    ‖(coordEquiv b).symm (Fin.cons 0 y : Fin (m + 1) → ℝ)‖ ^ 2 = ∑ j, y j ^ 2 := by
  rw [coordEquiv_symm_norm_sq, Fin.sum_univ_succ]; simp

theorem symm_cons_mem_ball_iff {R : ℝ} (hR : 0 < R) (y : Fin m → ℝ) :
    (coordEquiv b).symm (Fin.cons 0 y : Fin (m + 1) → ℝ) ∈ ball (0 : E) R ↔ y ∈ sliceSet m R := by
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hR.le, norm_sq_symm_cons]; rfl

theorem integrable_slice {ψ : E → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun y : Fin m → ℝ ↦ ψ ((coordEquiv b).symm (Fin.cons 0 y))) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hψ
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : E)
  set r : ℝ := max R 0 + 1 with hr
  have hr0 : 0 < r := by positivity
  have hcont : Continuous fun y : Fin m → ℝ ↦ ψ ((coordEquiv b).symm (Fin.cons 0 y)) := by
    refine hψ.comp ((coordEquiv b).symm.continuous.comp ?_)
    refine continuous_pi fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using continuous_const
    · simpa using continuous_apply j
  have hS : IntegrableOn (fun _ : Fin m → ℝ ↦ M) (sliceSet m r) :=
    integrableOn_const (volume_sliceSet_ne_top m hr0.le)
  refine Integrable.mono' ((integrable_indicator_iff (measurableSet_sliceSet m r)).2 hS)
    hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ sliceSet m r
  · rw [Set.indicator_of_mem hy]; exact hM _
  · rw [Set.indicator_of_notMem hy]
    have : ψ ((coordEquiv b).symm (Fin.cons 0 y)) = 0 := by
      by_contra hne
      have hmem := subset_closure (Function.mem_support.2 hne)
      have h1 := hR hmem
      rw [mem_closedBall_zero_iff] at h1
      exact hy ((symm_cons_mem_ball_iff b hr0 y).1 (by
        rw [mem_ball_zero_iff]; linarith [le_max_left R 0]))
    simp [this]

/-- Lower bound for the slice integral of a cutoff. -/
theorem slice_lower {ψ : E → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (h0 : ∀ y, 0 ≤ ψ y) (h1 : ∀ y ∈ ball (0 : E) 1, 1 ≤ ψ y) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal ≤
      ∫ y : Fin m → ℝ, ψ ((coordEquiv b).symm (Fin.cons 0 y)) := by
  have hS := measurableSet_sliceSet m 1
  have hfin := volume_sliceSet_ne_top m (zero_le_one : (0 : ℝ) ≤ 1)
  have hi : Integrable ((sliceSet m 1).indicator (fun _ : Fin m → ℝ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin)
  have := integral_mono hi (integrable_slice b hψ hc) (fun y ↦ ?_)
  · rw [integral_indicator_const _ hS] at this
    simpa [Measure.real, volume_sliceSet zero_le_one] using this
  · by_cases hy : y ∈ sliceSet m 1
    · rw [Set.indicator_of_mem hy]
      exact h1 _ ((symm_cons_mem_ball_iff b one_pos y).2 hy)
    · rw [Set.indicator_of_notMem hy]; exact h0 _

/-- Upper bound for the slice integral of a cutoff supported in `B_{1+δ}`. -/
theorem slice_upper {ψ : E → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (h1 : ∀ y, ψ y ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ y, y ∉ ball (0 : E) (1 + δ) → ψ y = 0) :
    ∫ y : Fin m → ℝ, ψ ((coordEquiv b).symm (Fin.cons 0 y)) ≤
      (1 + δ) ^ m * (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal := by
  have hR : 0 < 1 + δ := by linarith
  have hS := measurableSet_sliceSet m (1 + δ)
  have hfin := volume_sliceSet_ne_top m hR.le
  have hi : Integrable ((sliceSet m (1 + δ)).indicator (fun _ : Fin m → ℝ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin)
  have := integral_mono (integrable_slice b hψ hc) hi (fun y ↦ ?_)
  · rw [integral_indicator_const _ hS] at this
    refine this.trans (le_of_eq ?_)
    simp only [Measure.real, volume_sliceSet_of_pos hR, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  · by_cases hy : y ∈ sliceSet m (1 + δ)
    · rw [Set.indicator_of_mem hy]; exact h1 _
    · rw [Set.indicator_of_notMem hy]
      exact le_of_eq (hs _ (fun hmem ↦ hy ((symm_cons_mem_ball_iff b hR y).1 hmem)))

end Slice

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

variable (E) in
/-- The `volume` of an orthonormal parallelepiped (`= 1` for the standard Lebesgue measure). -/
def volumeScale : ℝ := (volume (parallelepiped (stdOrthonormalBasis ℝ E))).toReal

/-- In an inner product space with its canonical volume, the volume scale `κ` is `1`. -/
theorem volumeScale_eq_one {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] : volumeScale F = 1 := by
  simp [volumeScale, OrthonormalBasis.volume_parallelepiped]

theorem thetaConst_eq_aux {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E) :
    thetaConst E = (volume (parallelepiped b)).toReal *
      (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal := by
  set κ : ℝ := (volume (parallelepiped b)).toReal with hκ
  set ω : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal with hω
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  have hν : ‖innerSL ℝ (b 0)‖ = 1 := by rw [innerSL_apply_norm, b.norm_eq_one]
  have he : innerSL ℝ (b 0) (b 0) = 1 := by
    simp [innerSL_apply_apply]
  rw [← halfSpaceDensity_eq_thetaConst hν he]
  unfold halfSpaceDensity
  obtain ⟨χ₁, hχ₁, -, -⟩ := exists_cutoff_le_one (E := E) one_pos
  have : Nonempty {ψ : E → ℝ // IsCutoff ψ} := ⟨⟨χ₁, hχ₁⟩⟩
  have hΛ : ∀ ψ : {ψ : E → ℝ // IsCutoff ψ},
      halfSpacePairing (innerSL ℝ (b 0)) (b 0) ψ.1 =
        κ * ∫ y : Fin m → ℝ, ψ.1 ((coordEquiv b).symm (Fin.cons 0 y)) :=
    fun ψ ↦ halfSpacePairing_coord b ψ.2.1 ψ.2.2.1
  have hlow : ∀ ψ : {ψ : E → ℝ // IsCutoff ψ}, κ * ω ≤
      halfSpacePairing (innerSL ℝ (b 0)) (b 0) ψ.1 := by
    intro ψ
    rw [hΛ ψ]
    exact mul_le_mul_of_nonneg_left (slice_lower b ψ.2.1.continuous ψ.2.2.1 ψ.2.2.2.1 ψ.2.2.2.2) hκ0
  have hbdd : BddBelow (Set.range fun ψ : {ψ : E → ℝ // IsCutoff ψ} ↦
      halfSpacePairing (innerSL ℝ (b 0)) (b 0) ψ.1) := ⟨κ * ω, by rintro _ ⟨ψ, rfl⟩; exact hlow ψ⟩
  refine le_antisymm ?_ (le_ciInf hlow)
  -- upper bound: cutoffs with support in `B_{1+δ}`
  have hω0 : 0 ≤ ω := ENNReal.toReal_nonneg
  have hup : ∀ δ : ℝ, 0 < δ → (⨅ ψ : {ψ : E → ℝ // IsCutoff ψ},
      halfSpacePairing (innerSL ℝ (b 0)) (b 0) ψ.1) ≤ (1 + δ) ^ m * (κ * ω) := by
    intro δ hδ
    obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_cutoff_le_one (E := E) hδ
    refine (ciInf_le hbdd ⟨χ, hχ⟩).trans ?_
    rw [hΛ ⟨χ, hχ⟩]
    calc κ * ∫ y : Fin m → ℝ, χ ((coordEquiv b).symm (Fin.cons 0 y))
        ≤ κ * ((1 + δ) ^ m * ω) :=
          mul_le_mul_of_nonneg_left (slice_upper b hχ.1.continuous hχ.2.1 hχ1 hδ hχ0) hκ0
      _ = (1 + δ) ^ m * (κ * ω) := by ring
  have hlim : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ m * (κ * ω)) (𝓝[>] 0) (𝓝 (κ * ω)) := by
    have : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ m * (κ * ω)) (𝓝 0) (𝓝 ((1 + 0) ^ m * (κ * ω))) :=
      ((continuous_const.add continuous_id).pow m |>.mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ ↦ hup δ hδ)

theorem thetaConst_eq [Nontrivial E] :
    thetaConst E = volumeScale E *
      (volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1)).toReal := by
  have hpos : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hm1 : Module.finrank ℝ E - 1 = m := by omega
  rw [hm1]
  set b : OrthonormalBasis (Fin (m + 1)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hm) with hb
  rw [thetaConst_eq_aux b]
  have : parallelepiped b = parallelepiped (stdOrthonormalBasis ℝ E) := by
    rw [hb, OrthonormalBasis.coe_reindex]
    exact parallelepiped_comp_equiv _ _
  rw [this]; rfl

/-- With the standard normalization of `volume`, the density is the volume of the unit ball of
`ℝ^{n-1}`. -/
theorem thetaConst_eq_omega_of_volumeScale_eq_one [Nontrivial E] (h : volumeScale E = 1) :
    thetaConst E =
      (volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1)).toReal := by
  rw [thetaConst_eq, h, one_mul]

end Main

end BV
