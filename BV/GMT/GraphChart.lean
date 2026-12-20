/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.GraphRectifiable
import BV.GMT.HausdorffNormalization
import BV.ForMathlib.OrthogonalSplit
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Charts adapted to a Lipschitz graph

Let `Γ = lipGraph e g` be the graph of an `L`-Lipschitz function over `e^⊥`, and let `ξ` be a unit
vector transversal to `Γ` (`L ‖projOrth e ξ‖ < ⟪e, ξ⟫`). Every line in direction `ξ` crosses `Γ`
exactly once, at a Lipschitz height `τ`. The chart `Ψ (y, t) = J y + (t + τ y) ξ` is a measure
preserving bi-Lipschitz homeomorphism `W × ℝ ≃ₜ E` which maps `W × {0}` onto `Γ`, the upper half
space onto `{graphHeight e g > 0}`, and moves along `ξ` in the second variable.

At points where `graphHeight e g` is differentiable (`ℋ^{n-1}`-almost all points of `Γ`) the graph
is flat: away from a thin slab around the tangent plane it lies on one side.

## Main declarations

* `IsTransversal`.
* `shearHomeomorph`, `measurePreserving_shear`: the shear `(y, t) ↦ (y, t + τ y)` of `W × ℝ`.
* `exists_graphChart`: the chart `Ψ`, measure preserving and bi-Lipschitz.
* `graphNormal`, `flat_graphNormal`, `exists_normal_of_differentiableAt`: the unit normal and
  flatness at differentiability points; `inner_graphNormal_pos`: `⟨ν_Γ, ξ⟩ > 0` for transversal `ξ`
  (`inner_graphNormal_nonneg`: `≥ 0` everywhere).
* `hausdorffMeasure_lipGraph_not_differentiableAt`: differentiability `ℋ^{n-1}`-a.e. on `Γ`.
* `volume_ball_inter_slab_le`: the volume of a slab in a ball.
* `hausdorffMeasure_image_eq_zero_of_volume`: Lipschitz images of null sets of `ℝ^{n-1}`.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

namespace BV

/-- `ξ` is transversal to the graphs of `L`-Lipschitz functions over `e^⊥`. -/
def IsTransversal (e : E) (L : ℝ≥0) (ξ : E) : Prop := (L : ℝ) * ‖projOrth e ξ‖ < ⟪e, ξ⟫

/-- The shear `(y, t) ↦ (y, t + τ y)` of `W × ℝ` by a continuous function `τ`. -/
def shearHomeomorph (τ : W → ℝ) (hτ : Continuous τ) : W × ℝ ≃ₜ W × ℝ where
  toFun p := (p.1, p.2 + τ p.1)
  invFun p := (p.1, p.2 - τ p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W] in
/-- The shear `(y, t) ↦ (y, t + τ y)` preserves the product measure. -/
theorem measurePreserving_shear (μ : Measure W) [SFinite μ] {τ : W → ℝ} (hτ : Measurable τ) :
    MeasurePreserving (fun p : W × ℝ ↦ (p.1, p.2 + τ p.1)) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).skew_product (g := fun y t ↦ t + τ y)
    (measurable_snd.add (hτ.comp measurable_fst))
    (Eventually.of_forall fun y ↦ map_add_right_eq_self volume (τ y))

/-- **The chart adapted to a Lipschitz graph** in a transversal direction `ξ`. -/
theorem exists_graphChart {e : E} (he : ‖e‖ = 1) {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {ξ : E} (hξ : ‖ξ‖ = 1) (htr : IsTransversal e L ξ) (J : W →ₗᵢ[ℝ] E)
    (hJ : ∀ y, ⟪J y, ξ⟫ = 0) (hdim : finrank ℝ W + 1 = finrank ℝ E) :
    ∃ (Ψ : W × ℝ ≃ₜ E) (C : ℝ), 1 ≤ C ∧
      MeasurePreserving Ψ (volume : Measure (W × ℝ)) (volume : Measure E) ∧
      (∀ y t s, Ψ (y, t) + s • ξ = Ψ (y, t + s)) ∧
      (∀ p, (0 < graphHeight e g (Ψ p) ↔ 0 < p.2) ∧ (graphHeight e g (Ψ p) < 0 ↔ p.2 < 0)) ∧
      (∀ y₀ (r : ℝ), ball (Ψ (y₀, 0)) r ⊆ Ψ '' (ball y₀ (C * r) ×ˢ Ioo (-(C * r)) (C * r))) ∧
      (∀ y₀ (r : ℝ), Ψ '' (ball y₀ r ×ˢ Ioo (-r) r) ⊆ ball (Ψ (y₀, 0)) (C * r)) ∧
      LipschitzWith (Real.toNNReal C) (fun y ↦ Ψ (y, 0)) ∧
      LipschitzWith (Real.toNNReal C) Ψ ∧ LipschitzWith (Real.toNNReal C) Ψ.symm := by
  set h := graphHeight e g with h_def
  have hh : ∀ x, h x = ⟪e, x⟫ - g (projOrth e x) := fun _ ↦ rfl
  set κ := ⟪e, ξ⟫ - (L : ℝ) * ‖projOrth e ξ‖ with hκ_def
  have hκ : 0 < κ := sub_pos.2 htr
  have hcont : Continuous h := by
    have := hg.continuous
    change Continuous fun x ↦ ⟪e, x⟫ - g (projOrth e x)
    fun_prop
  -- `h` increases at rate at least `κ` along `ξ`
  have hmono : ∀ x (s t : ℝ), s ≤ t → κ * (t - s) ≤ h (x + t • ξ) - h (x + s • ξ) := by
    intro x s t hst
    have h1 := hg.dist_le_mul (projOrth e (x + t • ξ)) (projOrth e (x + s • ξ))
    rw [Real.dist_eq, dist_eq_norm, ← map_sub, add_sub_add_left_eq_sub, ← sub_smul, map_smul,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hst)] at h1
    have h2 := le_abs_self (g (projOrth e (x + t • ξ)) - g (projOrth e (x + s • ξ)))
    rw [hh, hh, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hκ_def]
    linarith
  have hlip : ∀ x x', h x - h x' ≤ (1 + L) * ‖x - x'‖ := by
    intro x x'
    have h1 := hg.dist_le_mul (projOrth e x) (projOrth e x')
    rw [Real.dist_eq, dist_eq_norm, ← map_sub] at h1
    have h2 := mul_le_mul_of_nonneg_left (norm_projOrth_le e (x - x')) L.coe_nonneg
    have h3 : ⟪e, x - x'⟫ ≤ ‖x - x'‖ := by
      simpa [he] using real_inner_le_norm e (x - x')
    have h4 := neg_abs_le (g (projOrth e x) - g (projOrth e x'))
    rw [inner_sub_right] at h3
    rw [hh, hh]
    linarith
  -- the crossing height `τ`
  have hex : ∀ y : W, ∃ s : ℝ, h (J y + s • ξ) = 0 := by
    intro y
    set a := |h (J y)| / κ with ha_def
    have ha : 0 ≤ a := by positivity
    have hc : Continuous fun s : ℝ ↦ h (J y + s • ξ) := hcont.comp (by fun_prop)
    have h1 := hmono (J y) 0 a ha
    have h2 := hmono (J y) (-a) 0 (by linarith)
    simp only [zero_smul, add_zero] at h1 h2
    have hκa : κ * a = |h (J y)| := by rw [ha_def]; field_simp
    have h3 : h (J y + -a • ξ) ≤ 0 := by linarith [le_abs_self (h (J y))]
    have h4 : 0 ≤ h (J y + a • ξ) := by linarith [neg_abs_le (h (J y))]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : -a ≤ a) hc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨h3, h4⟩)
    exact ⟨s, hs⟩
  choose τ hτ using hex
  set Lτ : ℝ := (1 + L) / κ with hLτ
  have hLτ0 : 0 ≤ Lτ := by positivity
  have hτ1 : ∀ y y', τ y' - τ y ≤ Lτ * ‖y' - y‖ := by
    intro y y'
    rcases le_total (τ y') (τ y) with hle | hle
    · have := mul_nonneg hLτ0 (norm_nonneg (y' - y))
      linarith
    have h1 := hmono (J y') (τ y) (τ y') hle
    have h2 := hlip (J y + τ y • ξ) (J y' + τ y • ξ)
    rw [hτ y'] at h1
    rw [hτ y, add_sub_add_right_eq_sub, ← map_sub, J.norm_map, norm_sub_rev] at h2
    rw [hLτ, div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith
  have hτabs : ∀ y y', |τ y - τ y'| ≤ Lτ * ‖y - y'‖ := fun y y' ↦
    abs_sub_le_iff.2 ⟨hτ1 y' y, by rw [norm_sub_rev]; exact hτ1 y y'⟩
  have hτc : Continuous τ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Lτ) fun y y' ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hLτ0]
      exact hτabs y y').continuous
  -- the chart
  set Φ := dirEquiv J hξ hJ hdim
  set Ψ : W × ℝ ≃ₜ E := (shearHomeomorph τ hτc).trans Φ.toHomeomorph with hΨ_def
  have hΨ : ∀ p : W × ℝ, Ψ p = J p.1 + (p.2 + τ p.1) • ξ := fun _ ↦ rfl
  have hnorm : ∀ (y : W) (s : ℝ), ‖J y + s • ξ‖ ^ 2 = ‖y‖ ^ 2 + s ^ 2 := by
    intro y s
    have := norm_sq_dirLin J hξ hJ (y, s)
    rwa [dirLin_apply, Real.norm_eq_abs, sq_abs] at this
  have hdiff : ∀ p p' : W × ℝ,
      Ψ p - Ψ p' = J (p.1 - p'.1) + ((p.2 - p'.2) + (τ p.1 - τ p'.1)) • ξ := by
    intro p p'
    rw [hΨ, hΨ, map_sub]
    module
  have hup : ∀ p p' : W × ℝ, ‖Ψ p - Ψ p'‖ ≤ (1 + Lτ) * ‖p.1 - p'.1‖ + |p.2 - p'.2| := by
    intro p p'
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [J.norm_map, norm_smul, hξ, mul_one, Real.norm_eq_abs]
    have := abs_add_le (p.2 - p'.2) (τ p.1 - τ p'.1)
    have := hτabs p.1 p'.1
    linarith
  have hlow : ∀ p p' : W × ℝ, ‖p.1 - p'.1‖ ≤ ‖Ψ p - Ψ p'‖ ∧
      |p.2 - p'.2| ≤ (1 + Lτ) * ‖Ψ p - Ψ p'‖ := by
    intro p p'
    have h1 := hnorm (p.1 - p'.1) ((p.2 - p'.2) + (τ p.1 - τ p'.1))
    rw [← hdiff] at h1
    have h2 : ‖p.1 - p'.1‖ ≤ ‖Ψ p - Ψ p'‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      nlinarith [sq_nonneg ((p.2 - p'.2) + (τ p.1 - τ p'.1))]
    have h3 : |(p.2 - p'.2) + (τ p.1 - τ p'.1)| ≤ ‖Ψ p - Ψ p'‖ := by
      refine (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [sq_abs]
      nlinarith [sq_nonneg ‖p.1 - p'.1‖]
    refine ⟨h2, ?_⟩
    have h5 := abs_le.1 h3
    have h6 := abs_le.1 (hτabs p.1 p'.1)
    have h7 := mul_le_mul_of_nonneg_left h2 hLτ0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  set C : ℝ := 2 + Lτ with hC
  have hC0 : 0 ≤ C := by positivity
  have hCnn : ((Real.toNNReal C : ℝ≥0) : ℝ) = C := Real.coe_toNNReal _ hC0
  refine ⟨Ψ, C, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (measurePreserving_dirEquiv J hξ hJ hdim).comp
      (measurePreserving_shear volume hτc.measurable)
  · intro y t s
    simp only [hΨ]
    module
  · intro p
    rw [hΨ]
    rcases lt_trichotomy p.2 0 with ht | ht | ht
    · have h1 := hmono (J p.1) (p.2 + τ p.1) (τ p.1) (by linarith)
      rw [hτ] at h1
      have h2 : 0 < κ * (τ p.1 - (p.2 + τ p.1)) := mul_pos hκ (by linarith)
      constructor <;> constructor <;> intro <;> linarith
    · rw [ht, zero_add, hτ]
      simp
    · have h1 := hmono (J p.1) (τ p.1) (p.2 + τ p.1) (by linarith)
      rw [hτ] at h1
      have h2 : 0 < κ * (p.2 + τ p.1 - τ p.1) := mul_pos hκ (by linarith)
      constructor <;> constructor <;> intro <;> linarith
  · intro y₀ r x hx
    rw [mem_ball, dist_eq_norm] at hx
    obtain ⟨h1, h2⟩ := hlow (Ψ.symm x) (y₀, 0)
    rw [Ψ.apply_symm_apply] at h1 h2
    simp only [sub_zero] at h1 h2
    have hr : 0 < r := (norm_nonneg _).trans_lt hx
    have h3 := mul_lt_mul_of_pos_left hx (by linarith : 0 < 1 + Lτ)
    have h4 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ C) hr.le
    have h5 := mul_le_mul_of_nonneg_right (by linarith : 1 + Lτ ≤ C) hr.le
    refine ⟨Ψ.symm x, ⟨?_, ?_⟩, Ψ.apply_symm_apply x⟩
    · rw [mem_ball, dist_eq_norm]
      linarith
    · rw [mem_Ioo, ← abs_lt]
      linarith
  · rintro y₀ r _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    rw [mem_ball, dist_eq_norm] at hp1 ⊢
    rw [mem_Ioo, ← abs_lt] at hp2
    have h1 := hup p (y₀, 0)
    simp only [sub_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left hp1.le (by linarith : 0 ≤ 1 + Lτ)
    linarith
  · refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
    rw [hCnn, dist_eq_norm, dist_eq_norm]
    have h1 := hup (y, 0) (y', 0)
    simp only [sub_self, abs_zero, add_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 + Lτ ≤ C) (norm_nonneg (y - y'))
    linarith
  · refine LipschitzWith.of_dist_le_mul fun p p' ↦ ?_
    rw [hCnn, dist_eq_norm, Prod.dist_eq, dist_eq_norm, Real.dist_eq]
    have h1 := hup p p'
    have h2 := mul_le_mul_of_nonneg_left (le_max_left ‖p.1 - p'.1‖ |p.2 - p'.2|)
      (by linarith : 0 ≤ 1 + Lτ)
    have h3 := le_max_right ‖p.1 - p'.1‖ |p.2 - p'.2|
    linarith
  · refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    rw [hCnn, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    obtain ⟨h1, h2⟩ := hlow (Ψ.symm x) (Ψ.symm x')
    rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right (by linarith : 1 + Lτ ≤ C) (norm_nonneg (x - x'))
    have h4 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ C) (norm_nonneg (x - x'))
    exact max_le (by linarith) (by linarith)

/-- The unit normal `∇h / |∇h|` of `lipGraph e g`, `h = graphHeight e g`, pointing into `{h > 0}`
(meaningful where `h` is differentiable; there `∇h ≠ 0`). -/
def graphNormal (e : E) (g : E → ℝ) (x : E) : E :=
  ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (graphHeight e g) x)‖⁻¹ •
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (graphHeight e g) x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `h(x + t e) = h(x) + t`. -/
theorem graphHeight_add_smul {e : E} (he : ‖e‖ = 1) (g : E → ℝ) (x : E) (t : ℝ) :
    graphHeight e g (x + t • e) = graphHeight e g x + t := by
  simp only [graphHeight, map_add, map_smul, projOrth_self, smul_zero, add_zero,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `∂_e h = 1` where `h` is differentiable. -/
theorem fderiv_graphHeight_apply_self {e : E} (he : ‖e‖ = 1) {g : E → ℝ} {x₀ : E}
    (hd : DifferentiableAt ℝ (graphHeight e g) x₀) : fderiv ℝ (graphHeight e g) x₀ e = 1 := by
  have hl : HasFDerivAt (graphHeight e g) (fderiv ℝ (graphHeight e g) x₀) (x₀ + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have h1 := hl.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x₀)
  have h2 : HasDerivAt (fun t : ℝ ↦ graphHeight e g (x₀ + t • e)) 1 0 := by
    simp only [graphHeight_add_smul he]
    exact (hasDerivAt_id 0).const_add _
  rw [one_smul] at h1
  exact h1.unique h2

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_graphNormal {e : E} (he : ‖e‖ = 1) {g : E → ℝ} {x₀ : E}
    (hd : DifferentiableAt ℝ (graphHeight e g) x₀) : ‖graphNormal e g x₀‖ = 1 := by
  set w := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (graphHeight e g) x₀)
  have hw0 : w ≠ 0 := by
    intro h0
    have := fderiv_graphHeight_apply_self he hd
    rw [← (InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ (graphHeight e g) x₀)] at this
    change (InnerProductSpace.toDual ℝ E) w e = 1 at this
    rw [h0, map_zero] at this
    norm_num at this
  rw [graphNormal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Reversing the orientation of the graph reverses its normal. -/
theorem graphNormal_neg (e : E) (g : E → ℝ) (x : E) :
    graphNormal (-e) (fun y ↦ -g y) x = -graphNormal e g x := by
  rw [graphNormal, graphNormal, graphHeight_neg, fderiv_fun_neg, map_neg, norm_neg, smul_neg]

theorem measurable_graphNormal (e : E) (g : E → ℝ) : Measurable (graphNormal e g) := by
  have h1 : Measurable fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (graphHeight e g) x) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  exact (h1.norm.inv).smul h1

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Flatness** of the graph at a point where the height is differentiable, with the normal
`graphNormal e g x₀`. -/
theorem flat_graphNormal {e : E} (he : ‖e‖ = 1) {g : E → ℝ} {x₀ : E}
    (hd : DifferentiableAt ℝ (graphHeight e g) x₀) (hx₀ : graphHeight e g x₀ = 0) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r,
      (η * r < ⟪x - x₀, graphNormal e g x₀⟫ → 0 < graphHeight e g x) ∧
      (⟪x - x₀, graphNormal e g x₀⟫ < -(η * r) → graphHeight e g x < 0) := by
  set h := graphHeight e g with h_def
  set D := fderiv ℝ h x₀
  set w := (InnerProductSpace.toDual ℝ E).symm D
  have hw : ∀ v, ⟪w, v⟫ = D v := fun v ↦ InnerProductSpace.toDual_symm_apply
  have hw0 : w ≠ 0 := by
    intro h0
    have := hw e
    rw [h0, inner_zero_left, fderiv_graphHeight_apply_self he hd] at this
    norm_num at this
  set a := ‖w‖
  have ha : 0 < a := norm_pos_iff.2 hw0
  have hν : graphNormal e g x₀ = a⁻¹ • w := rfl
  intro η hη
  have hDν : ∀ x, D (x - x₀) = a * ⟪x - x₀, graphNormal e g x₀⟫ := by
    intro x
    rw [hν, real_inner_smul_right, real_inner_comm, hw]
    field_simp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hd.hasFDerivAt.isLittleO.def (c := a * η / 2) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr x hx
  rw [mem_ball] at hx
  have hx' := hball (hx.trans hr.2)
  rw [hx₀, sub_zero, hDν, Real.norm_eq_abs] at hx'
  have habs := abs_le.1 hx'
  rw [dist_eq_norm] at hx
  have h1 : a * η / 2 * ‖x - x₀‖ ≤ a * η / 2 * r :=
    mul_le_mul_of_nonneg_left hx.le (by positivity)
  have h2 : 0 < a * η * r := by have := hr.1; positivity
  constructor
  · intro hlt
    have := mul_lt_mul_of_pos_left hlt ha
    linarith
  · intro hlt
    have := mul_lt_mul_of_pos_left hlt ha
    linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Flatness** of the graph at a point where the height is differentiable. -/
theorem exists_normal_of_differentiableAt {e : E} (he : ‖e‖ = 1) {g : E → ℝ} {x₀ : E}
    (hd : DifferentiableAt ℝ (graphHeight e g) x₀) (hx₀ : graphHeight e g x₀ = 0) :
    ∃ ν : E, ‖ν‖ = 1 ∧ ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r,
      (η * r < ⟪x - x₀, ν⟫ → 0 < graphHeight e g x) ∧
      (⟪x - x₀, ν⟫ < -(η * r) → graphHeight e g x < 0) :=
  ⟨_, norm_graphNormal he hd, flat_graphNormal he hd hx₀⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_graphNormal_le (e : E) (g : E → ℝ) (x : E) : ‖graphNormal e g x‖ ≤ 1 := by
  rw [graphNormal, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- In the direction `ξ` the height grows at least at rate `κ = ⟨e, ξ⟩ - L ‖ξ'‖`, where
`ξ' = projOrth e ξ`; `κ > 0` if `ξ` is transversal. -/
theorem graphHeight_add_smul_sub_ge {e : E} {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (x ξ : E) {t : ℝ} (ht : 0 ≤ t) :
    (⟪e, ξ⟫ - L * ‖projOrth e ξ‖) * t ≤ graphHeight e g (x + t • ξ) - graphHeight e g x := by
  have h1 := hg.dist_le_mul (projOrth e (x + t • ξ)) (projOrth e x)
  rw [Real.dist_eq, dist_eq_norm, ← map_sub, add_sub_cancel_left, map_smul, norm_smul,
    Real.norm_of_nonneg ht] at h1
  have h2 := le_abs_self (g (projOrth e (x + t • ξ)) - g (projOrth e x))
  simp only [graphHeight, inner_add_right, real_inner_smul_right]
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The graph normal is transversal**: `⟨ν_Γ, ξ⟩ > 0` for transversal `ξ`, where the height is
differentiable. -/
theorem inner_graphNormal_pos {e : E} {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {ξ : E}
    (htr : IsTransversal e L ξ) {x : E} (hd : DifferentiableAt ℝ (graphHeight e g) x) :
    0 < ⟪graphNormal e g x, ξ⟫ := by
  set D := fderiv ℝ (graphHeight e g) x
  set w := (InnerProductSpace.toDual ℝ E).symm D
  have hw : ⟪w, ξ⟫ = D ξ := InnerProductSpace.toDual_symm_apply
  have hκ : 0 < ⟪e, ξ⟫ - L * ‖projOrth e ξ‖ := sub_pos.2 htr
  -- `D ξ ≥ κ`
  have hD : ⟪e, ξ⟫ - L * ‖projOrth e ξ‖ ≤ D ξ := by
    have hl : HasDerivAt (fun t : ℝ ↦ graphHeight e g (x + t • ξ)) (D ξ) 0 := by
      have hl : HasFDerivAt (graphHeight e g) D (x + (0 : ℝ) • ξ) := by
        rw [zero_smul, add_zero]; exact hd.hasFDerivAt
      have := hl.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x)
      rw [one_smul] at this
      exact this
    have hs := hl.tendsto_slope_zero_right
    refine ge_of_tendsto hs ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, le_inv_mul_iff₀ ht, mul_comm]
    exact graphHeight_add_smul_sub_ge hg x ξ ht.le
  have hw0 : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    rw [h0, inner_zero_left] at hw
    linarith
  change 0 < ⟪‖w‖⁻¹ • w, ξ⟫
  rw [real_inner_smul_left, hw]
  exact mul_pos (inv_pos.2 hw0) (hκ.trans_le hD)

omit [MeasurableSpace E] [BorelSpace E] in
/-- `⟨ν_Γ, ξ⟩ ≥ 0` everywhere for transversal `ξ` (`ν_Γ = 0` where the height is not
differentiable). -/
theorem inner_graphNormal_nonneg {e : E} {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {ξ : E}
    (htr : IsTransversal e L ξ) (x : E) : 0 ≤ ⟪graphNormal e g x, ξ⟫ := by
  by_cases hd : DifferentiableAt ℝ (graphHeight e g) x
  · exact (inner_graphNormal_pos hg htr hd).le
  · simp [graphNormal, fderiv_zero_of_not_differentiableAt hd]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Lipschitz images of null sets of an `m`-dimensional space are `ℋ^m`-null. -/
theorem hausdorffMeasure_image_eq_zero_of_volume {m : ℕ} (hW : finrank ℝ W = m) {K : ℝ≥0}
    {f : W → E} (hf : LipschitzWith K f) {N : Set W} (hN : (volume : Measure W) N = 0) :
    μH[(m : ℝ)] (f '' N) = 0 := by
  have h0 : μH[(m : ℝ)] N = 0 := by
    rw [← hW, hausdorffMeasure_apply_eq (volume : Measure W), hN, mul_zero]
  refine le_zero_iff.1 ?_
  calc μH[(m : ℝ)] (f '' N) ≤ (K : ℝ≥0∞) ^ (m : ℝ) * μH[(m : ℝ)] N :=
        hf.hausdorffMeasure_image_le (Nat.cast_nonneg m) N
    _ = 0 := by rw [h0, mul_zero]

/-- The height is differentiable at `ℋ^{n-1}`-almost every point of the graph. -/
theorem hausdorffMeasure_lipGraph_not_differentiableAt {m : ℕ} (hm : m + 1 = finrank ℝ E)
    {e : E} (he : ‖e‖ = 1) {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    μH[(m : ℝ)] {x ∈ lipGraph e g | ¬ DifferentiableAt ℝ (graphHeight e g) x} = 0 := by
  obtain ⟨J, hJ⟩ := exists_isometry_orthogonal he hm
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact hm
  set Φ := dirEquiv J he hJ hdim
  set G : EuclideanSpace ℝ (Fin m) → ℝ := g ∘ J
  have hG : LipschitzWith L G := by simpa using hg.comp J.lipschitzWith
  have hhΦ : ∀ p : EuclideanSpace ℝ (Fin m) × ℝ, graphHeight e g (Φ p) = p.2 - G p.1 := by
    rintro ⟨y, s⟩
    have h1 : ⟪e, J y⟫ = 0 := by
      rw [real_inner_comm]
      exact hJ y
    have h2 : projOrth e (J y + s • e) = J y := by
      rw [map_add, map_smul, projOrth_self, smul_zero, add_zero, projOrth_apply, h1, zero_div,
        zero_smul, sub_zero]
    simp only [Φ, dirEquiv_apply, graphHeight, h2, inner_add_right, h1, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he]
    simp [G]
  clear_value G
  have hN : volume {y | ¬ DifferentiableAt ℝ G y} = 0 :=
    ae_iff.1 (hG.ae_differentiableAt (μ := volume))
  have hF := Φ.lipschitzWith.comp (LipschitzWith.id.prodMk hG)
  refine measure_mono_null ?_ (hausdorffMeasure_image_eq_zero_of_volume
    finrank_euclideanSpace_fin hF hN)
  rintro _ ⟨hx, hnd⟩
  obtain ⟨⟨y, s⟩, rfl⟩ := Φ.surjective ‹E›
  have hx' : s = G y := by
    have := hhΦ (y, s)
    rw [lipGraph, mem_ofPred_eq] at hx
    simp only at this
    linarith
  subst hx'
  refine ⟨y, fun hd ↦ hnd ?_, rfl⟩
  have h1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ q.2 - G q.1)
      (Φ.symm (Φ (y, G y))) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact differentiableAt_snd.sub (hd.comp _ differentiableAt_fst)
  have h2 : (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ q.2 - G q.1) ∘ Φ.symm =
      graphHeight e g := by
    ext x
    simp only [Function.comp_apply, ← hhΦ, ContinuousLinearEquiv.apply_symm_apply]
  rw [← h2]
  exact h1.comp _ Φ.symm.differentiableAt

/-- The volume of a slab of width `2 η r` in a ball of radius `r`. -/
theorem volume_ball_inter_slab_le : ∃ C : ℝ, 0 < C ∧ ∀ (x₀ ν : E), ‖ν‖ = 1 → ∀ (r η : ℝ),
    0 ≤ r → 0 ≤ η → (volume : Measure E) (ball x₀ r ∩ {x | |⟪x - x₀, ν⟫| ≤ η * r}) ≤
      ENNReal.ofReal (C * η * r ^ finrank ℝ E) := by
  obtain h0 | ⟨m, hm⟩ : finrank ℝ E = 0 ∨ ∃ m, m + 1 = finrank ℝ E := by
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨finrank ℝ E - 1, by omega⟩
  · refine ⟨1, one_pos, fun x₀ ν hν ↦ ?_⟩
    have : Subsingleton E := finrank_zero_iff.1 h0
    simp [Subsingleton.elim ν 0] at hν
  set V := (volume : Measure (EuclideanSpace ℝ (Fin m))) (ball 0 1)
  have hV : V ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨2 * V.toReal + 1, by positivity, fun x₀ ν hν r η hr hη ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr
  · simp
  obtain ⟨J, hJ⟩ := exists_isometry_orthogonal hν hm
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact hm
  set Φ := dirEquiv J hν hJ hdim
  set S : Set (EuclideanSpace ℝ (Fin m) × ℝ) := ball 0 r ×ˢ Icc (-(η * r)) (η * r)
  have hS : MeasurableSet S := measurableSet_ball.prod measurableSet_Icc
  have hsub : ball x₀ r ∩ {x | |⟪x - x₀, ν⟫| ≤ η * r} ⊆
      (fun x ↦ x + -x₀) ⁻¹' (Φ.symm ⁻¹' S) := by
    rintro x ⟨hx, hxs⟩
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ofPred_eq] at hxs
    simp only [mem_preimage, ← sub_eq_add_neg]
    set p := Φ.symm (x - x₀)
    have hp : J p.1 + p.2 • ν = x - x₀ := Φ.apply_symm_apply (x - x₀)
    have h1 : ⟪x - x₀, ν⟫ = p.2 := by
      rw [← hp, inner_add_left, hJ, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
      ring
    have h2 := norm_sq_dirLin J hν hJ p
    rw [dirLin_apply, hp] at h2
    have h3 : ‖p.1‖ < r := by
      refine lt_of_le_of_lt ?_ hx
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      nlinarith [sq_nonneg ‖p.2‖]
    rw [h1] at hxs
    exact ⟨mem_ball_zero_iff.2 h3, abs_le.1 hxs⟩
  have hmp := measurePreserving_dirEquiv J hν hJ hdim
  calc volume (ball x₀ r ∩ {x | |⟪x - x₀, ν⟫| ≤ η * r})
      ≤ volume ((fun x ↦ x + -x₀) ⁻¹' (Φ.symm ⁻¹' S)) := measure_mono hsub
    _ = volume (Φ.symm ⁻¹' S) := measure_preimage_add_right _ _ _
    _ = volume S := by
      rw [← hmp.measure_preimage (hS.preimage Φ.symm.continuous.measurable).nullMeasurableSet]
      congr 1
      ext p
      rw [mem_preimage, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    _ = ENNReal.ofReal (r ^ m) * V * ENNReal.ofReal (η * r - -(η * r)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_ball_of_pos _ _ hr,
        Real.volume_Icc, finrank_euclideanSpace_fin]
    _ ≤ ENNReal.ofReal ((2 * V.toReal + 1) * η * r ^ finrank ℝ E) := by
      rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← hm, pow_succ]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_nonneg (mul_nonneg hη (pow_nonneg hr.le m)) hr.le
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      nlinarith

end BV
