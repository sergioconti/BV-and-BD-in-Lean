/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Jump.PositiveDensity
import BD.Jump.Part

/-!
# The jump part of the strain

Let `u ∈ BD_loc(Ω)` with `IsStrain Ω u m σ` (so `m = |Eu|`). At a jump point `x ∈ J_u` with
one-sided limits `a ≠ b` on the half balls with normals `±ν`, the tensor `(a - b) ⊙ ν` does not
depend on the choice of `(a, b, ν)`, which is unique up to the change to `(b, a, -ν)`
(`MeanLimit.jump_unique`); `jumpTensor u x` is this tensor (`0` off `J_u`). With
`c = gaussGreenConst` (so that `c ℋ^{n-1}` is the normalized Hausdorff measure), on the set `Θ_u` of
points of positive upper `(n-1)`-density of `|Eu|`:

    |Eu| ⌞ Θ_u = |(a - b) ⊙ ν| c ℋ^{n-1} ⌞ Θ_u,
    σ = (a - b) ⊙ ν / |(a - b) ⊙ ν|   |Eu|-a.e. on Θ_u,

and `∫_B σ d|Eu| = c ∫_B (a - b) ⊙ ν dℋ^{n-1}` for measurable `B ⊆ Θ_u` with `|Eu|(B) < ∞`. Since
`J_u ⊆ Θ_u` and `ℋ^{n-1}(Θ_u ∖ J_u) = 0`, `Θ_u` can be replaced by `J_u`.

## Proof

`Θ_u` is covered by countably many Lipschitz graphs `Γ_i` up to an `ℋ^{n-1}`-null set, which is
`|Eu|`-null. On each `Γ_i` the jump formula `IsStrain.restrict_lipGraph` holds with the traces
`γ^±` of `u` on the two sides of `Γ_i`, and at `ℋ^{n-1}`-a.e. `x ∈ Γ_i ∩ J_u` these traces are the
limits on the half balls with normals `±ν_{Γ_i}(x)`; by uniqueness of the jump data
`(γ⁺ - γ⁻) ⊙ ν_{Γ_i} = jumpTensor u` there (`InBDloc.ae_graphJump_eq_jumpTensor`). The pieces
`Γ_i ∖ ⋃_{j<i} Γ_j` are disjoint.

## Main declarations

* `MeanLimit.eq_of_inner_pos`, `MeanLimit.jump_unique`, `MeanLimit.symProd_eq_of_jump`: uniqueness
  of the jump data.
* `jumpTensor`, `jumpTensor_eq`: the jump `(u⁺ - u⁻) ⊙ ν_u`.
* `InBDloc.ae_jump_triple_eq`, `InBDloc.ae_graphJump_eq_jumpTensor`: on a Lipschitz graph the jump
  data are the traces and the normal of the graph, up to orientation.
* `IsStrain.measure_eq_lintegral_jumpTensor`, `IsStrain.restrict_densitySet`: the measure form.
* `IsStrain.ae_eq_jumpTensor`: the polar form.
* `IsStrain.integrableOn_jumpTensor`, `IsStrain.setIntegral_jumpTensor`: the integral form.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-! ### Uniqueness of the jump data -/

/-- An open cone `{w : ⟨w, ν⟩ > 0, ⟨w, μ⟩ > 0}` containing a point meets the unit ball in a set of
positive measure. -/
theorem volume_ball_inter_cone_pos {ν μ y : E n} (hν : 0 < ⟪y, ν⟫) (hμ : 0 < ⟪y, μ⟫) :
    0 < volume (ball (0 : E n) 1 ∩ {w | 0 < ⟪w, ν⟫ ∧ 0 < ⟪w, μ⟫}) := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hν
  have ho : IsOpen (ball (0 : E n) 1 ∩ {w | 0 < ⟪w, ν⟫ ∧ 0 < ⟪w, μ⟫}) :=
    isOpen_ball.inter (by
      rw [ofPred_and]
      exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
        (isOpen_lt continuous_const (continuous_id.inner continuous_const)))
  have ht : 0 < (2 * ‖y‖)⁻¹ := by positivity
  refine ho.measure_pos volume ⟨(2 * ‖y‖)⁻¹ • y, ?_, ?_, ?_⟩
  · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    field_simp
    linarith
  · rw [real_inner_smul_left]; exact mul_pos ht hν
  · rw [real_inner_smul_left]; exact mul_pos ht hμ

/-- **Limits in mean on overlapping half balls agree**: if `u → a` on the half balls with normal
`ν` and `u → b` on those with normal `μ`, and the two half spaces overlap, then `a = b`. -/
theorem MeanLimit.eq_of_inner_pos {x ν μ a b : E n}
    (hu : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable u (volume.restrict (ball x r)))
    (ha : MeanLimit u (halfBall x ν) a) (hb : MeanLimit u (halfBall x μ) b) {y : E n}
    (hν : 0 < ⟪y, ν⟫) (hμ : 0 < ⟪y, μ⟫) : a = b := by
  have hside : ∀ {κ c : E n}, MeanLimit u (halfBall x κ) c →
      (∀ r, ball x r ∩ {z | 0 < ⟪z - x, ν⟫ ∧ 0 < ⟪z - x, μ⟫} ⊆ halfBall x κ r) →
      SideLimit u {z | 0 < ⟪z - x, ν⟫ ∧ 0 < ⟪z - x, μ⟫} x c := fun hc hS ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ ↦ zero_le)
      fun r ↦ ENNReal.div_le_div_right (lintegral_mono_set (hS r)) _
  refine SideLimit.unique (hu.mono fun r hr ↦ hr.mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl))
    (hside ha fun r z hz ↦ ⟨hz.1, hz.2.1⟩) (hside hb fun r z hz ↦ ⟨hz.1, hz.2.2⟩)
    ⟨_, volume_ball_inter_cone_pos hν hμ, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [mul_comm, ← volume_image_homothety x hr.le]
  refine measure_mono ?_
  rintro _ ⟨w, ⟨hw, hwν, hwμ⟩, rfl⟩
  have hyx : x + r • w - x = r • w := by abel
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_ball, dist_zero_right] at hw
    rw [mem_ball, dist_eq_norm, hyx, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw
  · rw [hyx, real_inner_smul_left]; exact mul_pos hr hwν
  · rw [hyx, real_inner_smul_left]; exact mul_pos hr hwμ

/-- **Uniqueness of the jump data**: if `(ν, a, b)` is a jump triple of `u` at `x` (`a ≠ b`) and `u`
has the limits in mean `a'`, `b'` on the half balls with the normals `ν'` and `-ν'`, `|ν'| = 1`,
then `(a', b', ν') = (a, b, ν)` or `(a', b', ν') = (b, a, -ν)`. -/
theorem MeanLimit.jump_unique {x ν ν' a b a' b' : E n}
    (hu : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable u (volume.restrict (ball x r)))
    (hν : ‖ν‖ = 1) (hab : a ≠ b) (ha : MeanLimit u (halfBall x ν) a)
    (hb : MeanLimit u (halfBall x (-ν)) b) (hν' : ‖ν'‖ = 1)
    (ha' : MeanLimit u (halfBall x ν') a') (hb' : MeanLimit u (halfBall x (-ν')) b') :
    (a' = a ∧ b' = b ∧ ν' = ν) ∨ (a' = b ∧ b' = a ∧ ν' = -ν) := by
  have h1 : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have h1' : ⟪ν', ν'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν', one_pow]
  by_cases hp : ν' = ν
  · subst hp
    left
    refine ⟨(ha.eq_of_inner_pos hu ha' (y := ν') (by linarith) (by linarith)).symm,
      (hb.eq_of_inner_pos hu hb' (y := -ν') (by simp [hν]) (by simp [hν])).symm, rfl⟩
  by_cases hm : ν' = -ν
  · subst hm
    right
    rw [neg_neg] at hb'
    refine ⟨(hb.eq_of_inner_pos hu ha' (y := -ν) (by simp [hν]) (by simp [hν])).symm,
      (ha.eq_of_inner_pos hu hb' (y := ν) (by linarith) (by linarith)).symm, rfl⟩
  exfalso
  have hlt : ⟪ν, ν'⟫ < 1 := by
    have h0 : 0 < ‖ν - ν'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hp))
    have := norm_sub_sq_real ν ν'
    rw [hν, hν'] at this
    nlinarith
  have hgt : -1 < ⟪ν, ν'⟫ := by
    have h0 : 0 < ‖ν + ν'‖ := norm_pos_iff.2 fun h ↦ hm (eq_neg_of_add_eq_zero_right h)
    have := norm_add_sq_real ν ν'
    rw [hν, hν'] at this
    nlinarith
  have hc : ⟪ν', ν⟫ = ⟪ν, ν'⟫ := real_inner_comm _ _
  -- `a = a'`, `a = b'`, `b = a'`
  have e1 : a = a' := ha.eq_of_inner_pos hu ha' (y := ν + ν')
    (by rw [inner_add_left]; linarith) (by rw [inner_add_left]; linarith)
  have e2 : a = b' := ha.eq_of_inner_pos hu hb' (y := ν - ν')
    (by rw [inner_sub_left]; linarith) (by rw [inner_neg_right, inner_sub_left]; linarith)
  have e3 : b = a' := hb.eq_of_inner_pos hu ha' (y := ν' - ν)
    (by rw [inner_neg_right, inner_sub_left]; linarith) (by rw [inner_sub_left]; linarith)
  exact hab (e1.trans e3.symm)

/-- `(b - a) ⊙ (-ν) = (a - b) ⊙ ν`. -/
theorem symProd_sub_neg (a b ν : E n) : symProd (b - a) (-ν) = symProd (a - b) ν := by
  unfold symProd
  congr 1
  funext p
  simp only [PiLp.sub_apply, PiLp.neg_apply]
  ring

/-- **The jump tensor is well defined**: `(a' - b') ⊙ ν' = (a - b) ⊙ ν` under the hypotheses of
`MeanLimit.jump_unique`. -/
theorem MeanLimit.symProd_eq_of_jump {x ν ν' a b a' b' : E n}
    (hu : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable u (volume.restrict (ball x r)))
    (hν : ‖ν‖ = 1) (hab : a ≠ b) (ha : MeanLimit u (halfBall x ν) a)
    (hb : MeanLimit u (halfBall x (-ν)) b) (hν' : ‖ν'‖ = 1)
    (ha' : MeanLimit u (halfBall x ν') a') (hb' : MeanLimit u (halfBall x (-ν')) b') :
    symProd (a' - b') ν' = symProd (a - b) ν := by
  rcases MeanLimit.jump_unique hu hν hab ha hb hν' ha' hb' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · exact symProd_sub_neg b' a' ν

/-- `u` is a.e. strongly measurable on small balls around points of `Ω`. -/
theorem eventually_aestronglyMeasurable_ball (hΩ : IsOpen Ω) (hu : LocallyIntegrableOn u Ω)
    {x : E n} (hx : x ∈ Ω) :
    ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable u (volume.restrict (ball x r)) :=
  (eventually_ball_subset hΩ hx).mono fun _ hr ↦ hu.aestronglyMeasurable.mono_set hr

/-! ### The jump tensor -/

open Classical in
/-- The jump `(u⁺ - u⁻) ⊙ ν_u` of `u` at `x`: `(a - b) ⊙ ν` for a jump triple `(ν, a, b)` at `x`
(`u → a` in mean on the half balls with normal `ν`, `u → b` on those with normal `-ν`, `a ≠ b`),
and `0` if there is none. It does not depend on the choice of the triple (`jumpTensor_eq`). -/
def jumpTensor (u : E n → E n) (x : E n) : Mat n :=
  if h : ∃ ν a b : E n, ‖ν‖ = 1 ∧ a ≠ b ∧ MeanLimit u (halfBall x ν) a ∧
      MeanLimit u (halfBall x (-ν)) b
  then symProd (h.choose_spec.choose - h.choose_spec.choose_spec.choose) h.choose
  else 0

/-- `jumpTensor u x = (a - b) ⊙ ν` for every jump triple `(ν, a, b)` at `x`. -/
theorem jumpTensor_eq {x ν a b : E n}
    (hu : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable u (volume.restrict (ball x r)))
    (hν : ‖ν‖ = 1) (hab : a ≠ b) (ha : MeanLimit u (halfBall x ν) a)
    (hb : MeanLimit u (halfBall x (-ν)) b) : jumpTensor u x = symProd (a - b) ν := by
  have h : ∃ ν a b : E n, ‖ν‖ = 1 ∧ a ≠ b ∧ MeanLimit u (halfBall x ν) a ∧
      MeanLimit u (halfBall x (-ν)) b := ⟨ν, a, b, hν, hab, ha, hb⟩
  rw [jumpTensor, dite_eq_left h]
  obtain ⟨h1, -, h3, h4⟩ := h.choose_spec.choose_spec.choose_spec
  exact MeanLimit.symProd_eq_of_jump hu hν hab ha hb h1 h3 h4

/-- `jumpTensor u x = 0` at points `x ∉ J_u`. -/
theorem jumpTensor_of_notMem {x : E n} (hx : x ∈ Ω) (hJ : x ∉ jumpSetL1 Ω u) :
    jumpTensor u x = 0 := by
  rw [jumpTensor, dite_eq_right fun h ↦ hJ ⟨hx, h⟩]

/-- `|(a - b) ⊙ ν| > 0` at a jump point. -/
theorem jumpTensor_ne_zero (hΩ : IsOpen Ω) (hu : LocallyIntegrableOn u Ω) {x : E n}
    (hx : x ∈ jumpSetL1 Ω u) : jumpTensor u x ≠ 0 := by
  obtain ⟨hxΩ, ν, a, b, hν, hab, ha, hb⟩ := hx
  rw [jumpTensor_eq (eventually_aestronglyMeasurable_ball hΩ hu hxΩ) hν hab ha hb]
  intro h0
  have := norm_le_symProd (a := a - b) hν
  rw [h0, norm_zero, mul_zero] at this
  exact hab (sub_eq_zero.1 (norm_le_zero_iff.1 this))

/-! ### On a Lipschitz graph -/

section Graph

variable {e : E n} {g : E n → ℝ} {L : ℝ≥0}

/-- `g` is differentiable at `ℋ^{n-1}`-a.e. point of `Γ` (Rademacher). -/
theorem hausdorffMeasure_lipGraph_not_differentiableAt (hn : 2 ≤ n) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) :
    μH[(n : ℝ) - 1] {x ∈ BV.lipGraph e g | ¬ DifferentiableAt ℝ (BV.graphHeight e g) x} = 0 := by
  have := BV.hausdorffMeasure_lipGraph_not_differentiableAt (m := n - 1)
    (by rw [finrank_euclideanSpace_fin]; omega) he hg
  rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this

/-- **The jump across a Lipschitz graph is the jump tensor**: `(γ⁺ - γ⁻) ⊙ ν_Γ = jumpTensor u` at
`ℋ^{n-1}`-a.e. point of `Γ ∩ J_u`. -/
theorem InBDloc.ae_graphJump_eq_jumpTensor (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g → x ∈ jumpSetL1 Ω u →
      graphJump u e g x = jumpTensor u x := by
  filter_upwards [hu.ae_sideLimit_sideTrace hn hΩ he hg,
    compl_mem_ae_iff.2 (hausdorffMeasure_lipGraph_not_differentiableAt hn he hg)]
    with x hx hd hxΓ hxJ
  obtain ⟨hxΩ, ν, a, b, hν, hab, ha, hb⟩ := hxJ
  have hdx : DifferentiableAt ℝ (BV.graphHeight e g) x := by
    by_contra h
    exact hd ⟨hxΓ, h⟩
  obtain ⟨-, -, h3, h4⟩ := hx hxΓ hxΩ
  have hm := eventually_aestronglyMeasurable_ball hΩ hu.1 hxΩ
  rw [jumpTensor_eq hm hν hab ha hb, graphJump]
  exact MeanLimit.symProd_eq_of_jump hm hν hab ha hb (BV.norm_graphNormal he hdx) h3 h4

/-- **The traces on a Lipschitz graph are the jump data**: at `ℋ^{n-1}`-a.e. `x ∈ Γ ∩ J_u`, every
jump triple `(ν, a, b)` of `u` at `x` is `(ν_Γ, γ⁺, γ⁻)` or `(-ν_Γ, γ⁻, γ⁺)`. -/
theorem InBDloc.ae_jump_triple_eq (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g → x ∈ Ω → ∀ ν a b : E n, ‖ν‖ = 1 → a ≠ b →
      MeanLimit u (halfBall x ν) a → MeanLimit u (halfBall x (-ν)) b →
      (sideTrace u {y | 0 < BV.graphHeight e g y} x = a ∧
        sideTrace u {y | BV.graphHeight e g y < 0} x = b ∧ BV.graphNormal e g x = ν) ∨
      (sideTrace u {y | 0 < BV.graphHeight e g y} x = b ∧
        sideTrace u {y | BV.graphHeight e g y < 0} x = a ∧ BV.graphNormal e g x = -ν) := by
  filter_upwards [hu.ae_sideLimit_sideTrace hn hΩ he hg,
    compl_mem_ae_iff.2 (hausdorffMeasure_lipGraph_not_differentiableAt hn he hg)]
    with x hx hd hxΓ hxΩ ν a b hν hab ha hb
  have hdx : DifferentiableAt ℝ (BV.graphHeight e g) x := by
    by_contra h
    exact hd ⟨hxΓ, h⟩
  obtain ⟨-, -, h3, h4⟩ := hx hxΓ hxΩ
  exact MeanLimit.jump_unique (eventually_aestronglyMeasurable_ball hΩ hu.1 hxΩ) hν hab ha hb
    (BV.norm_graphNormal he hdx) h3 h4

/-- The jump across `Γ` agrees on `Ω` with a strongly measurable function. -/
theorem exists_stronglyMeasurable_graphJump (hΩ : IsOpen Ω) (hu : LocallyIntegrableOn u Ω)
    (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    ∃ F : E n → Mat n, StronglyMeasurable F ∧ EqOn (graphJump u e g) F Ω := by
  have hcont := (BV.lipschitzWith_graphHeight he hg).continuous
  obtain ⟨Fp, hFp, hFpΩ⟩ := exists_stronglyMeasurable_sideTrace hΩ hu.aestronglyMeasurable
    (S := {y | 0 < BV.graphHeight e g y}) (measurableSet_lt measurable_const hcont.measurable)
  obtain ⟨Fm, hFm, hFmΩ⟩ := exists_stronglyMeasurable_sideTrace hΩ hu.aestronglyMeasurable
    (S := {y | BV.graphHeight e g y < 0}) (measurableSet_lt hcont.measurable measurable_const)
  refine ⟨fun x ↦ symProd (Fp x - Fm x) (BV.graphNormal e g x),
    (continuous_symProd.measurable.comp ((hFp.measurable.sub hFm.measurable).prodMk
      (BV.measurable_graphNormal e g))).stronglyMeasurable, fun x hx ↦ ?_⟩
  simp only [graphJump, hFpΩ hx, hFmΩ hx]

/-- The jump formula on `Γ`, evaluated on a measurable `B ⊆ Γ ∩ Ω`:
`m(B) = c ∫_B |(γ⁺ - γ⁻) ⊙ ν_Γ| dℋ^{n-1}`. -/
theorem IsStrain.measure_eq_lintegral_graphJump (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (h : IsStrain Ω u m σ) (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) {B : Set (E n)} (hB : MeasurableSet B)
    (hBΓ : B ⊆ BV.lipGraph e g ∩ Ω) :
    m B = ENNReal.ofReal (BV.gaussGreenConst (E n)) *
      ∫⁻ x in B, ‖graphJump u e g x‖ₑ ∂μH[(n : ℝ) - 1] := by
  have hm := congrArg (fun ν : Measure (E n) ↦ ν B) (h.restrict_lipGraph hn hΩ hu he hg)
  rwa [Measure.restrict_apply hB, inter_eq_left.2 hBΓ, withDensity_apply _ hB,
    Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_restrict hB,
    inter_eq_left.2 hBΓ, smul_eq_mul] at hm

end Graph

/-! ### The jump formula on `Θ_u` -/

/-- `|Eu| ≪ ℋ^{n-1}`. -/
theorem IsStrain.absolutelyContinuous_hausdorff (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (h : IsStrain Ω u m σ) (hu : LocallyIntegrableOn u Ω) : m ≪ μH[(n : ℝ) - 1] := fun N hN ↦ by
  rw [← strainMeasure_eq hΩ h]
  exact InBDloc.strainMeasure_eq_zero_of_hausdorff hn hΩ ⟨hu, m, σ, h⟩ hN

/-- The data of the proof: a countable cover of `Θ_u` by Lipschitz graphs up to an
`ℋ^{n-1}`-null set, on which the jump across each graph is the jump tensor `ℋ^{n-1}`-a.e. -/
theorem InBDloc.exists_cover_jumpTensor (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    ∃ (e : ℕ → E n) (g : ℕ → E n → ℝ) (L : ℕ → ℝ≥0), (∀ i, ‖e i‖ = 1) ∧
      (∀ i, LipschitzWith (L i) (g i)) ∧
      μH[(n : ℝ) - 1] (densitySet Ω u \ ⋃ i, BV.lipGraph (e i) (g i)) = 0 ∧
      ∀ i, ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph (e i) (g i) → x ∈ densitySet Ω u →
        graphJump u (e i) (g i) x = jumpTensor u x := by
  obtain ⟨e, g, L, he, hg, hcov⟩ := hu.exists_lipGraph_cover_densitySet hn hΩ
  refine ⟨e, g, L, he, hg, hcov, fun i ↦ ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (hu.hausdorffMeasure_densitySet_diff_jumpSet hn hΩ),
    hu.ae_graphJump_eq_jumpTensor hn hΩ (he i) (hg i)] with x h1 h2 hxΓ hxΘ
  exact h2 hxΓ (by by_contra hc; exact h1 ⟨hxΘ, hc⟩)

/-- **The jump formula on `Θ_u`, measure form**: for measurable `B ⊆ Θ_u`,
`|Eu|(B) = c ∫_B |(a - b) ⊙ ν| dℋ^{n-1}`, where `(a - b) ⊙ ν = jumpTensor u` is the jump. -/
theorem IsStrain.measure_eq_lintegral_jumpTensor (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (h : IsStrain Ω u m σ) (hu : LocallyIntegrableOn u Ω) {B : Set (E n)} (hB : MeasurableSet B)
    (hBΘ : B ⊆ densitySet Ω u) :
    m B = ENNReal.ofReal (BV.gaussGreenConst (E n)) *
      ∫⁻ x in B, ‖jumpTensor u x‖ₑ ∂μH[(n : ℝ) - 1] := by
  set μ : Measure (E n) := μH[(n : ℝ) - 1]
  obtain ⟨e, g, L, he, hg, hcov, hjt⟩ := InBDloc.exists_cover_jumpTensor hn hΩ ⟨hu, m, σ, h⟩
  set Γ : ℕ → Set (E n) := fun i ↦ BV.lipGraph (e i) (g i)
  have hΓ : ∀ i, MeasurableSet (Γ i) := fun i ↦
    (BV.isClosed_lipGraph (e i) (hg i).continuous).measurableSet
  have hG : MeasurableSet (⋃ i, Γ i) := MeasurableSet.iUnion hΓ
  have hnull : μ (B \ ⋃ i, Γ i) = 0 := measure_mono_null (sdiff_subset_sdiff_left hBΘ) hcov
  have hD : ∀ i, MeasurableSet (B ∩ disjointed Γ i) := fun i ↦
    hB.inter (MeasurableSet.disjointed hΓ i)
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ B ∩ disjointed Γ i) :=
    fun i j hij ↦ ((disjoint_disjointed Γ hij).mono inter_subset_right inter_subset_right)
  have hU : B ∩ ⋃ i, Γ i = ⋃ i, B ∩ disjointed Γ i := by
    rw [← inter_iUnion, iUnion_disjointed]
  have hsub : ∀ i, B ∩ disjointed Γ i ⊆ BV.lipGraph (e i) (g i) ∩ Ω := fun i x hx ↦
    ⟨disjointed_subset Γ i hx.2, (hBΘ hx.1).1⟩
  rw [← measure_inter_add_sdiff B hG, (h.absolutelyContinuous_hausdorff hn hΩ hu) hnull, add_zero,
    ← lintegral_inter_add_sdiff _ B hG, setLIntegral_measure_zero _ _ hnull, add_zero, hU,
    measure_iUnion hdisj hD, lintegral_iUnion hD hdisj, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [h.measure_eq_lintegral_graphJump hn hΩ hu (he i) (hg i) (hD i) (hsub i)]
  congr 1
  refine setLIntegral_congr_fun_ae (hD i) ?_
  filter_upwards [hjt i] with x hx hxD
  rw [hx (disjointed_subset Γ i hxD.2) (hBΘ hxD.1)]

/-- **The jump formula on `Θ_u` as an identity of measures**:
`|Eu| ⌞ B = |(a - b) ⊙ ν| c ℋ^{n-1} ⌞ B` for measurable `B ⊆ Θ_u`. -/
theorem IsStrain.restrict_densitySet (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {B : Set (E n)} (hB : MeasurableSet B)
    (hBΘ : B ⊆ densitySet Ω u) :
    m.restrict B = (ENNReal.ofReal (BV.gaussGreenConst (E n)) •
      μH[(n : ℝ) - 1].restrict B).withDensity fun x ↦ ‖jumpTensor u x‖ₑ := by
  ext A hA
  rw [Measure.restrict_apply hA, withDensity_apply _ hA, Measure.restrict_smul,
    lintegral_smul_measure, Measure.restrict_restrict hA, smul_eq_mul,
    h.measure_eq_lintegral_jumpTensor hn hΩ hu (hA.inter hB) (inter_subset_right.trans hBΘ)]

/-- **The jump formula on `Θ_u`, polar form**: `σ = (a - b) ⊙ ν / |(a - b) ⊙ ν|` `|Eu|`-a.e. on
`Θ_u`. -/
theorem IsStrain.ae_eq_jumpTensor (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) :
    ∀ᵐ x ∂m, x ∈ densitySet Ω u → σ x = ‖jumpTensor u x‖⁻¹ • jumpTensor u x := by
  obtain ⟨e, g, L, he, hg, hcov, hjt⟩ := InBDloc.exists_cover_jumpTensor hn hΩ ⟨hu, m, σ, h⟩
  have hac := h.absolutelyContinuous_hausdorff hn hΩ hu
  filter_upwards [hac.ae_le (measure_eq_zero_iff_ae_notMem.1 hcov),
    ae_all_iff.2 fun i ↦ h.ae_eq_jump hn hΩ hu (he i) (hg i),
    ae_all_iff.2 fun i ↦ hac.ae_le (hjt i)] with x h0 h1 h2 hxΘ
  obtain ⟨i, hi⟩ : ∃ i, x ∈ BV.lipGraph (e i) (g i) := by
    by_contra hc
    exact h0 ⟨hxΘ, by simpa using hc⟩
  rw [h1 i hi, h2 i hi hxΘ]

/-- The jump tensor is a.e. strongly measurable for `ℋ^{n-1} ⌞ B`, `B ⊆ Θ_u` measurable. -/
theorem InBDloc.aestronglyMeasurable_jumpTensor (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    {B : Set (E n)} (hB : MeasurableSet B) (hBΘ : B ⊆ densitySet Ω u) :
    AEStronglyMeasurable (jumpTensor u) (μH[(n : ℝ) - 1].restrict B) := by
  obtain ⟨e, g, L, he, hg, hcov, hjt⟩ := hu.exists_cover_jumpTensor hn hΩ
  set Γ : ℕ → Set (E n) := fun i ↦ BV.lipGraph (e i) (g i)
  have hΓ : ∀ i, MeasurableSet (Γ i) := fun i ↦
    (BV.isClosed_lipGraph (e i) (hg i).continuous).measurableSet
  have hnull : μH[(n : ℝ) - 1] (B \ ⋃ i, Γ i) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hBΘ) hcov
  have hBU : B =ᵐ[μH[(n : ℝ) - 1]] ⋃ i, B ∩ Γ i := by
    rw [← inter_iUnion, ae_eq_set, sdiff_self_inter, sdiff_eq_empty.2 inter_subset_left]
    exact ⟨hnull, measure_empty⟩
  rw [Measure.restrict_congr_set hBU, aestronglyMeasurable_iUnion_iff]
  intro i
  obtain ⟨F, hF, hFΩ⟩ := exists_stronglyMeasurable_graphJump hΩ hu.1 (he i) (hg i)
  refine hF.aestronglyMeasurable.congr ?_
  refine (ae_restrict_iff' (hB.inter (hΓ i))).2 ?_
  filter_upwards [hjt i] with x hx hxB
  rw [← hx hxB.2 (hBΘ hxB.1), hFΩ (hBΘ hxB.1).1]

/-- **Integrability of the jump**: `jumpTensor u` is `ℋ^{n-1}`-integrable on measurable `B ⊆ Θ_u`
with `|Eu|(B) < ∞`. -/
theorem IsStrain.integrableOn_jumpTensor (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {B : Set (E n)} (hB : MeasurableSet B)
    (hBΘ : B ⊆ densitySet Ω u) (hmB : m B ≠ ∞) :
    IntegrableOn (jumpTensor u) B μH[(n : ℝ) - 1] := by
  have : NeZero n := ⟨by omega⟩
  have hc0 : 0 < BV.gaussGreenConst (E n) := BV.gaussGreenConst_pos
  refine ⟨InBDloc.aestronglyMeasurable_jumpTensor hn hΩ ⟨hu, m, σ, h⟩ hB hBΘ, ?_⟩
  have hlt := h.measure_eq_lintegral_jumpTensor hn hΩ hu hB hBΘ ▸ hmB.lt_top
  exact ENNReal.lt_top_of_mul_ne_top_right hlt.ne (by simp [hc0])

/-- **The jump formula on `Θ_u`, integral form**: `∫_B σ d|Eu| = c ∫_B (a - b) ⊙ ν dℋ^{n-1}` for
measurable `B ⊆ Θ_u`. -/
theorem IsStrain.setIntegral_jumpTensor (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {B : Set (E n)} (hB : MeasurableSet B)
    (hBΘ : B ⊆ densitySet Ω u) :
    ∫ x in B, σ x ∂m =
      BV.gaussGreenConst (E n) • ∫ x in B, jumpTensor u x ∂μH[(n : ℝ) - 1] := by
  have : NeZero n := ⟨by omega⟩
  have hc0 : 0 < BV.gaussGreenConst (E n) := BV.gaussGreenConst_pos
  have hJm := InBDloc.aestronglyMeasurable_jumpTensor hn hΩ ⟨hu, m, σ, h⟩ hB hBΘ
  have hpolar : ∀ᵐ x ∂m.restrict B, σ x = ‖jumpTensor u x‖⁻¹ • jumpTensor u x :=
    (ae_restrict_iff' hB).2 ((h.ae_eq_jumpTensor hn hΩ hu).mono fun x hx hxB ↦ hx (hBΘ hxB))
  rw [integral_congr_ae hpolar, h.restrict_densitySet hn hΩ hu hB hBΘ,
    integral_withDensity_eq_integral_toReal_smul₀ ?_ (ae_of_all _ fun _ ↦ eNorm_lt_top),
    integral_smul_measure, ENNReal.toReal_ofReal hc0.le]
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [toReal_eNorm, smul_smul]
    by_cases h0 : jumpTensor u x = 0
    · simp [h0]
    · rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
  · exact (hJm.eNorm.smul_measure _)

end BD
