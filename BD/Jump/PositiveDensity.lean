/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.KornPoincare
import BD.Jump.Set

/-!
# Jump points have positive density

For `u ∈ BD_loc(Ω)`, every jump point `x ∈ J_u` has positive lower `(n-1)`-density of `|Eu|`, so
`J_u ⊆ Θ_u`. Together with `ℋ^{n-1}(Θ_u ∖ J_u) = 0` ([ACD, Proposition 3.5]) and the covering of
`Θ_u` by Lipschitz graphs, `J_u` is countably `(n-1)`-rectifiable up to an `ℋ^{n-1}`-null set.

## Proof

Let `x ∈ J_u`, with limits `a ≠ b` on the half balls `H^±_r` with normals `±ν`, and suppose that
`|Eu|(B_r(x)) / r^{n-1} → 0` along `r ↓ 0`. Korn–Poincaré gives infinitesimal rigid motions `ρ_r`
with `r^{-n} ∫_{B_r(x)} |u - ρ_r| → 0`. A rigid motion satisfies `ρ(y) + ρ(2x - y) = 2ρ(x)` and
`⟨ρ(y) - ρ(x), y - x⟩ = 0`, hence `|ρ(y) - a| + |ρ(2x - y) - b| ≥ |⟨a - b, y - x⟩| / |y - x|`. On a
cone `{δ |y - x| ≤ |⟨a - b, y - x⟩|}` of positive density in `H⁺_r` the right side is at least `δ`;
since `y ↦ 2x - y` maps `H⁺_r` to `H⁻_r`, this contradicts the half-ball limits. No blow-up and
no rescaling of `Eu` are needed.

## Main declarations

* `IsRigid.add_apply_reflect`, `IsRigid.inner_sub_sub`: the two properties of rigid motions.
* `InBDloc.liminf_pos_of_mem_jumpSetL1`: positive lower density at jump points.
* `InBDloc.jumpSetL1_subset_densitySet`: `J_u ⊆ Θ_u`.
* `InBDloc.exists_isGraphRectifiable_jumpSetL1`,
  `InBDloc.exists_isCountablyRectifiable_jumpSetL1`: `J_u` is countably rectifiable.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n}

/-! ## Rigid motions -/

/-- `ρ(y) + ρ(2x - y) = 2ρ(x)` for an infinitesimal rigid motion (indeed for every affine map). -/
theorem IsRigid.add_apply_reflect {ρ : E n → E n} (h : IsRigid ρ) (x y : E n) :
    ρ y + ρ (x + x - y) = ρ x + ρ x := by
  obtain ⟨A, b, -, hρ⟩ := h
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, hρ, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring_nf

/-- `⟨ρ(y) - ρ(x), y - x⟩ = 0` for an infinitesimal rigid motion. -/
theorem IsRigid.inner_sub_sub {ρ : E n → E n} (h : IsRigid ρ) (x y : E n) :
    ⟪ρ y - ρ x, y - x⟫ = 0 := by
  obtain ⟨A, b, hA, hρ⟩ := h
  have hA' : ∀ i j, A j i = -A i j := fun i j ↦ by
    simpa using congrFun (congrFun hA i) j
  set w := y - x
  have e : ∀ i, (ρ y - ρ x) i = ∑ j, A i j * w j := fun i ↦ by
    simp only [PiLp.sub_apply, hρ, w, mul_sub, Finset.sum_sub_distrib]; ring
  rw [PiLp.inner_apply]
  simp only [e, RCLike.inner_apply, conj_trivial]
  set S := ∑ i, w i * ∑ j, A i j * w j
  have : S = -S := by
    simp only [S, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA' i j]; ring
  linarith

theorem isRigid_zero : IsRigid (0 : E n → E n) :=
  ⟨0, 0, by simp, fun x i ↦ by simp⟩

/-- The pointwise estimate: `|⟨a - b, w⟩| ≤ (|ρ(x + w) - a| + |ρ(x - w) - b|) |w|`. -/
theorem IsRigid.abs_inner_le {ρ : E n → E n} (h : IsRigid ρ) (x y a b : E n) :
    |⟪a - b, y - x⟫| ≤ (‖ρ y - a‖ + ‖ρ (x + x - y) - b‖) * ‖y - x‖ := by
  have e1 : (ρ y - a) - (ρ (x + x - y) - b) = (2 : ℝ) • (ρ y - ρ x) - (a - b) := by
    have := h.add_apply_reflect x y
    rw [two_smul]
    have e : ρ (x + x - y) = ρ x + ρ x - ρ y := by rw [← this]; abel
    rw [e]; abel
  have e2 : ⟪(ρ y - a) - (ρ (x + x - y) - b), y - x⟫ = -⟪a - b, y - x⟫ := by
    rw [e1, inner_sub_left, inner_smul_left, h.inner_sub_sub]; simp
  calc |⟪a - b, y - x⟫| = |⟪(ρ y - a) - (ρ (x + x - y) - b), y - x⟫| := by rw [e2, abs_neg]
    _ ≤ ‖(ρ y - a) - (ρ (x + x - y) - b)‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := by gcongr; exact norm_sub_le _ _

/-! ## A cone of positive measure in a half ball -/

/-- The part `{w ∈ H⁺_1(0) : δ |w| ≤ |⟨d, w⟩|}` of the unit half ball. -/
def coneHalfBall (ν d : E n) (δ : ℝ) : Set (E n) := {w ∈ halfBall 0 ν 1 | δ * ‖w‖ ≤ |⟪d, w⟫|}

theorem exists_volume_coneHalfBall_pos {ν d : E n} (hν : ‖ν‖ = 1) (hd : d ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < volume (coneHalfBall ν d δ) := by
  by_contra hc
  push Not at hc
  have h0 : ∀ k : ℕ, volume (coneHalfBall ν d (1 / ((k : ℝ) + 1))) = 0 := fun k ↦
    nonpos_iff_eq_zero.1 (hc _ (by positivity))
  -- the hyperplane `d^⊥` is null
  have hZ : volume {w : E n | ⟪d, w⟫ = 0} = 0 := by
    have : {w : E n | ⟪d, w⟫ = 0} = (LinearMap.ker (innerₛₗ ℝ d) : Set (E n)) := by ext; simp
    rw [this]
    refine Measure.addHaar_submodule volume _ fun htop ↦ hd ?_
    have : d ∈ LinearMap.ker (innerₛₗ ℝ d) := htop ▸ Submodule.mem_top
    simpa using this
  have hsub : halfBall (0 : E n) ν 1 ⊆
      (⋃ k : ℕ, coneHalfBall ν d (1 / ((k : ℝ) + 1))) ∪ {w | ⟪d, w⟫ = 0} := by
    intro w hw
    by_cases hdw : ⟪d, w⟫ = 0
    · exact Or.inr hdw
    · obtain ⟨k, hk⟩ := exists_nat_gt (‖w‖ / |⟪d, w⟫|)
      refine Or.inl (mem_iUnion.2 ⟨k, hw, ?_⟩)
      have hpos : 0 < |⟪d, w⟫| := abs_pos.2 hdw
      rw [div_lt_iff₀ hpos] at hk
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
  have hpos : 0 < volume (halfBall (0 : E n) ν 1) := by
    have ho : IsOpen (halfBall (0 : E n) ν 1) := by
      have e : halfBall (0 : E n) ν 1 = ball 0 1 ∩ {y | 0 < ⟪y - 0, ν⟫} := rfl
      rw [e]
      exact isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
    refine ho.measure_pos volume ⟨(1 / 2 : ℝ) • ν, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, hν]; norm_num
    · simp [inner_smul_left, hν]
  have := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [measure_iUnion_null h0, hZ, add_zero] at this
  exact hpos.not_ge this

/-- The scaled cone `x + r • coneHalfBall` has measure `r^n |coneHalfBall|`. -/
theorem volume_image_homothety (x : E n) {r : ℝ} (hr : 0 ≤ r) (S : Set (E n)) :
    volume ((fun w ↦ x + r • w) '' S) = ENNReal.ofReal (r ^ n) * volume S := by
  have : (fun w ↦ x + r • w) '' S = (fun y ↦ x + y) '' (r • S) := by
    rw [← image_smul, image_image]
  rw [this, image_add_left, measure_preimage_add, Measure.addHaar_smul_of_nonneg _ hr,
    finrank_euclideanSpace_fin]

/-! ## Positive density at jump points -/

/-- The key estimate at scale `r`:
`δ r^n |K| ≤ ∫_{H⁺_r} |u - a| + ∫_{H⁻_r} |u - b| + 2 ∫_{B_r} |u - ρ|` for every rigid motion `ρ`,
where `K = coneHalfBall ν (a - b) δ`. -/
theorem lintegral_halfBall_ge {x ν a b : E n} {ρ : E n → E n} (hρ : IsRigid ρ) {δ r : ℝ}
    (hr : 0 < r) (hu : AEStronglyMeasurable u (volume.restrict (ball x r))) :
    ENNReal.ofReal δ * (ENNReal.ofReal (r ^ n) * volume (coneHalfBall ν (a - b) δ)) ≤
      (∫⁻ y in halfBall x ν r, ‖u y - a‖ₑ) + (∫⁻ y in halfBall x (-ν) r, ‖u y - b‖ₑ) +
        2 * ∫⁻ y in ball x r, ‖u y - ρ y‖ₑ := by
  set K := coneHalfBall ν (a - b) δ
  set T := (fun w ↦ x + r • w) '' K
  have hρc : Continuous ρ := hρ.contDiff.continuous
  have hT : ∀ y ∈ T, y ∈ halfBall x ν r ∧ x + x - y ∈ halfBall x (-ν) r ∧
      ENNReal.ofReal δ ≤ ‖ρ y - a‖ₑ + ‖ρ (x + x - y) - b‖ₑ := by
    rintro _ ⟨w, ⟨⟨hw1, hw2⟩, hwδ⟩, rfl⟩
    rw [mem_ball, dist_zero_right] at hw1
    rw [sub_zero] at hw2
    have hyx : x + r • w - x = r • w := by abel
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, hyx, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hw1
    · rw [hyx, inner_smul_left]; exact mul_pos (by simpa using hr) hw2
    · rw [mem_ball, dist_eq_norm, show x + x - (x + r • w) - x = -(r • w) by abel, norm_neg,
        norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hw1
    · rw [show x + x - (x + r • w) - x = -(r • w) by abel, inner_neg_left, inner_neg_right,
        neg_neg, inner_smul_left]
      exact mul_pos (by simpa using hr) hw2
    · have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hw2
      have key := hρ.abs_inner_le x (x + r • w) a b
      rw [hyx, inner_smul_right, abs_mul, norm_smul, Real.norm_of_nonneg hr.le,
        abs_of_pos hr] at key
      have hδ : δ ≤ ‖ρ (x + r • w) - a‖ + ‖ρ (x + x - (x + r • w)) - b‖ := by
        have : r * (δ * ‖w‖) ≤ (‖ρ (x + r • w) - a‖ + ‖ρ (x + x - (x + r • w)) - b‖) *
            (r * ‖w‖) := (mul_le_mul_of_nonneg_left hwδ hr.le).trans key
        have h2 : 0 < r * ‖w‖ := mul_pos hr hw0
        nlinarith
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hδ
  have hHp : halfBall x ν r ⊆ ball x r := fun y hy ↦ hy.1
  have hHm : halfBall x (-ν) r ⊆ ball x r := fun y hy ↦ hy.1
  -- `ρ - a` against `u - a` and `u - ρ`
  have hsplit : ∀ (H : Set (E n)) (c : E n), H ⊆ ball x r →
      ∫⁻ y in H, ‖ρ y - c‖ₑ ≤ (∫⁻ y in H, ‖u y - c‖ₑ) + ∫⁻ y in ball x r, ‖u y - ρ y‖ₑ := by
    intro H c hH
    calc ∫⁻ y in H, ‖ρ y - c‖ₑ ≤ ∫⁻ y in H, (‖u y - c‖ₑ + ‖u y - ρ y‖ₑ) :=
          lintegral_mono fun y ↦ by
            calc ‖ρ y - c‖ₑ = ‖(u y - c) - (u y - ρ y)‖ₑ := by congr 1; abel
              _ ≤ _ := eNorm_sub_le
      _ = (∫⁻ y in H, ‖u y - c‖ₑ) + ∫⁻ y in H, ‖u y - ρ y‖ₑ :=
          lintegral_add_left' ((hu.mono_measure (Measure.restrict_mono hH le_rfl)).sub
            (aestronglyMeasurable_const (b := c))).eNorm _
      _ ≤ _ := by gcongr
  -- the reflected term
  have hrefl : ∫⁻ y in T, ‖ρ (x + x - y) - b‖ₑ ≤ ∫⁻ y in halfBall x (-ν) r, ‖ρ y - b‖ₑ := by
    have hmp : MeasurePreserving (fun y : E n ↦ x + x - y) volume volume :=
      Measure.measurePreserving_sub_left volume (x + x)
    have hemb : MeasurableEmbedding (fun y : E n ↦ x + x - y) :=
      (MeasurableEquiv.subLeft (x + x)).measurableEmbedding
    rw [← hmp.setLIntegral_comp_preimage_emb hemb (fun y ↦ ‖ρ y - b‖ₑ)]
    exact lintegral_mono_set fun y hy ↦ (hT y hy).2.1
  calc ENNReal.ofReal δ * (ENNReal.ofReal (r ^ n) * volume K)
      = ∫⁻ _ in T, ENNReal.ofReal δ := by
        rw [setLIntegral_const, volume_image_homothety x hr.le, mul_comm]
    _ ≤ ∫⁻ y in T, (‖ρ y - a‖ₑ + ‖ρ (x + x - y) - b‖ₑ) := by
        refine setLIntegral_mono (by fun_prop) fun y hy ↦ (hT y hy).2.2
    _ = (∫⁻ y in T, ‖ρ y - a‖ₑ) + ∫⁻ y in T, ‖ρ (x + x - y) - b‖ₑ :=
        lintegral_add_left (by fun_prop) _
    _ ≤ (∫⁻ y in halfBall x ν r, ‖ρ y - a‖ₑ) + ∫⁻ y in halfBall x (-ν) r, ‖ρ y - b‖ₑ :=
        add_le_add (lintegral_mono_set (μ := volume) (f := fun y ↦ ‖ρ y - a‖ₑ)
          fun y hy ↦ (hT y hy).1) hrefl
    _ ≤ ((∫⁻ y in halfBall x ν r, ‖u y - a‖ₑ) + ∫⁻ y in ball x r, ‖u y - ρ y‖ₑ) +
          ((∫⁻ y in halfBall x (-ν) r, ‖u y - b‖ₑ) + ∫⁻ y in ball x r, ‖u y - ρ y‖ₑ) :=
        add_le_add (hsplit _ a hHp) (hsplit _ b hHm)
    _ = _ := by ring

/-- **Jump points have positive lower density**: at `x ∈ J_u`,
`liminf_{r ↓ 0} |Eu|(B_r(x)) / r^{n-1} > 0`. -/
theorem InBDloc.liminf_pos_of_mem_jumpSetL1 (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    {x : E n} (hx : x ∈ jumpSetL1 Ω u) :
    0 < liminf (fun r : ℝ => strainMeasure Ω u (ball x r) / ENNReal.ofReal (r ^ (n - 1)))
      (𝓝[>] 0) := by
  obtain ⟨hxΩ, ν, a, b, hν, hab, ha, hb⟩ := hx
  set D := fun r : ℝ => strainMeasure Ω u (ball x r) / ENNReal.ofReal (r ^ (n - 1))
  obtain ⟨δ, hδ, hK⟩ := exists_volume_coneHalfBall_pos hν (sub_ne_zero.2 hab)
  set K := coneHalfBall ν (a - b) δ
  obtain ⟨C, hC⟩ := korn_poincare n (by omega)
  obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hxΩ)
  -- the rigid motions of Korn–Poincaré
  have hrig : ∀ r : ℝ, ∃ ρ : E n → E n, IsRigid ρ ∧ (0 < r → r < R →
      ∫⁻ y in ball x r, ‖u y - ρ y‖ₑ ≤ C * ENNReal.ofReal r * strainMeasure Ω u (ball x r)) := by
    intro r
    by_cases hr : 0 < r ∧ r < R
    · have hsub : closedBall x r ⊆ Ω := (closedBall_subset_closedBall hr.2.le).trans hRΩ
      obtain ⟨ρ, hρ, hb⟩ := hC x r hr.1 u (hu.inBD_ball hΩ hsub)
      refine ⟨ρ, hρ, fun _ _ ↦ ?_⟩
      rwa [(hu.restrict hΩ isOpen_ball (ball_subset_closedBall.trans hsub)).2,
        Measure.restrict_apply_univ] at hb
    · exact ⟨0, isRigid_zero, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hr⟩
  choose ρ hρ hρb using hrig
  -- the estimate at every small scale
  have hest : ∀ r, 0 < r → r < R →
      ENNReal.ofReal δ * volume K ≤
        ((∫⁻ y in halfBall x ν r, ‖u y - a‖ₑ) / ENNReal.ofReal (r ^ n) +
          (∫⁻ y in halfBall x (-ν) r, ‖u y - b‖ₑ) / ENNReal.ofReal (r ^ n)) + 2 * C * D r := by
    intro r hr hrR
    have hsub : ball x r ⊆ Ω :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall hrR.le).trans hRΩ)
    have h1 := lintegral_halfBall_ge (ν := ν) (a := a) (b := b) (hρ r) (δ := δ) hr
      (hu.1.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl))
    have hp : ENNReal.ofReal (r ^ n) ≠ 0 := by simpa using pow_pos hr n
    have hp' : ENNReal.ofReal (r ^ n) = ENNReal.ofReal r * ENNReal.ofReal (r ^ (n - 1)) := by
      rw [← ENNReal.ofReal_mul hr.le, ← pow_succ', Nat.sub_add_cancel hn]
    have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
    rw [mul_left_comm, ENNReal.mul_le_iff_le_inv hp ENNReal.ofReal_ne_top] at h1
    refine h1.trans ?_
    rw [← ENNReal.div_eq_inv_mul, ENNReal.add_div, ENNReal.add_div]
    gcongr
    calc 2 * (∫⁻ y in ball x r, ‖u y - ρ r y‖ₑ) / ENNReal.ofReal (r ^ n)
        ≤ 2 * (C * ENNReal.ofReal r * strainMeasure Ω u (ball x r)) / ENNReal.ofReal (r ^ n) := by
          gcongr; exact hρb r hr hrR
      _ = 2 * C * D r := by
          rw [hp', show 2 * (C * ENNReal.ofReal r * strainMeasure Ω u (ball x r)) =
            ENNReal.ofReal r * (2 * C * strainMeasure Ω u (ball x r)) by ring,
            ENNReal.mul_div_mul_left _ _ hr0 ENNReal.ofReal_ne_top, mul_div_assoc]
  -- the half-ball terms tend to `0`
  set c := ENNReal.ofReal δ * volume K
  have hc : c ≠ 0 := mul_ne_zero (by simpa using hδ) hK.ne'
  have hX : Tendsto (fun r ↦ (∫⁻ y in halfBall x ν r, ‖u y - a‖ₑ) / ENNReal.ofReal (r ^ n) +
      (∫⁻ y in halfBall x (-ν) r, ‖u y - b‖ₑ) / ENNReal.ofReal (r ^ n)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ha.add hb
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), c / 2 / (2 * C) ≤ D r := by
    filter_upwards [Ioo_mem_nhdsGT hR, hX.eventually (gt_mem_nhds (ENNReal.half_pos hc))]
      with r hr hXr
    have hY : c / 2 ≤ 2 * C * D r := by
      by_contra hlt
      push Not at hlt
      have := ENNReal.add_lt_add hXr hlt
      rw [ENNReal.add_halves] at this
      exact (hest r hr.1 hr.2).not_gt this
    exact ENNReal.div_le_of_le_mul (by rwa [mul_comm])
  refine lt_of_lt_of_le ?_ (le_liminf_of_le (by isBoundedDefault) hev)
  exact ENNReal.div_pos (ENNReal.half_pos hc).ne' (by finiteness)

/-- **Jump points have positive density**: `J_u ⊆ Θ_u` for `u ∈ BD_loc(Ω)`. -/
theorem InBDloc.jumpSetL1_subset_densitySet (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    jumpSetL1 Ω u ⊆ densitySet Ω u := fun x hx ↦
  ⟨hx.1, (hu.liminf_pos_of_mem_jumpSetL1 hn hΩ hx).trans_le (liminf_le_limsup
    (by isBoundedDefault) (by isBoundedDefault))⟩

/-- **`J_u` is covered by countably many Lipschitz graphs**, up to an `ℋ^{n-1}`-null set. -/
theorem InBDloc.exists_isGraphRectifiable_jumpSetL1 (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) :
    ∃ T, BV.IsGraphRectifiable T ∧ μH[(n : ℝ) - 1] (jumpSetL1 Ω u \ T) = 0 := by
  obtain ⟨T, hT, h0⟩ := hu.exists_isGraphRectifiable_densitySet hn hΩ
  exact ⟨T, hT, measure_mono_null
    (sdiff_subset_sdiff_left (hu.jumpSetL1_subset_densitySet (by omega) hΩ)) h0⟩

/-- **`J_u` is countably `(n-1)`-rectifiable**, up to an `ℋ^{n-1}`-null set. -/
theorem InBDloc.exists_isCountablyRectifiable_jumpSetL1 (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) :
    ∃ R, BV.IsCountablyRectifiable R ∧ μH[(n : ℝ) - 1] (jumpSetL1 Ω u \ R) = 0 := by
  obtain ⟨T, hT, h0⟩ := hu.exists_isGraphRectifiable_jumpSetL1 hn hΩ
  exact ⟨T, hT.isCountablyRectifiable, h0⟩

end BD
