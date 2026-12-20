/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.Basic

/-!
# Limits of ball averages

For `u ∈ BD_loc(Ω)` the averages `⨍_{B_r(x)} u` converge as `r ↓ 0` to the Lebesgue value at points
`x ∈ Ω ∖ D(u)`, and to `(a + b)/2` at points with limits in mean `a` and `b` on the half balls with
normals `±ν`, in particular at jump points. The second statement uses only that the two half balls
have the same volume; no trace theorem is needed.

## Main declarations

* `enorm_setAverage_le`, `enorm_setAverage_sub_le`: `|⨍_s f - a| ≤ ⨍_s |f - a|`.
* `tendsto_setAverage_ball_of_laverage`: limits in mean are limits of averages.
* `InBDloc.eventually_integrableOn`: `u` is integrable on small balls around points of `Ω`.
* `InBDloc.tendsto_setAverage_ball_of_notMem`: the limit outside `D(u)`.
* `InBDloc.tendsto_setAverage_ball_of_halfBall`: the limit `(a + b)/2` at jump points.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n}

/-! ### Averages -/

section General

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

theorem enorm_inv_toReal_le (m : ℝ≥0∞) : ‖(m.toReal)⁻¹‖ₑ ≤ m⁻¹ := by
  rcases eq_or_ne m ⊤ with rfl | ht
  · simp
  rcases eq_or_ne m 0 with rfl | h0
  · simp
  rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht]

omit [CompleteSpace F] in
/-- `|⨍_s f| ≤ ⨍_s |f|`. -/
theorem enorm_setAverage_le (f : X → F) (s : Set X) :
    ‖⨍ y in s, f y ∂μ‖ₑ ≤ ⨍⁻ y in s, ‖f y‖ₑ ∂μ := by
  rw [setAverage_eq, setLAverage_eq, eNorm_smul, ENNReal.div_eq_inv_mul]
  exact mul_le_mul' (enorm_inv_toReal_le _) (eNorm_integral_le_lintegral_eNorm _)

/-- `|⨍_s f - a| ≤ ⨍_s |f - a|`. -/
theorem enorm_setAverage_sub_le {f : X → F} {s : Set X} (hf : IntegrableOn f s μ)
    (h0 : μ s ≠ 0) (ht : μ s ≠ ⊤) (a : F) :
    ‖(⨍ y in s, f y ∂μ) - a‖ₑ ≤ ⨍⁻ y in s, ‖f y - a‖ₑ ∂μ := by
  have e : (⨍ y in s, f y ∂μ) - a = ⨍ y in s, (f y - a) ∂μ := by
    have hr : μ.real s ≠ 0 := by
      rw [measureReal_def]; exact (ENNReal.toReal_pos h0 ht).ne'
    rw [setAverage_eq, setAverage_eq, integral_sub hf (integrableOn_const ht), setIntegral_const,
      smul_sub, smul_smul, inv_mul_cancel₀ hr, one_smul]
  rw [e]
  exact enorm_setAverage_le _ _

end General

/-- **Limits in mean are limits of averages**: if `⨍_{B_r(x)} |u - a| → 0`, then
`⨍_{B_r(x)} u → a`. -/
theorem tendsto_setAverage_ball_of_laverage {x a : E n}
    (hint : ∀ᶠ r : ℝ in 𝓝[>] 0, IntegrableOn u (ball x r))
    (h : Tendsto (fun r : ℝ ↦ ⨍⁻ y in ball x r, ‖u y - a‖ₑ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, u y) (𝓝[>] 0) (𝓝 a) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hint, self_mem_nhdsWithin] with r hr hr0
  rw [eDist_eq_eNorm_sub]
  exact enorm_setAverage_sub_le hr (measure_ball_pos volume x hr0).ne' measure_ball_lt_top.ne a

/-- Near a point of `Ω`, a field in `BD_loc(Ω)` is integrable on small balls. -/
theorem InBDloc.eventually_integrableOn (hu : InBDloc Ω u) (hΩ : IsOpen Ω) {x : E n}
    (hx : x ∈ Ω) : ∀ᶠ r : ℝ in 𝓝[>] 0, IntegrableOn u (ball x r) := by
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  exact (hu.1.integrableOn_compact_subset hsub (isCompact_closedBall x R)).mono_set
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le))

/-! ### The two kinds of limits -/

/-- **Outside `D(u)`** the averages converge to the Lebesgue value. -/
theorem InBDloc.tendsto_setAverage_ball_of_notMem (hΩ : IsOpen Ω) (hu : InBDloc Ω u) {x : E n}
    (hx : x ∈ Ω) (hd : x ∉ discontinuitySet Ω u) :
    ∃ a, Tendsto (fun r : ℝ ↦ ⨍⁻ y in ball x r, ‖u y - a‖ₑ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, u y) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨a, ha⟩ := hu.exists_laverage_of_notMem hΩ hx hd
  exact ⟨a, ha, tendsto_setAverage_ball_of_laverage (hu.eventually_integrableOn hΩ hx) ha⟩

/-- **At jump points** the averages converge to the mean of the one-sided limits: if `u → a` in
mean on the half balls with normal `ν` and `u → b` on those with normal `-ν`, then
`⨍_{B_r(x)} u → (a + b)/2`. -/
theorem InBDloc.tendsto_setAverage_ball_of_halfBall (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    (hu : InBDloc Ω u) {x ν a b : E n} (hx : x ∈ Ω) (hν : ν ≠ 0)
    (ha : MeanLimit u (halfBall x ν) a) (hb : MeanLimit u (halfBall x (-ν)) b) :
    Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, u y) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • (a + b))) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set c := volume (ball (0 : E n) 1)
  have c0 : c ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  rw [tendsto_iff_edist_tendsto_0]
  have lim : Tendsto (fun r : ℝ ↦ c⁻¹ * ((∫⁻ y in halfBall x ν r, ‖u y - a‖ₑ) /
      ENNReal.ofReal (r ^ n) + (∫⁻ y in halfBall x (-ν) r, ‖u y - b‖ₑ) / ENNReal.ofReal (r ^ n)))
      (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := c⁻¹) (ha.add hb) (Or.inr (ENNReal.inv_ne_top.mpr c0))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hu.eventually_integrableOn hΩ hx, self_mem_nhdsWithin] with r hint hr0
  have hr0 : (0 : ℝ) < r := hr0
  have hsum := volume_halfBall_add_neg x hν r
  have hsym := volume_halfBall_neg x ν r
  set H₁ := halfBall x ν r
  set H₂ := halfBall x (-ν) r
  have hH₁ : MeasurableSet H₁ := measurableSet_halfBall x ν r
  have hH₂ : MeasurableSet H₂ := measurableSet_halfBall x (-ν) r
  have hdisj : Disjoint H₁ H₂ := by
    rw [Set.disjoint_left]
    rintro y ⟨-, h1⟩ ⟨-, h2⟩
    rw [inner_neg_right] at h2
    linarith
  have hB : volume (ball x r) = ENNReal.ofReal (r ^ n) * c := by
    rw [Measure.addHaar_ball_of_pos volume x hr0, finrank_euclideanSpace_fin]
  have hp0 : ENNReal.ofReal (r ^ n) ≠ 0 := by
    simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using pow_pos hr0 n
  have hBt : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hB0 : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr0).ne'
  have hsub : H₁ ∪ H₂ ⊆ ball x r := union_subset (fun y hy ↦ hy.1) (fun y hy ↦ hy.1)
  have hae : H₁ ∪ H₂ =ᵐ[volume] ball x r := by
    refine ae_eq_of_subset_of_measure_ge hsub ?_ (hH₁.union hH₂).nullMeasurableSet hBt
    rw [measure_union hdisj hH₂, hsum]
  have i₁ : IntegrableOn u H₁ := hint.mono_set fun y hy ↦ hy.1
  have i₂ : IntegrableOn u H₂ := hint.mono_set fun y hy ↦ hy.1
  set V := volume.real (ball x r) with hV
  have hV0 : V ≠ 0 := by
    rw [hV, measureReal_def]; exact (ENNReal.toReal_pos hB0 hBt).ne'
  have hV₁ : volume.real H₁ = V / 2 := by
    rw [hV, measureReal_def, measureReal_def, ← hsum, hsym, ← two_mul, ENNReal.toReal_mul]
    simp
  have hV₂ : volume.real H₂ = V / 2 := by
    rw [measureReal_def, hsym, ← measureReal_def, hV₁]
  have key : (⨍ y in ball x r, u y) - (1 / 2 : ℝ) • (a + b) =
      V⁻¹ • ((∫ y in H₁, (u y - a)) + ∫ y in H₂, (u y - b)) := by
    rw [setAverage_eq, ← hV, ← setIntegral_congr_set hae,
      setIntegral_union hdisj hH₂ i₁ i₂,
      integral_sub i₁ (integrableOn_const (measure_ne_top_of_subset (fun y hy ↦ hy.1) hBt)),
      integral_sub i₂ (integrableOn_const (measure_ne_top_of_subset (fun y hy ↦ hy.1) hBt)),
      setIntegral_const, setIntegral_const, hV₁, hV₂]
    have h2 : V⁻¹ * (V / 2) = 1 / 2 := by field_simp
    simp only [smul_add, smul_sub, smul_smul, h2]
    abel
  rw [eDist_eq_eNorm_sub, key, eNorm_smul]
  calc ‖V⁻¹‖ₑ * ‖(∫ y in H₁, (u y - a)) + ∫ y in H₂, (u y - b)‖ₑ
      ≤ (volume (ball x r))⁻¹ * ((∫⁻ y in H₁, ‖u y - a‖ₑ) + ∫⁻ y in H₂, ‖u y - b‖ₑ) := by
        refine mul_le_mul' (enorm_inv_toReal_le _) ((eNorm_add_le _ _).trans ?_)
        exact add_le_add (eNorm_integral_le_lintegral_eNorm _)
          (eNorm_integral_le_lintegral_eNorm _)
    _ = _ := by
        rw [hB, ENNReal.mul_inv (Or.inl hp0) (Or.inl ENNReal.ofReal_ne_top),
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_add]
        ring

end BD
