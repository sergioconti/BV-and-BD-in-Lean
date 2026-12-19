/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# A dyadic lemma for averages over balls

If the oscillation of `g` on balls `B_r(x)` is `o(r)` in the sense of the Poincaré-type bound
`⨍_{B_r} |g - g_{B_r}| ≤ r ε(r)` with `ε(r) → 0`, and `⨍_{B_r} |g| → 0`, then
`(⨍_{B_r} |g|) / r → 0`. This is the telescoping argument over the dyadic radii `r / 2^k`.

## Main declarations

* `setAverage_closedBall_eq_ball`: averages over the closed and the open ball agree.
* `tendsto_setAverage_abs_div_of_poincare`: the dyadic lemma (open balls).
* `tendsto_setAverage_abs_div_of_poincare_closedBall`: the same with closed balls.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

/-- The averages over the closed and the open ball agree, since spheres are null. -/
theorem setAverage_closedBall_eq_ball (x : E) {r : ℝ} (hr : 0 < r) (g : E → ℝ) :
    ⨍ y in closedBall x r, g y = ⨍ y in ball x r, g y := by
  have hsph : volume (sphere x r) = 0 := Measure.addHaar_sphere_of_ne_zero volume x hr.ne'
  have hae : closedBall x r =ᵐ[volume] ball x r := by
    refine (Filter.EventuallySubset.antisymm ?_ ?_)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsph] with y hy hy'
      exact lt_of_le_of_ne (mem_closedBall.1 hy') (fun h ↦ hy (mem_sphere.2 h))
    · exact Eventually.of_forall fun y hy ↦ ball_subset_closedBall hy
  rw [setAverage_eq, setAverage_eq, Measure.real, Measure.real, measure_congr hae,
    Measure.restrict_congr_set hae]

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem integrableOn_ball_of_locallyIntegrable {g : E → ℝ} (hg : LocallyIntegrable g) (x : E)
    (r : ℝ) : IntegrableOn g (ball x r) :=
  (hg.integrableOn_isCompact (isCompact_closedBall x r)).mono_set ball_subset_closedBall

theorem volume_real_ball (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ Module.finrank ℝ E * volume.real (ball (0 : E) 1) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

omit [BorelSpace E] in
theorem volume_real_ball_pos (x : E) {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
theorem abs_setAverage_le {s : Set E} {g : E → ℝ} :
    |⨍ y in s, g y| ≤ ⨍ y in s, |g y| := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 measureReal_nonneg)
  have := MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict s) g
  simpa only [Real.norm_eq_abs] using this

/-- Comparison of the averages over `B_{s/2}` and `B_s`. -/
theorem abs_setAverage_half_sub_le {g : E → ℝ} (hg : LocallyIntegrable g) (x : E) {s : ℝ}
    (hs : 0 < s) :
    |(⨍ y in ball x (s / 2), g y) - ⨍ y in ball x s, g y| ≤
      2 ^ Module.finrank ℝ E * ⨍ y in ball x s, |g y - ⨍ z in ball x s, g z| := by
  set c := ⨍ z in ball x s, g z with hc
  have hs2 : 0 < s / 2 := half_pos hs
  have hB' := volume_real_ball_pos x hs2
  have hB := volume_real_ball_pos x hs
  have hratio : volume.real (ball x s) = 2 ^ Module.finrank ℝ E * volume.real (ball x (s / 2)) := by
    rw [volume_real_ball x hs, volume_real_ball x hs2, div_pow]
    field_simp
  have hi' := integrableOn_ball_of_locallyIntegrable hg x (s / 2)
  have hi := integrableOn_ball_of_locallyIntegrable hg x s
  have hfin' : volume (ball x (s / 2)) ≠ ∞ := measure_ball_lt_top.ne
  have e : (⨍ y in ball x (s / 2), g y) - c = ⨍ y in ball x (s / 2), (g y - c) := by
    rw [setAverage_eq, setAverage_eq, integral_sub hi' (integrableOn_const hfin'),
      setIntegral_const]
    simp only [smul_eq_mul]
    field_simp
  rw [e, setAverage_eq, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hB'.le)]
  have h1 : |∫ y in ball x (s / 2), (g y - c)| ≤ ∫ y in ball x (s / 2), |g y - c| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict _)
      fun y ↦ g y - c
  have hiB : IntegrableOn (fun y ↦ |g y - c|) (ball x s) :=
    (hi.sub (integrableOn_const measure_ball_lt_top.ne)).abs
  have h2 : ∫ y in ball x (s / 2), |g y - c| ≤ ∫ y in ball x s, |g y - c| :=
    setIntegral_mono_set hiB (Eventually.of_forall fun y ↦ abs_nonneg _)
      (ball_subset_ball (by linarith)).eventuallySubset
  have h3 : ∫ y in ball x s, |g y - c| = volume.real (ball x s) *
      ⨍ y in ball x s, |g y - c| := by
    rw [setAverage_eq, smul_eq_mul]; field_simp
  calc (volume.real (ball x (s / 2)))⁻¹ * |∫ y in ball x (s / 2), (g y - c)|
      ≤ (volume.real (ball x (s / 2)))⁻¹ * ∫ y in ball x s, |g y - c| :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hB'.le)
    _ = 2 ^ Module.finrank ℝ E * ⨍ y in ball x s, |g y - c| := by
        rw [h3, hratio]; field_simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
theorem setAverage_abs_nonneg (s : Set E) (g : E → ℝ) : 0 ≤ ⨍ y in s, |g y| := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (setIntegral_nonneg_of_ae
    (Eventually.of_forall fun y ↦ abs_nonneg _))

omit [BorelSpace E] in
/-- `⨍_{B} |g| ≤ ⨍_B |g - g_B| + |g_B|`. -/
theorem setAverage_abs_le_add {g : E → ℝ} (hg : LocallyIntegrable g) (x : E) {s : ℝ}
    (hs : 0 < s) :
    ⨍ y in ball x s, |g y| ≤
      (⨍ y in ball x s, |g y - ⨍ z in ball x s, g z|) + |⨍ z in ball x s, g z| := by
  set c := ⨍ z in ball x s, g z with hc
  have hi := integrableOn_ball_of_locallyIntegrable hg x s
  have hB := volume_real_ball_pos x hs
  have hc' : IntegrableOn (fun _ : E ↦ |c|) (ball x s) := integrableOn_const measure_ball_lt_top.ne
  have h1 : ∫ y in ball x s, |g y| ≤ ∫ y in ball x s, (|g y - c| + |c|) :=
    setIntegral_mono hi.abs ((hi.sub (integrableOn_const measure_ball_lt_top.ne)).abs.add hc')
      fun y ↦ by
        calc |g y| = |(g y - c) + c| := by ring_nf
          _ ≤ |g y - c| + |c| := abs_add_le _ _
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hi2 : IntegrableOn (fun y ↦ |g y - c|) (ball x s) :=
    (hi.sub (integrableOn_const measure_ball_lt_top.ne)).abs
  rw [integral_add hi2 hc', setIntegral_const] at h1
  have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hB.le)
  calc _ ≤ _ := this
    _ = _ := by simp only [smul_eq_mul]; field_simp

/-- **Dyadic lemma.** If `⨍_{B_r(x)} |g - g_{B_r(x)}| ≤ r ε(r)` with `ε(r) → 0` and
`⨍_{B_r(x)} |g| → 0`, then `(⨍_{B_r(x)} |g|) / r → 0`. -/
theorem tendsto_setAverage_abs_div_of_poincare {x : E} {g : E → ℝ} (hg : LocallyIntegrable g)
    {R : ℝ} (hR : 0 < R) (ε : ℝ → ℝ) (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hP : ∀ r ∈ Ioo 0 R, ⨍ y in ball x r, |g y - ⨍ z in ball x r, g z| ≤ r * ε r)
    (h0 : Tendsto (fun r : ℝ ↦ ⨍ y in ball x r, |g y|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ (⨍ y in ball x r, |g y|) / r) (𝓝[>] 0) (𝓝 0) := by
  set n := Module.finrank ℝ E with hn
  set m : ℝ → ℝ := fun s ↦ ⨍ z in ball x s, g z with hm
  rw [Metric.tendsto_nhds]
  intro e he
  set K : ℝ := 1 + 2 * 2 ^ n with hK
  have hKpos : 0 < K := by positivity
  set δ : ℝ := e / (2 * K) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨ρ', hρ'pos, hρ'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1
    (hε.eventually (gt_mem_nhds hδpos)))
  set ρ := min ρ' R with hρ
  have hρpos : 0 < ρ := lt_min hρ'pos hR
  filter_upwards [Ioo_mem_nhdsGT hρpos] with r hr
  obtain ⟨hr0, hrρ⟩ := hr
  -- the radii `r (1/2)^k`
  have hrad : ∀ k : ℕ, r * (1 / 2) ^ k ∈ Ioo 0 ρ := fun k ↦
    ⟨by positivity, lt_of_le_of_lt (mul_le_of_le_one_right hr0.le
      (pow_le_one₀ (by norm_num) (by norm_num))) hrρ⟩
  have hA : ∀ s ∈ Ioo 0 ρ, ⨍ y in ball x s, |g y - m s| ≤ s * δ := fun s hs ↦
    (hP s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩).trans
      (mul_le_mul_of_nonneg_left (hρ' ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩).le hs.1.le)
  have hstep : ∀ s ∈ Ioo 0 ρ, |m (s / 2) - m s| ≤ 2 ^ n * (s * δ) := fun s hs ↦
    (abs_setAverage_half_sub_le hg x hs.1).trans
      (mul_le_mul_of_nonneg_left (hA s hs) (by positivity))
  have htel : ∀ k : ℕ, |m r - m (r * (1 / 2) ^ k)| ≤ 2 ^ n * r * δ * (2 - 2 * (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hstep _ (hrad k)
      have e1 : r * (1 / 2) ^ (k + 1) = r * (1 / 2) ^ k / 2 := by rw [pow_succ]; ring
      rw [e1]
      calc |m r - m (r * (1 / 2) ^ k / 2)|
          ≤ |m r - m (r * (1 / 2) ^ k)| + |m (r * (1 / 2) ^ k / 2) - m (r * (1 / 2) ^ k)| := by
            rw [abs_sub_comm (m (r * (1 / 2) ^ k / 2))]
            exact abs_sub_le _ _ _
        _ ≤ 2 ^ n * r * δ * (2 - 2 * (1 / 2) ^ k) + 2 ^ n * (r * (1 / 2) ^ k * δ) :=
            add_le_add ih h1
        _ = _ := by rw [pow_succ]; ring
  -- `m (r / 2^k) → 0`
  have hlim : Tendsto (fun k : ℕ ↦ m (r * (1 / 2) ^ k)) atTop (𝓝 0) := by
    have hrad_t : Tendsto (fun k : ℕ ↦ r * (1 / 2) ^ k) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ (hrad k).1⟩
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r
    refine squeeze_zero_norm (fun k ↦ ?_) (h0.comp hrad_t)
    rw [Real.norm_eq_abs]
    exact abs_setAverage_le
  have hmr : |m r| ≤ 2 ^ n * r * δ * 2 := by
    have h1 : Tendsto (fun k : ℕ ↦ |m r - m (r * (1 / 2) ^ k)|) atTop (𝓝 |m r - 0|) :=
      (tendsto_const_nhds.sub hlim).abs
    rw [sub_zero] at h1
    refine le_of_tendsto h1 (Eventually.of_forall fun k ↦ (htel k).trans ?_)
    have : 0 ≤ 2 ^ n * r * δ := by positivity
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hfin : ⨍ y in ball x r, |g y| ≤ r * δ + 2 ^ n * r * δ * 2 :=
    (setAverage_abs_le_add hg x hr0).trans (add_le_add (hA r ⟨hr0, hrρ⟩) hmr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (setAverage_abs_nonneg _ _) hr0.le),
    div_lt_iff₀ hr0]
  have : r * δ + 2 ^ n * r * δ * 2 = r * (δ * K) := by rw [hK]; ring
  have h2 : δ * K = e / 2 := by rw [hδ]; field_simp
  rw [this, h2] at hfin
  nlinarith

/-- The dyadic lemma with closed balls in the hypothesis `h0` and the conclusion. -/
theorem tendsto_setAverage_abs_div_of_poincare_closedBall {x : E} {g : E → ℝ}
    (hg : LocallyIntegrable g) {R : ℝ} (hR : 0 < R) (ε : ℝ → ℝ)
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hP : ∀ r ∈ Ioo 0 R, ⨍ y in ball x r, |g y - ⨍ z in ball x r, g z| ≤ r * ε r)
    (h0 : Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r, |g y|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ (⨍ y in closedBall x r, |g y|) / r) (𝓝[>] 0) (𝓝 0) := by
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍ y in closedBall x r, |g y| = ⨍ y in ball x r, |g y| :=
    eventually_nhdsWithin_of_forall fun r hr ↦ setAverage_closedBall_eq_ball x hr _
  have h1 := tendsto_setAverage_abs_div_of_poincare hg hR ε hε hP (h0.congr' heq)
  exact h1.congr' (heq.mono fun r h ↦ by simp only [h])

end BV
