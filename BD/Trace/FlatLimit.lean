/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# Box limits from trace estimates

Let `G` be integrable on `U × (-δ, δ)`, `m` finite there, and let `γ` satisfy the estimates of
`HasVertDeriv.exists_trace`. Then at almost every `y₀ ∈ U`,
`r^{-(d+1)} ∫_{B_r(y₀) × (0, r)} |G - γ(y₀)| → 0`, `d = dim W`.

## Proof

`∫_{B_r × (0,r)} |G - γ(y₀)| ≤ r m(B_r × (0, r]) + r ∫_{B_r} |γ - γ(y₀)|`. The second term is
`o(r^{d+1})` at Lebesgue points of `γ` (which is locally integrable by the first estimate). For the
first: the measures `ν_ρ(S) = m(S × (0, ρ])` on `W` decrease to `0` as `ρ → 0`; at almost every
`y₀` the density `lim_r ν_ρ(B_r(y₀)) / |B_r|` exists for all `ρ = 1/k`, and these densities tend to
`0` almost everywhere because their integrals do.

## Main declarations

* `ae_tendsto_box_of_trace`: the box limits at almost every point.
* `lintegral_box_le`: the estimate of the integral over a box.
* `integrableOn_of_trace`: `γ` is integrable on `U`.
* `ae_tendsto_measure_box_div`: `m(B_r(y₀) × (0, r]) / |B_r(y₀)| → 0` at almost every `y₀ ∈ U`.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace BD

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Integral over a box:
`∫_{B_r × (0,r)} |G - γ(y₀)| ≤ r (m(B_r × (0,r]) + ∫_{B_r} |γ - γ(y₀)|)`. -/
lemma lintegral_box_le {U : Set W} {δ : ℝ} {G : W × ℝ → ℝ}
    (hG : IntegrableOn G (U ×ˢ Ioo (-δ) δ)) {m : Measure (W × ℝ)} {γ : W → ℝ}
    (hγ : Measurable γ)
    (h2 : ∀ V, IsOpen V → V ⊆ U → ∀ᵐ t, t ∈ Ioo 0 δ →
      ∫⁻ y in V, ‖G (y, t) - γ y‖ₑ ≤ m (V ×ˢ Ioc 0 t))
    {y₀ : W} {r : ℝ} (hr0 : 0 < r) (hr : r < δ) (hB : ball y₀ r ⊆ U) :
    ∫⁻ p in ball y₀ r ×ˢ Ioo 0 r, ‖G p - γ y₀‖ₑ ≤
      ENNReal.ofReal r * (m (ball y₀ r ×ˢ Ioc 0 r) + ∫⁻ y in ball y₀ r, ‖γ y - γ y₀‖ₑ) := by
  set B := ball y₀ r
  have hsub : B ×ˢ Ioo 0 r ⊆ U ×ˢ Ioo (-δ) δ :=
    prod_mono hB (Ioo_subset_Ioo (by linarith) hr.le)
  have hγ1 : Measurable fun p : W × ℝ ↦ ‖γ p.1 - γ y₀‖ₑ :=
    ((hγ.comp measurable_fst).sub_const _).eNorm
  have hGm : AEMeasurable (fun p ↦ ‖G p - γ p.1‖ₑ)
      ((volume.restrict B).prod (volume.restrict (Ioo 0 r))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hG.mono_set hsub).aestronglyMeasurable.sub
      (hγ.comp measurable_fst).aestronglyMeasurable).eNorm
  calc ∫⁻ p in B ×ˢ Ioo 0 r, ‖G p - γ y₀‖ₑ
      ≤ ∫⁻ p in B ×ˢ Ioo 0 r, (‖G p - γ p.1‖ₑ + ‖γ p.1 - γ y₀‖ₑ) :=
        lintegral_mono fun p ↦ by
          rw [← sub_add_sub_cancel (G p) (γ p.1)]; exact eNorm_add_le _ _
    _ = (∫⁻ p in B ×ˢ Ioo 0 r, ‖G p - γ p.1‖ₑ) + ∫⁻ p in B ×ˢ Ioo 0 r, ‖γ p.1 - γ y₀‖ₑ :=
        lintegral_add_right _ hγ1
    _ ≤ ENNReal.ofReal r * m (B ×ˢ Ioc 0 r) +
          ENNReal.ofReal r * ∫⁻ y in B, ‖γ y - γ y₀‖ₑ := by
      gcongr ?_ + ?_
      · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hGm]
        calc ∫⁻ t in Ioo 0 r, ∫⁻ y in B, ‖G (y, t) - γ y‖ₑ
            ≤ ∫⁻ t in Ioo 0 r, m (B ×ˢ Ioc 0 r) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_of_ae (h2 B isOpen_ball hB),
                ae_restrict_mem measurableSet_Ioo] with t ht ht'
              exact (ht ⟨ht'.1, ht'.2.trans hr⟩).trans
                (measure_mono (prod_mono subset_rfl (Ioc_subset_Ioc_right ht'.2.le)))
          _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
      · rw [Measure.volume_eq_prod, setLIntegral_prod _ hγ1.aemeasurable]
        simp only [setLIntegral_const, Real.volume_Ioo, sub_zero]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
    _ = _ := (mul_add _ _ _).symm

/-- The first trace estimate makes `γ` integrable on `U`. -/
lemma integrableOn_of_trace {U : Set W} (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ)
    {G : W × ℝ → ℝ} (hG : IntegrableOn G (U ×ˢ Ioo (-δ) δ)) {m : Measure (W × ℝ)}
    (hm : m (U ×ˢ Ioo (-δ) δ) < ⊤) {γ : W → ℝ} (hγ : Measurable γ)
    (h1 : ∀ V, IsOpen V → V ⊆ U → ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in V, ‖s⁻¹ * (∫ t in Ioo 0 s, G (y, t)) - γ y‖ₑ ≤ m (V ×ˢ Ioc 0 s)) :
    IntegrableOn γ U := by
  set s := δ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsδ : s < δ := by rw [hs]; linarith
  have hGs : Integrable G ((volume.restrict U).prod (volume.restrict (Ioo 0 s))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hG.mono_set (prod_mono subset_rfl (Ioo_subset_Ioo (by linarith) hsδ.le))
  have hA : Integrable (fun y ↦ s⁻¹ * ∫ t in Ioo 0 s, G (y, t)) (volume.restrict U) :=
    hGs.integral_prod_left.const_mul _
  have hD : Integrable (fun y ↦ s⁻¹ * (∫ t in Ioo 0 s, G (y, t)) - γ y)
      (volume.restrict U) := by
    refine ⟨hA.aestronglyMeasurable.sub hγ.aestronglyMeasurable, ?_⟩
    refine (h1 U hU subset_rfl s ⟨hs0, hsδ⟩).trans_lt (lt_of_le_of_lt (measure_mono ?_) hm)
    exact prod_mono subset_rfl fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (hA.sub hD).congr (ae_of_all _ fun y ↦ sub_sub_cancel _ _)

/-- If `m` is finite on `U × (-δ, δ)`, then `m(B_r(y₀) × (0, r]) / |B_r(y₀)| → 0` as `r → 0` for
almost every `y₀ ∈ U`. -/
lemma ae_tendsto_measure_box_div {U : Set W} (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ)
    {m : Measure (W × ℝ)} (hm : m (U ×ˢ Ioo (-δ) δ) < ⊤) :
    ∀ᵐ y₀ ∂(volume : Measure W), y₀ ∈ U →
      Tendsto (fun r ↦ m (ball y₀ r ×ˢ Ioc 0 r) / volume (closedBall y₀ r)) (𝓝[>] 0)
        (𝓝 0) := by
  set ρ : ℕ → ℝ := fun k ↦ δ / (k + 2) with hρ
  have hρ0 : ∀ k, 0 < ρ k := fun k ↦ by positivity
  have hρδ : ∀ k, ρ k < δ := fun k ↦ by
    simp only [hρ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [k.cast_nonneg (α := ℝ)]
  set S : ℕ → Set (W × ℝ) := fun k ↦ U ×ˢ Ioc 0 (ρ k) with hS
  have hSsub : ∀ k, S k ⊆ U ×ˢ Ioo (-δ) δ := fun k ↦
    prod_mono subset_rfl fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans_lt (hρδ k)⟩
  have hSfin : ∀ k, m (S k) ≠ ⊤ := fun k ↦ ((measure_mono (hSsub k)).trans_lt hm).ne
  set ν : ℕ → Measure W := fun k ↦ (m.restrict (S k)).map Prod.fst with hν
  have hνfin : ∀ k, IsFiniteMeasure (ν k) := fun k ↦ by
    have := isFiniteMeasure_restrict.2 (hSfin k)
    simp only [hν]
    infer_instance
  have hνuniv : ∀ k, ν k univ = m (S k) := fun k ↦ by
    simp [hν, Measure.map_apply measurable_fst MeasurableSet.univ]
  have hνlim : Tendsto (fun k ↦ ν k univ) atTop (𝓝 0) := by
    simp_rw [hνuniv]
    have hanti : Antitone S := fun i j hij ↦ prod_mono subset_rfl
      (Ioc_subset_Ioc_right (div_le_div_of_nonneg_left hδ.le (by positivity)
        (by gcongr)))
    have hempty : ⋂ k, S k = ∅ := by
      refine iInter_eq_empty_iff.2 fun p ↦ ?_
      by_cases hp : 0 < p.2
      · obtain ⟨k, hk⟩ := exists_nat_gt (δ / p.2)
        refine ⟨k, fun h ↦ ?_⟩
        have h' : p.2 ≤ δ / (k + 2) := h.2.2
        rw [div_lt_iff₀ hp] at hk
        rw [le_div_iff₀ (by positivity)] at h'
        nlinarith
      · exact ⟨0, fun h ↦ hp h.2.1⟩
    have := tendsto_measure_iInter_atTop (μ := m) (s := S)
      (fun k ↦ (hU.measurableSet.prod measurableSet_Ioc).nullMeasurableSet) hanti
      ⟨0, hSfin 0⟩
    rwa [hempty, measure_empty] at this
  set f : ℕ → W → ℝ≥0∞ := fun k ↦ (ν k).rnDeriv volume
  have hconv : ∀ᵐ y₀ ∂(volume : Measure W), ∀ k, Tendsto
      (fun r ↦ ν k (closedBall y₀ r) / volume (closedBall y₀ r)) (𝓝[>] 0) (𝓝 (f k y₀)) :=
    ae_all_iff.2 fun k ↦ Besicovitch.ae_tendsto_rnDeriv (ν k) volume
  have hinf : ∀ᵐ y₀ ∂(volume : Measure W), ⨅ k, f k y₀ = 0 := by
    have hmeas : Measurable fun y ↦ ⨅ k, f k y :=
      Measurable.iInf fun k ↦ Measure.measurable_rnDeriv _ _
    have := (lintegral_eq_zero_iff hmeas).1 <| le_antisymm (ge_of_tendsto' hνlim fun k ↦
      (lintegral_mono fun y ↦ iInf_le _ k).trans Measure.lintegral_rnDeriv_le) zero_le
    filter_upwards [this] with y hy
    simpa using hy
  filter_upwards [hconv, hinf] with y₀ hy₀ hi hU₀
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hU y₀ hU₀
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k, f k y₀ < ε := iInf_lt_iff.1 (hi ▸ hε)
  filter_upwards [(hy₀ k).eventually (gt_mem_nhds hk),
    Ioo_mem_nhdsGT (lt_min hε₀ (hρ0 k))] with r hr hr'
  refine le_trans (ENNReal.div_le_div_right ?_ _) hr.le
  rw [Measure.map_apply measurable_fst measurableSet_closedBall,
    Measure.restrict_apply (measurable_fst measurableSet_closedBall)]
  refine measure_mono fun p hp ↦ ⟨ball_subset_closedBall hp.1,
    hball (ball_subset_ball (hr'.2.le.trans (min_le_left _ _)) hp.1), hp.2.1,
    hp.2.2.trans (hr'.2.le.trans (min_le_right _ _))⟩

/-- **Box limits** at almost every point. -/
theorem ae_tendsto_box_of_trace {U : Set W} (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ)
    {G : W × ℝ → ℝ} (hG : IntegrableOn G (U ×ˢ Ioo (-δ) δ)) {m : Measure (W × ℝ)}
    (hm : m (U ×ˢ Ioo (-δ) δ) < ⊤) {γ : W → ℝ} (hγ : Measurable γ)
    (h1 : ∀ V, IsOpen V → V ⊆ U → ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in V, ‖s⁻¹ * (∫ t in Ioo 0 s, G (y, t)) - γ y‖ₑ ≤ m (V ×ˢ Ioc 0 s))
    (h2 : ∀ V, IsOpen V → V ⊆ U → ∀ᵐ t, t ∈ Ioo 0 δ →
      ∫⁻ y in V, ‖G (y, t) - γ y‖ₑ ≤ m (V ×ˢ Ioc 0 t)) :
    ∀ᵐ y₀ ∂(volume : Measure W), y₀ ∈ U →
      Tendsto (fun r ↦ (∫⁻ p in ball y₀ r ×ˢ Ioo 0 r, ‖G p - γ y₀‖ₑ) /
        ENNReal.ofReal r ^ (finrank ℝ W + 1)) (𝓝[>] 0) (𝓝 0) := by
  set g := U.indicator γ
  have hg : Integrable g :=
    (integrable_indicator_iff hU.measurableSet).2 (integrableOn_of_trace hU hδ hG hm hγ h1)
  have hD : ∀ᵐ y₀ ∂(volume : Measure W), Tendsto (fun r ↦ (∫⁻ y in closedBall y₀ r,
      ‖g y - g y₀‖ₑ) / volume (closedBall y₀ r)) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [VitaliFamily.ae_tendsto_lintegral_eNorm_sub_div_of_integrable
      (Besicovitch.vitaliFamily (volume : Measure W)) hg] with y₀ hy₀
    exact hy₀.comp (Besicovitch.tendsto_filterAt _ _)
  filter_upwards [ae_tendsto_measure_box_div hU hδ hm, hD] with y₀ hC hD' hy₀
  specialize hC hy₀
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hU y₀ hy₀
  set c := (volume : Measure W) (ball 0 1)
  have hc0 : c ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hctop : c ≠ ⊤ := measure_ball_lt_top.ne
  have hlim : Tendsto (fun r ↦ c * (m (ball y₀ r ×ˢ Ioc 0 r) / volume (closedBall y₀ r) +
      (∫⁻ y in closedBall y₀ r, ‖g y - g y₀‖ₑ) / volume (closedBall y₀ r))) (𝓝[>] 0)
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hC.add hD') (Or.inr hctop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ hδ)] with r hr
  have hr0 : 0 < r := hr.1
  have hrε : r < ε₀ := hr.2.trans_le (min_le_left _ _)
  have hrδ : r < δ := hr.2.trans_le (min_le_right _ _)
  have hBU : ball y₀ r ⊆ U := (ball_subset_ball hrε.le).trans hball
  have hI : ∫⁻ y in ball y₀ r, ‖γ y - γ y₀‖ₑ ≤ ∫⁻ y in closedBall y₀ r, ‖g y - g y₀‖ₑ := by
    calc _ = ∫⁻ y in ball y₀ r, ‖g y - g y₀‖ₑ :=
          setLIntegral_congr_fun measurableSet_ball fun y hy ↦ by
            simp [g, indicator_of_mem (hBU hy), indicator_of_mem hy₀]
      _ ≤ _ := lintegral_mono_set ball_subset_closedBall
  set M := m (ball y₀ r ×ˢ Ioc 0 r)
  set I := ∫⁻ y in closedBall y₀ r, ‖g y - g y₀‖ₑ
  have hr0' : ENNReal.ofReal r ≠ 0 := by simpa using hr0
  calc _ ≤ ENNReal.ofReal r * (M + I) / ENNReal.ofReal r ^ (finrank ℝ W + 1) :=
        ENNReal.div_le_div_right ((lintegral_box_le hG hγ h2 hr0 hrδ hBU).trans
          (by gcongr)) _
    _ = c * ((M + I) / volume (closedBall y₀ r)) := by
        rw [Measure.addHaar_closedBall _ _ hr0.le, ENNReal.ofReal_pow hr0.le, pow_succ,
          mul_comm (ENNReal.ofReal r), ENNReal.mul_div_mul_right _ _ hr0' ENNReal.ofReal_ne_top,
          ← ENNReal.mul_div_mul_right (M + I) _ hc0 hctop, mul_comm (M + I), mul_div_assoc]
    _ = _ := by rw [ENNReal.add_div]

end BD
