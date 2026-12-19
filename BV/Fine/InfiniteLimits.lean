/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Federer
import BV.Perimeter.Coarea

/-!
# The approximate limits of a `BV` function are finite `μH[n-1]`-a.e.

Let `f ∈ BV(Ω)` and let `Z` be the set of the points of `Ω` where all superlevel sets `{f > t}` have
upper density at least `θ > 0`. Then `μH[n-1](Z) = 0`. The proof is that of the boxing inequality:
by the coarea formula there are levels `t → ∞` with `P({f > t}, Ω) → 0`; since `|{f > t}| → 0`,
around each point of `Z` there is a small ball in which `{f > t}` has density exactly `θ`, and there
the relative isoperimetric inequality bounds `r^{n-1}` by the perimeter; conclude by Vitali's
covering lemma.

## Main declarations

* `exists_level_small`: levels with small volume and perimeter.
* `hausdorff_upperLimit_eq_top`: `μH[n-1]({f⁺ = ∞}) = 0`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem levelFun_eq_indicator (f : E → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    levelFun f t = {y | t < f y}.indicator fun _ ↦ (1 : ℝ) := by
  funext x
  simp [levelFun, superInd_apply, Set.indicator, not_lt.2 ht]

/-- There are levels `t > 0` such that `{f > t} ∩ Ω` has arbitrarily small volume and perimeter. -/
theorem exists_level_small {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f) {ε b : ℝ≥0∞}
    (hε : 0 < ε) (hb : 0 < b) : ∃ t : ℝ, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) ∧
      varPush Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) univ ≤ ε ∧
      volume ({y | t < f y} ∩ Ω) < b := by
  set I := ∫⁻ x in Ω, ‖f x‖ₑ with hI
  have hIfin : I ≠ ∞ := hfBV.1.2.ne
  set T : ℝ := (I / b).toReal + 1 with hT
  have hT0 : 0 < T := by positivity
  have hvol : ∀ t, T ≤ t → volume ({y | t < f y} ∩ Ω) < b := fun t ht ↦ by
    by_contra hcon
    have h1 := mul_meas_ge_le_lintegral (μ := volume.restrict (Ω : Set E)) hf.eNorm
      (ENNReal.ofReal t)
    have h2 : b ≤ volume.restrict (Ω : Set E) {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := by
      rw [Measure.restrict_apply (measurableSet_le measurable_const hf.eNorm)]
      refine (not_lt.1 hcon).trans (measure_mono (inter_subset_inter_left _ fun y hy ↦ ?_))
      change ENNReal.ofReal t ≤ ‖f y‖ₑ
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((le_of_lt hy).trans (le_abs_self _))
    have h3 : ENNReal.ofReal t * b ≤ I := (mul_le_mul_right h2 _).trans h1
    have hbtop : b ≠ ∞ := by
      rintro rfl
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (hT0.trans_le ht)).ne', top_le_iff] at h3
      exact hIfin h3
    have h4 : ENNReal.ofReal t ≤ I / b := (ENNReal.le_div_iff_mul_le (Or.inl hb.ne')
      (Or.inl hbtop)).2 h3
    have h5 := ENNReal.toReal_mono (ENNReal.div_ne_top hIfin hb.ne') h4
    rw [ENNReal.toReal_ofReal (hT0.le.trans ht)] at h5
    linarith
  by_contra hcon
  push Not at hcon
  have hcoarea := totalVariation_eq_lintegral_levelFun hf hfBV.1 hfBV.2.ne MeasurableSet.univ
  have hlow : ∀ᵐ t ∂(volume.restrict (Ioi T)),
      ε ≤ totalVariation Ω (levelFun f t) univ := by
    filter_upwards [ae_restrict_of_ae (ae_memBV_levelFun hf hfBV.1 hfBV.2.ne),
      ae_restrict_mem measurableSet_Ioi] with t h1 h2
    have ht : T ≤ t := le_of_lt h2
    rw [levelFun_eq_indicator f (hT0.le.trans ht)] at h1 ⊢
    by_contra h3
    refine absurd (hvol t ht) (not_lt.2 (hcon t h1 ?_))
    rw [varPush, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
    exact (not_le.1 h3).le
  have htop : (∞ : ℝ≥0∞) ≤ totalVariation Ω f univ := by
    rw [hcoarea]
    calc (∞ : ℝ≥0∞) = ∫⁻ _ in Ioi T, ε := by
          rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top hε.ne']
      _ ≤ ∫⁻ t in Ioi T, totalVariation Ω (levelFun f t) univ := lintegral_mono_ae hlow
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact (measure_lt_top (totalVariation Ω f) univ).not_ge htop

/-- **`f⁺ < ∞` up to an `μH[n-1]`-null set**: the points where all the superlevel sets have upper
density at least `θ` form a null set. -/
theorem hausdorff_upperLimit_eq_top {f : E → ℝ} (hf : Measurable f) (hfBV : MemBV Ω f) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] {x | x ∈ (Ω : Set E) ∧
      ∀ t : ℝ, ∃ᶠ r in 𝓝[>] (0 : ℝ), θ ≤ volRatio {y | t < f y} x r} = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k := Module.finrank ℝ E - 1 with hk
  set Z := {x | x ∈ (Ω : Set E) ∧
    ∀ t : ℝ, ∃ᶠ r in 𝓝[>] (0 : ℝ), θ ≤ volRatio {y | t < f y} x r} with hZ
  obtain ⟨c, hc, hlow⟩ := exists_varMeasure_lower_of_band Ω hp
  set q : ℝ := 1 / (p : ℝ) with hq
  set s : ℝ≥0∞ := ENNReal.ofReal (c * θ ^ q / 2 ^ k) with hs
  have hs0 : s ≠ 0 := by
    rw [hs, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  set Zj : ℕ → Set E := fun j ↦ {x | x ∈ Z ∧ closedBall x (1 / ((j : ℝ) + 1)) ⊆ Ω} with hZj
  have hcov : Z ⊆ ⋃ j, Zj j := fun x hx ↦ by
    obtain ⟨R, hR, hRΩ⟩ := exists_closedBall_subset_opens hx.1
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hR
    exact mem_iUnion.2 ⟨j, hx, (closedBall_subset_closedBall hj.le).trans hRΩ⟩
  refine measure_mono_null hcov (measure_iUnion_null fun j ↦ ?_)
  refine (mul_eq_zero.1 (le_antisymm
    (HausdorffDensity.hausdorffMeasure_mul_le_of_preH (t := s) (b := 0) fun δ hδ ↦ ?_)
    bot_le)).resolve_left hs0
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ≥0∞)) (f := fun ε : ℝ≥0∞ ↦ 4 ^ k * ε) ?_
    (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  · have h := ENNReal.Tendsto.const_mul (a := 4 ^ k) (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)))
      (Or.inr (by finiteness))
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  set R : ℝ := min (δ / 8) (1 / ((j : ℝ) + 1)) with hR
  have hR0 : 0 < R := lt_min (by positivity) (by positivity)
  obtain ⟨t, htBV, htV, htvol⟩ := exists_level_small hf hfBV (b := ENNReal.ofReal θ *
    volume (ball (0 : E) R)) hε (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hθ).ne'
      (measure_ball_pos _ _ hR0).ne')
  set A := {y | t < f y} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hf
  refine (HausdorffDensity.pre_mul_le_of_exists (varPush Ω (A.indicator fun _ ↦ (1 : ℝ))) k (Zj j) s
    (U := univ) fun x hx ↦ ?_).trans (by gcongr)
  -- the ratio at radius `R` is small
  have hRx : volRatio A x R < θ := by
    rw [volRatio, div_lt_iff₀ (volume_ball_toReal_pos x hR0)]
    have hsub : A ∩ ball x R ⊆ A ∩ Ω := inter_subset_inter_right _ (ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (min_le_right _ _)).trans hx.2))
    have h1 := (measure_mono hsub).trans_lt htvol
    rw [← Measure.addHaar_ball_center volume x R] at h1
    have h2 := (ENNReal.toReal_lt_toReal (h1.trans_le le_top).ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)).2 h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ.le] at h2
  obtain ⟨r₁, hr₁, hr₁0, hr₁R⟩ := ((hx.1.2 t).and_eventually (Ioo_mem_nhdsGT hR0)).exists
  obtain ⟨r, ⟨hr1, hr2⟩, hrθ⟩ := intermediate_value_Icc' hr₁R.le
    ((continuousOn_volRatio A x).mono fun r hr ↦ hr₁0.trans_le hr.1) ⟨hRx.le, hr₁⟩
  have hr0 : 0 < r := hr₁0.trans_le hr1
  have hball : ball x r ⊆ (Ω : Set E) := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (hr2.trans (min_le_right _ _))).trans hx.2)
  refine ⟨r, hr0, hr2.trans (min_le_left _ _), subset_univ _, ?_⟩
  have h1 := hlow hAm htBV x r θ hθ hr0 hball hrθ.ge (by rw [hrθ]; linarith)
  have h3 : s * ENNReal.ofReal (2 * r) ^ k = ENNReal.ofReal (c * θ ^ q * r ^ k) := by
    rw [hs, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]; field_simp
  rw [h3]
  calc ENNReal.ofReal (c * θ ^ q * r ^ k)
      ≤ ENNReal.ofReal (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal :=
        ENNReal.ofReal_le_ofReal h1
    _ = varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r) :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ = varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r) :=
        varMeasure_eq_varPush _ measurableSet_ball
    _ ≤ _ := measure_mono ball_subset_closedBall

end BV
