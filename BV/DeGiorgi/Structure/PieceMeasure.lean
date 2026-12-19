/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Structure.PieceSetup
import BV.GMT.CoveringComparison
import BV.GMT.HausdorffDensity

/-!
# Comparison of a measure with `μH[k]` on a cone piece

Let `μ` be a finite Borel measure with `r^{-k} μ(B_r(x)) → Θ` at every point of a compact cone piece
`T` (`k = n - 1`). Then `μ T` and `(Θ/2^k) μH[k] T` agree up to the factor `(1-θ²)^{∓k/2}`.

## Main declarations

* `piece_measure_bounds`: the comparison above (`piece_measure_bounds_borel` for Borel `T`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace BV

section Density

variable {μ : Measure E} [IsFiniteMeasure μ] {x : E} {k : ℕ} {Θ : ℝ}

/-- The density statement for open balls implies it for closed balls. -/
theorem tendsto_closedBall_density
    (h : Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹ * (μ (ball x r)).toReal) (𝓝[>] 0) (𝓝 Θ)) :
    Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹ * (μ (closedBall x r)).toReal) (𝓝[>] 0) (𝓝 Θ) := by
  have hle : ∀ r : ℝ, 0 < r → (r ^ k)⁻¹ * (μ (ball x r)).toReal ≤
      (r ^ k)⁻¹ * (μ (closedBall x r)).toReal := fun r hr ↦
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono ball_subset_closedBall)) (by positivity)
  have hle2 : ∀ η r : ℝ, 0 < η → 0 < r → (r ^ k)⁻¹ * (μ (closedBall x r)).toReal ≤
      (1 + η) ^ k * ((((r * (1 + η)) ^ k)⁻¹) * (μ (ball x (r * (1 + η)))).toReal) := by
    intro η r hη hr
    have hsub : closedBall x r ⊆ ball x (r * (1 + η)) :=
      closedBall_subset_ball (by nlinarith)
    have h1 : (μ (closedBall x r)).toReal ≤ (μ (ball x (r * (1 + η)))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have e : (r ^ k)⁻¹ = (1 + η) ^ k * ((r * (1 + η)) ^ k)⁻¹ := by
      have h1 : (1 + η) ^ k ≠ 0 := by positivity
      have h2 : r ^ k ≠ 0 := by positivity
      field_simp
      rw [mul_pow]; ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [h.eventually (lt_mem_nhds ha), self_mem_nhdsWithin] with r hr hr0
    exact hr.trans_le (hle r hr0)
  · set c' := (Θ + b) / 2 with hc'
    have hc1 : Θ < c' := by rw [hc']; linarith
    have hc2 : c' < b := by rw [hc']; linarith
    have hcont : ContinuousAt (fun η : ℝ ↦ (1 + η) ^ k * c') 0 := by fun_prop
    have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, (1 + η) ^ k * c' < b := by
      refine (hcont.eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      simpa using hc2
    obtain ⟨η, hη1, hη2⟩ := (hev.and self_mem_nhdsWithin).exists
    have hη : 0 < η := hη2
    have hmap : Tendsto (fun r : ℝ ↦ r * (1 + η)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ ↦ r * (1 + η)) (𝓝 0) (𝓝 (0 * (1 + η))) :=
          ((continuous_id.mul continuous_const).tendsto 0)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 0 < r := hr
        exact show 0 < r * (1 + η) from mul_pos hr' (by linarith)
    filter_upwards [hmap.eventually (h.eventually (gt_mem_nhds hc1)), self_mem_nhdsWithin]
      with r hr hr0
    calc _ ≤ _ := hle2 η r hη hr0
      _ ≤ (1 + η) ^ k * c' := mul_le_mul_of_nonneg_left hr.le (by positivity)
      _ < b := hη1

theorem eventually_lt_closedBall (hΘ : 0 < Θ)
    (h : Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹ * (μ (closedBall x r)).toReal) (𝓝[>] 0) (𝓝 Θ))
    {q : ℝ} (hq : q < 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, q * Θ * r ^ k ≤ (μ (closedBall x r)).toReal := by
  filter_upwards [h.eventually (lt_mem_nhds (show q * Θ < Θ by nlinarith)),
    self_mem_nhdsWithin] with r hr hr0
  have : 0 < r ^ k := pow_pos hr0 k
  rw [← div_eq_inv_mul, lt_div_iff₀ this] at hr
  exact hr.le

theorem eventually_closedBall_lt (h : Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹ * (μ (closedBall x r)).toReal)
    (𝓝[>] 0) (𝓝 Θ)) {q : ℝ} (hq : Θ < q) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (μ (closedBall x r)).toReal ≤ q * r ^ k := by
  filter_upwards [h.eventually (gt_mem_nhds hq), self_mem_nhdsWithin] with r hr hr0
  have : 0 < r ^ k := pow_pos hr0 k
  rw [← div_eq_inv_mul, div_lt_iff₀ this] at hr
  exact hr.le

/-- Lebesgue density of `S` combined with the density of `μ` gives a lower bound for
`μ(S ∩ B̄_r)`. -/
theorem eventually_le_measure_inter (hΘ : 0 < Θ)
    (hd : Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹ * (μ (closedBall x r)).toReal) (𝓝[>] 0) (𝓝 Θ))
    {S : Set E}
    (hr : Tendsto (fun r : ℝ ↦ μ (S ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1))
    {q : ℝ} (hq0 : 0 < q) (hq : q < 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (q * Θ * r ^ k) ≤ μ (S ∩ closedBall x r) := by
  set a := Real.sqrt q with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hq0
  have ha1 : a < 1 := by
    rw [ha]
    calc Real.sqrt q < Real.sqrt 1 := Real.sqrt_lt_sqrt hq0.le hq
      _ = 1 := Real.sqrt_one
  have haa : a * a = q := Real.mul_self_sqrt hq0.le
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal a < μ (S ∩ closedBall x r) / μ (closedBall x r) :=
    hr.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.2 ha1))
  filter_upwards [h1, eventually_lt_closedBall hΘ hd ha1, self_mem_nhdsWithin] with r hr1 hr2 hr0
  have hr0 : 0 < r := hr0
  have hpos : 0 < a * Θ * r ^ k := by positivity
  have hB0 : μ (closedBall x r) ≠ 0 := by
    intro h0
    rw [h0] at hr2
    simp at hr2
    linarith
  have hBt : μ (closedBall x r) ≠ ∞ := measure_ne_top _ _
  have hA : μ (S ∩ closedBall x r) =
      μ (S ∩ closedBall x r) / μ (closedBall x r) * μ (closedBall x r) :=
    (ENNReal.div_mul_cancel hB0 hBt).symm
  rw [hA]
  calc ENNReal.ofReal (q * Θ * r ^ k) = ENNReal.ofReal a * ENNReal.ofReal (a * Θ * r ^ k) := by
        rw [← ENNReal.ofReal_mul ha0.le]; congr 1; rw [← haa]; ring
    _ ≤ _ := by
        gcongr
        calc ENNReal.ofReal (a * Θ * r ^ k) ≤ ENNReal.ofReal (μ (closedBall x r)).toReal :=
              ENNReal.ofReal_le_ofReal hr2
          _ = _ := ENNReal.ofReal_toReal hBt

end Density

section Piece

/-- A Haar measure on the hyperplane `ker ν₀`. -/
def hyperHaar (ν₀ : E →L[ℝ] ℝ) : Measure (hyper ν₀) := Measure.addHaar

instance (ν₀ : E →L[ℝ] ℝ) : (hyperHaar ν₀).IsAddHaarMeasure := by
  unfold hyperHaar; infer_instance

theorem hyperHaar_ball_pos (ν₀ : E →L[ℝ] ℝ) : 0 < hyperHaar ν₀ (ball 0 1) :=
  measure_ball_pos _ _ one_pos

theorem hyperHaar_ball_lt_top (ν₀ : E →L[ℝ] ℝ) : hyperHaar ν₀ (ball 0 1) < ∞ :=
  measure_ball_lt_top

theorem inv_hyperHaar_mul_ball (ν₀ : E →L[ℝ] ℝ) :
    (hyperHaar ν₀ (ball 0 1))⁻¹ * hyperHaar ν₀ (ball 0 1) = 1 :=
  ENNReal.inv_mul_cancel (hyperHaar_ball_pos ν₀).ne' (hyperHaar_ball_lt_top ν₀).ne

theorem hyperHaar_closedBall {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {k : ℕ}
    (hk : Module.finrank ℝ E - 1 = k) (y : hyper ν₀) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    hyperHaar ν₀ (closedBall y ρ) = ENNReal.ofReal (ρ ^ k) * hyperHaar ν₀ (ball 0 1) := by
  rw [Measure.addHaar_closedBall _ y hρ, finrank_hyper ν₀ hν, hk]

/-- The push-forward of `μ.restrict T` under the projection. -/
def pushT (ν₀ : E →L[ℝ] ℝ) (μ : Measure E) (T : Set E) : Measure (hyper ν₀) :=
  Measure.map (hyperProj ν₀) (μ.restrict T)

theorem pushT_apply (ν₀ : E →L[ℝ] ℝ) (μ : Measure E) {T : Set E} {A : Set (hyper ν₀)}
    (hA : MeasurableSet A) : pushT ν₀ μ T A = μ (hyperProj ν₀ ⁻¹' A ∩ T) := by
  unfold pushT
  rw [Measure.map_apply (hyperProj ν₀).continuous.measurable hA,
    Measure.restrict_apply ((hyperProj ν₀).continuous.measurable hA)]

instance (ν₀ : E →L[ℝ] ℝ) (μ : Measure E) [IsFiniteMeasure μ] (T : Set E) :
    IsFiniteMeasure (pushT ν₀ μ T) := by
  unfold pushT; infer_instance

theorem pushT_image (ν₀ : E →L[ℝ] ℝ) (μ : Measure E) {T : Set E} (_hT : MeasurableSet T)
    (hPT : MeasurableSet (hyperProj ν₀ '' T)) : pushT ν₀ μ T (hyperProj ν₀ '' T) = μ T := by
  rw [pushT_apply ν₀ μ hPT]
  congr 1
  exact inter_eq_right.2 (subset_preimage_image _ _)

theorem tendsto_mul_nhdsGT {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ρ : ℝ ↦ s * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun ρ : ℝ ↦ s * ρ) (𝓝 0) (𝓝 (s * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact mul_pos hs (show 0 < ρ from hρ)

theorem measurableSet_hyperProj_image {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {θ : ℝ} (hθ : θ < 1)
    {T : Set E} (hTm : MeasurableSet T) (hcone : ConeProp ν₀ θ T) :
    MeasurableSet (hyperProj ν₀ '' T) :=
  hTm.image_of_continuousOn_injOn (hyperProj ν₀).continuous.continuousOn
    (injOn_hyperProj hν hθ hcone)

theorem hyperHaar_hyperProj_image_lt_top {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {T : Set E}
    (hTb : Bornology.IsBounded T) : hyperHaar ν₀ (hyperProj ν₀ '' T) < ∞ :=
  ((lipschitzWith_hyperProj ν₀ hν).isBounded_image hTb).measure_lt_top

theorem piece_upper {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (μ : Measure E) [IsFiniteMeasure μ] {Θ : ℝ} (hΘ : 0 < Θ) {k : ℕ}
    (hk : Module.finrank ℝ E - 1 = k) {T : Set E} (hTm : MeasurableSet T)
    (hcone : ConeProp ν₀ θ T)
    (hdens : ∀ x ∈ T, Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹ * (μ (ball x r)).toReal)
      (𝓝[>] 0) (𝓝 Θ)) :
    μ T ≤ ENNReal.ofReal (((Real.sqrt (1 - θ ^ 2))⁻¹) ^ k * Θ) *
      (hyperHaar ν₀ (ball 0 1))⁻¹ * hyperHaar ν₀ (hyperProj ν₀ '' T) := by
  set P := hyperProj ν₀ with hP
  set s : ℝ := (Real.sqrt (1 - θ ^ 2))⁻¹ with hs
  have hsq : 0 < Real.sqrt (1 - θ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hs0 : 0 < s := inv_pos.2 hsq
  have hPTm : MeasurableSet (P '' T) := measurableSet_hyperProj_image hν hθ hTm hcone
  set M := (hyperHaar ν₀ (ball 0 1))⁻¹ with hM
  have key : ∀ η : ℝ, 0 < η → μ T ≤ ENNReal.ofReal (1 + η) *
      (ENNReal.ofReal (s ^ k * Θ) * M * hyperHaar ν₀ (P '' T)) := by
    intro η hη
    set c : ℝ≥0∞ := ENNReal.ofReal ((1 + η) * s ^ k * Θ) * M with hc
    have hc' : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.2 (hyperHaar_ball_pos ν₀).ne')
    have hDC := measure_le_mul_of_frequently_le (pushT ν₀ μ T) (hyperHaar ν₀) (P '' T) c hc' ?_
    · rw [pushT_image ν₀ μ hTm hPTm] at hDC
      refine hDC.trans (le_of_eq ?_)
      have e1 : ENNReal.ofReal ((1 + η) * s ^ k * Θ) =
          ENNReal.ofReal (1 + η) * ENNReal.ofReal (s ^ k * Θ) := by
        rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
      rw [hc, e1]
      ring
    · rintro _ ⟨x, hx, rfl⟩
      have hd := tendsto_closedBall_density (hdens x hx)
      have hev := eventually_closedBall_lt hd (show Θ < (1 + η) * Θ by nlinarith)
      have hev2 := (tendsto_mul_nhdsGT hs0).eventually hev
      refine (Eventually.frequently ?_)
      filter_upwards [hev2, self_mem_nhdsWithin] with ρ hρ hρ0
      have hρ0 : 0 < ρ := hρ0
      rw [pushT_apply ν₀ μ measurableSet_closedBall, hyperHaar_closedBall hν hk _ hρ0.le]
      have hsub : P ⁻¹' closedBall (P x) ρ ∩ T ⊆ closedBall x (s * ρ) := by
        rintro z ⟨hz1, hz2⟩
        have h1 : ‖P z - P x‖ ≤ ρ := by
          simpa [dist_eq_norm] using (mem_closedBall.1 hz1)
        have h2 := sqrt_mul_norm_le_norm_hyperProj hν hθ hcone hx hz2
        rw [mem_closedBall, dist_eq_norm]
        have h3 : Real.sqrt (1 - θ ^ 2) * ‖z - x‖ ≤ ρ := h2.trans (by simpa using h1)
        calc ‖z - x‖ = s * (Real.sqrt (1 - θ ^ 2) * ‖z - x‖) := by
              rw [hs]; field_simp
          _ ≤ s * ρ := mul_le_mul_of_nonneg_left h3 hs0.le
      calc μ (P ⁻¹' closedBall (P x) ρ ∩ T) ≤ μ (closedBall x (s * ρ)) := measure_mono hsub
        _ = ENNReal.ofReal (μ (closedBall x (s * ρ))).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal ((1 + η) * Θ * (s * ρ) ^ k) := ENNReal.ofReal_le_ofReal hρ
        _ = c * (ENNReal.ofReal (ρ ^ k) * hyperHaar ν₀ (ball 0 1)) := by
            have e2 : ENNReal.ofReal ((1 + η) * Θ * (s * ρ) ^ k) =
                ENNReal.ofReal ((1 + η) * s ^ k * Θ) * ENNReal.ofReal (ρ ^ k) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [mul_pow]; ring
            have hMH : M * hyperHaar ν₀ (ball 0 1) = 1 := inv_hyperHaar_mul_ball ν₀
            rw [e2, hc]
            calc _ = ENNReal.ofReal ((1 + η) * s ^ k * Θ) * ENNReal.ofReal (ρ ^ k) *
                  (M * hyperHaar ν₀ (ball 0 1)) := by rw [hMH, mul_one]
              _ = _ := by ring
  -- let `η → 0`
  set B : ℝ≥0∞ := ENNReal.ofReal (s ^ k * Θ) * M * hyperHaar ν₀ (P '' T) with hB
  have hBlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η) * B) (𝓝[>] 0) (𝓝 (1 * B)) := by
    have h1 : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η)) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (1 + η)) (𝓝 0) (𝓝 (ENNReal.ofReal (1 + 0))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((continuous_const.add continuous_id).tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
  rw [one_mul] at hBlim
  refine ge_of_tendsto hBlim ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact key η hη

theorem piece_lower {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (μ : Measure E) [IsFiniteMeasure μ] {Θ : ℝ} (hΘ : 0 < Θ) {k : ℕ}
    (hk : Module.finrank ℝ E - 1 = k) {T : Set E} (hTm : MeasurableSet T)
    (hcone : ConeProp ν₀ θ T)
    (hdens : ∀ x ∈ T, Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹ * (μ (ball x r)).toReal)
      (𝓝[>] 0) (𝓝 Θ)) (hfin : μH[(k : ℝ)] T ≠ ∞) :
    ENNReal.ofReal Θ * (hyperHaar ν₀ (ball 0 1))⁻¹ * hyperHaar ν₀ (hyperProj ν₀ '' T) ≤ μ T := by
  set P := hyperProj ν₀ with hP
  have hPTm : MeasurableSet (P '' T) := measurableSet_hyperProj_image hν hθ hTm hcone
  set M := (hyperHaar ν₀ (ball 0 1))⁻¹ with hM
  have hM0 : M ≠ 0 := ENNReal.inv_ne_zero.2 (hyperHaar_ball_lt_top ν₀).ne
  have hMt : M ≠ ∞ := ENNReal.inv_ne_top.2 (hyperHaar_ball_pos ν₀).ne'
  have hkV : Module.finrank ℝ (hyper ν₀) = k := (finrank_hyper ν₀ hν).trans hk
  -- the bad set
  set Z : Set E := {x | x ∈ T ∧ ¬ Tendsto (fun r : ℝ ↦ μ (T ∩ closedBall x r) / μ (closedBall x r))
    (𝓝[>] 0) (𝓝 1)} with hZ
  have hZT : Z ⊆ T := fun x hx ↦ hx.1
  have hZ0 : μ Z = 0 := by
    have h := Besicovitch.ae_tendsto_measure_inter_div μ T
    rw [ae_restrict_iff' hTm] at h
    have := (ae_iff.1 h)
    simpa [hZ, not_imp] using this
  have hHZ : μH[(k : ℝ)] Z = 0 := by
    have hfinZ : IsFiniteMeasure (μH[(k : ℝ)].restrict Z) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hZT) hfin.lt_top⟩
    have htpos : ENNReal.ofReal (Θ / 2 ^ (k + 1)) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hmain := HausdorffDensity.hausdorffMeasure_mul_le_of_density μ k Z inferInstance
      (ENNReal.ofReal (Θ / 2 ^ (k + 1))) ENNReal.ofReal_ne_top ?_
    · rw [hZ0, nonpos_iff_eq_zero, mul_eq_zero] at hmain
      exact hmain.resolve_left htpos
    · intro x hx
      have hd := tendsto_closedBall_density (hdens x (hZT hx))
      refine Eventually.frequently ?_
      filter_upwards [eventually_lt_closedBall hΘ hd (show (1 / 2 : ℝ) < 1 by norm_num),
        self_mem_nhdsWithin] with r hr hr0
      have hr0 : 0 < r := hr0
      calc ENNReal.ofReal (Θ / 2 ^ (k + 1)) * ENNReal.ofReal (2 * r) ^ k
          = ENNReal.ofReal (Θ / 2 ^ (k + 1) * (2 * r) ^ k) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (1 / 2 * Θ * r ^ k) := by
            congr 1; rw [mul_pow, pow_succ]; field_simp
        _ ≤ ENNReal.ofReal (μ (closedBall x r)).toReal := ENNReal.ofReal_le_ofReal hr
        _ = _ := ENNReal.ofReal_toReal (measure_ne_top _ _)
  -- the projection of the bad set is null
  have hVZ : hyperHaar ν₀ (P '' Z) = 0 := by
    have h1 := (lipschitzWith_hyperProj ν₀ hν).hausdorffMeasure_image_le (d := (k : ℝ))
      (Nat.cast_nonneg k) Z
    rw [hHZ, mul_zero, nonpos_iff_eq_zero] at h1
    have h2 := hausdorffMeasure_apply_eq (hyperHaar ν₀) (P '' Z)
    rw [hkV, h1] at h2
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (pow_ne_zero _ (by norm_num))
      · exact absurd h4 hM0
    · exact h3
  have hVT : hyperHaar ν₀ (P '' T) ≤ hyperHaar ν₀ (P '' (T \ Z)) := by
    calc hyperHaar ν₀ (P '' T) ≤ hyperHaar ν₀ (P '' (T \ Z) ∪ P '' Z) := by
          refine measure_mono ?_
          rw [← image_union]
          exact image_mono (fun x hx ↦ by by_cases h : x ∈ Z <;> simp [hx, h])
      _ ≤ hyperHaar ν₀ (P '' (T \ Z)) + hyperHaar ν₀ (P '' Z) := measure_union_le _ _
      _ = _ := by rw [hVZ, add_zero]
  -- density comparison
  have key : ∀ η : ℝ, 0 < η → η < 1 →
      ENNReal.ofReal ((1 - η) * Θ) * M * hyperHaar ν₀ (P '' T) ≤ μ T := by
    intro η hη0 hη1
    set c : ℝ≥0∞ := ENNReal.ofReal ((1 - η) * Θ) * M with hc
    have hc0 : c ≠ 0 :=
      mul_ne_zero (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; nlinarith) hM0
    have hct : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMt
    have hDC :=
      mul_measure_le_of_frequently_le (pushT ν₀ μ T) (hyperHaar ν₀) (P '' (T \ Z)) c hc0 hct ?_
    · calc c * hyperHaar ν₀ (P '' T) ≤ c * hyperHaar ν₀ (P '' (T \ Z)) := by gcongr
        _ ≤ pushT ν₀ μ T (P '' (T \ Z)) := hDC
        _ ≤ pushT ν₀ μ T (P '' T) := measure_mono (image_mono Set.sdiff_subset)
        _ = μ T := pushT_image ν₀ μ hTm hPTm
    · rintro _ ⟨x, hx, rfl⟩
      have hxT : x ∈ T := hx.1
      have hxZ :
          Tendsto (fun r : ℝ ↦ μ (T ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
        by_contra hcon
        exact hx.2 ⟨hxT, hcon⟩
      have hd := tendsto_closedBall_density (hdens x hxT)
      refine Eventually.frequently ?_
      filter_upwards
        [eventually_le_measure_inter hΘ hd hxZ (q := 1 - η) (by linarith) (by linarith),
          self_mem_nhdsWithin] with ρ hρ hρ0
      have hρ0 : 0 < ρ := hρ0
      rw [pushT_apply ν₀ μ measurableSet_closedBall, hyperHaar_closedBall hν hk _ hρ0.le]
      have hsub : T ∩ closedBall x ρ ⊆ P ⁻¹' closedBall (P x) ρ ∩ T := by
        rintro z ⟨hz1, hz2⟩
        refine ⟨?_, hz1⟩
        have h1 : ‖z - x‖ ≤ ρ := by simpa [dist_eq_norm] using hz2
        rw [mem_preimage, mem_closedBall, dist_eq_norm, ← map_sub]
        exact (norm_hyperProj_le ν₀ hν _).trans h1
      have hMH : M * hyperHaar ν₀ (ball 0 1) = 1 := inv_hyperHaar_mul_ball ν₀
      calc c * (ENNReal.ofReal (ρ ^ k) * hyperHaar ν₀ (ball 0 1))
          = ENNReal.ofReal ((1 - η) * Θ) * ENNReal.ofReal (ρ ^ k) *
              (M * hyperHaar ν₀ (ball 0 1)) := by rw [hc]; ring
        _ = ENNReal.ofReal ((1 - η) * Θ * ρ ^ k) := by
            rw [hMH, mul_one, ← ENNReal.ofReal_mul (by nlinarith)]
        _ ≤ μ (T ∩ closedBall x ρ) := hρ
        _ ≤ _ := measure_mono hsub
  -- let `η → 0`
  have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((1 - η) * Θ) * (M * hyperHaar ν₀ (P '' T)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal Θ * (M * hyperHaar ν₀ (P '' T)))) := by
    have h1 :
        Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((1 - η) * Θ)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal Θ)) := by
      have : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((1 - η) * Θ)) (𝓝 0)
          (𝓝 (ENNReal.ofReal ((1 - 0) * Θ))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((continuous_const.sub continuous_id).mul continuous_const).tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact ENNReal.Tendsto.mul_const h1 (Or.inl (by simpa using hΘ))
  rw [← mul_assoc] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with η hη
  rw [← mul_assoc]
  exact key η hη.1 hη.2

end Piece

/-- Borel bounded version of `piece_measure_bounds`. -/
theorem piece_measure_bounds_borel {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 1)
    (μ : Measure E) [IsFiniteMeasure μ] {Θ : ℝ} (hΘ : 0 < Θ) {T : Set E}
    (hTm : MeasurableSet T) (hTb : Bornology.IsBounded T) (hcone : ConeProp ν₀ θ T)
    (hdens : ∀ x ∈ T, Tendsto (fun r : ℝ ↦ (r ^ (Module.finrank ℝ E - 1))⁻¹ * (μ (ball x r)).toReal)
      (𝓝[>] 0) (𝓝 Θ)) :
    ENNReal.ofReal (Real.sqrt (1 - θ ^ 2)) ^ (Module.finrank ℝ E - 1) *
        (ENNReal.ofReal Θ / 2 ^ (Module.finrank ℝ E - 1) *
          μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] T) ≤ μ T ∧
      μ T ≤ ENNReal.ofReal (Real.sqrt (1 - θ ^ 2))⁻¹ ^ (Module.finrank ℝ E - 1) *
        (ENNReal.ofReal Θ / 2 ^ (Module.finrank ℝ E - 1) *
          μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] T) := by
  have hn : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : ν₀ = 0 := Subsingleton.elim _ _
    rw [this, norm_zero] at hν
    exact zero_ne_one hν
  set k := Module.finrank ℝ E - 1 with hk
  set P := hyperProj ν₀ with hP
  have hsq : 0 < Real.sqrt (1 - θ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set s : ℝ := (Real.sqrt (1 - θ ^ 2))⁻¹ with hs
  set M := (hyperHaar ν₀ (ball 0 1))⁻¹ with hM
  set X := hyperHaar ν₀ (P '' T) with hX
  have hXfin : X < ∞ := hyperHaar_hyperProj_image_lt_top hν hTb
  have hkV : Module.finrank ℝ (hyper ν₀) = k := finrank_hyper ν₀ hν
  have hnorm : μH[(k : ℝ)] (P '' T) = 2 ^ k * M * X := by
    have := hausdorffMeasure_apply_eq (hyperHaar ν₀) (P '' T)
    rwa [hkV] at this
  obtain ⟨hb1, hb2⟩ := hausdorff_piece_bounds hν hθ0 hθ hcone
  have hb2' : μH[(k : ℝ)] T ≤ ENNReal.ofReal s ^ k * (2 ^ k * M * X) := by
    rw [← hnorm]; exact hb2
  have hM0 : M ≠ ∞ := ENNReal.inv_ne_top.2 (hyperHaar_ball_pos ν₀).ne'
  have hfin : μH[(k : ℝ)] T ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ hb2'
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hM0)
        hXfin.ne)
  have h2k0 : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2kt : (2 : ℝ≥0∞) ^ k ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have e1 : ENNReal.ofReal Θ / 2 ^ k * (2 ^ k * M * X) = ENNReal.ofReal Θ * M * X := by
    rw [mul_assoc (2 ^ k), ← mul_assoc, ENNReal.div_mul_cancel h2k0 h2kt]; ring
  have e2 : ENNReal.ofReal (Real.sqrt (1 - θ ^ 2)) ^ k * ENNReal.ofReal s ^ k = 1 := by
    rw [← mul_pow, ← ENNReal.ofReal_mul hsq.le, hs, mul_inv_cancel₀ hsq.ne', ENNReal.ofReal_one,
      one_pow]
  constructor
  · have hlow := piece_lower hν hθ0 hθ μ hΘ rfl hTm hcone hdens hfin
    calc ENNReal.ofReal (Real.sqrt (1 - θ ^ 2)) ^ k * (ENNReal.ofReal Θ / 2 ^ k * μH[(k : ℝ)] T)
        ≤ ENNReal.ofReal (Real.sqrt (1 - θ ^ 2)) ^ k *
            (ENNReal.ofReal Θ / 2 ^ k * (ENNReal.ofReal s ^ k * (2 ^ k * M * X))) := by gcongr
      _ = (ENNReal.ofReal (Real.sqrt (1 - θ ^ 2)) ^ k * ENNReal.ofReal s ^ k) *
            (ENNReal.ofReal Θ / 2 ^ k * (2 ^ k * M * X)) := by ring
      _ = ENNReal.ofReal Θ * M * X := by rw [e2, one_mul, e1]
      _ ≤ μ T := hlow
  · have hup := piece_upper hν hθ0 hθ μ hΘ rfl hTm hcone hdens
    calc μ T ≤ ENNReal.ofReal (s ^ k * Θ) * M * X := hup
      _ = ENNReal.ofReal s ^ k * (ENNReal.ofReal Θ / 2 ^ k * (2 ^ k * M * X)) := by
          rw [e1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]; ring
      _ ≤ ENNReal.ofReal s ^ k * (ENNReal.ofReal Θ / 2 ^ k * μH[(k : ℝ)] T) := by
          rw [← hnorm]; gcongr

theorem piece_measure_bounds {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (μ : Measure E) [IsFiniteMeasure μ] {Θ : ℝ} (hΘ : 0 < Θ) {T : Set E} (hTc : IsCompact T)
    (hcone : ConeProp ν₀ θ T)
    (hdens : ∀ x ∈ T, Tendsto (fun r : ℝ ↦ (r ^ (Module.finrank ℝ E - 1))⁻¹ * (μ (ball x r)).toReal)
      (𝓝[>] 0) (𝓝 Θ)) :
    ENNReal.ofReal (Real.sqrt (1 - θ ^ 2)) ^ (Module.finrank ℝ E - 1) *
        (ENNReal.ofReal Θ / 2 ^ (Module.finrank ℝ E - 1) *
          μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] T) ≤ μ T ∧
      μ T ≤ ENNReal.ofReal (Real.sqrt (1 - θ ^ 2))⁻¹ ^ (Module.finrank ℝ E - 1) *
        (ENNReal.ofReal Θ / 2 ^ (Module.finrank ℝ E - 1) *
          μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] T) :=
  piece_measure_bounds_borel hν hθ0 hθ μ hΘ hTc.isClosed.measurableSet hTc.isBounded hcone hdens

end BV
