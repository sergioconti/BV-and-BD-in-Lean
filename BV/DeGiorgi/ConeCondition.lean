/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.BlowUp

/-!
# The cone condition from density and flatness

If `A` is close in measure to the half-space `{ν(· - x) > 0}` in `B_{2r}(x)` and has positive
density of both `A` and its complement at `y` (at scale `ε r / 2`), then `|ν(y - x)| ≤ ε r`,
`r = ‖y - x‖`.

## Main declarations

* `abs_apply_le_of_density`: the cone condition above.
* `eventually_volume_symmDiff_halfSpace_le`: flatness at small scales of a point of the reduced
  boundary, in the original coordinates.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem abs_apply_le_of_density {A : Set E} (ν : E →L[ℝ] ℝ) (hν : ‖ν‖ ≤ 1) {x y : E} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hxy : x ≠ y) {c : ℝ≥0∞}
    (hA : c * ENNReal.ofReal (ε * ‖y - x‖ / 2) ^ Module.finrank ℝ E ≤
      volume (A ∩ ball y (ε * ‖y - x‖ / 2)))
    (hB : c * ENNReal.ofReal (ε * ‖y - x‖ / 2) ^ Module.finrank ℝ E ≤
      volume (ball y (ε * ‖y - x‖ / 2) \ A))
    (hclose : volume (symmDiff A {z | 0 < ν (z - x)} ∩ ball x (2 * ‖y - x‖)) <
      c * ENNReal.ofReal (ε * ‖y - x‖ / 2) ^ Module.finrank ℝ E) :
    |ν (y - x)| ≤ ε * ‖y - x‖ := by
  set r := ‖y - x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  set ρ := ε * r / 2 with hρ
  have hρr : ρ < r := by rw [hρ]; nlinarith
  have hρ0 : 0 < ρ := by positivity
  have hpos : (0 : ℝ≥0∞) < c * ENNReal.ofReal ρ ^ Module.finrank ℝ E ∨
      c * ENNReal.ofReal ρ ^ Module.finrank ℝ E = 0 := by
    by_cases h : c * ENNReal.ofReal ρ ^ Module.finrank ℝ E = 0
    · exact Or.inr h
    · exact Or.inl (pos_iff_ne_zero.2 h)
  have hsub : ball y ρ ⊆ ball x (2 * r) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
      calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have hνb : ∀ v, |ν v| ≤ ‖v‖ := fun v ↦ by
    calc |ν v| = ‖ν v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ν‖ * ‖v‖ := ν.le_opNorm v
      _ ≤ 1 * ‖v‖ := by gcongr
      _ = ‖v‖ := one_mul _
  by_contra hcon
  push Not at hcon
  rcases lt_or_gt_of_ne (show ν (y - x) ≠ 0 by
      intro h0; rw [h0, abs_zero] at hcon; nlinarith) with hneg | hpos'
  · -- ν(y-x) < -εr: ball y ρ ∩ H = ∅
    have hlt : ν (y - x) < -(ε * r) := by
      rw [abs_of_neg hneg] at hcon; linarith
    have hS : A ∩ ball y ρ ⊆ symmDiff A {z | 0 < ν (z - x)} ∩ ball x (2 * r) := by
      rintro z ⟨hzA, hz⟩
      refine ⟨Or.inl ⟨hzA, ?_⟩, hsub hz⟩
      simp only [mem_ofPred_eq, not_lt]
      have h1 : ν (z - x) = ν (y - x) + ν (z - y) := by
        rw [← map_add, add_comm, sub_add_sub_cancel]
      have h2 := hνb (z - y)
      have h3 : ‖z - y‖ < ρ := by simpa [dist_eq_norm] using hz
      have := (abs_le.1 h2).2
      linarith
    exact absurd (hA.trans ((measure_mono hS))) (not_le.2 hclose)
  · have hgt : ε * r < ν (y - x) := by
      rw [abs_of_pos hpos'] at hcon; linarith
    have hS : ball y ρ \ A ⊆ symmDiff A {z | 0 < ν (z - x)} ∩ ball x (2 * r) := by
      rintro z ⟨hz, hzA⟩
      refine ⟨Or.inr ⟨?_, hzA⟩, hsub hz⟩
      simp only [mem_ofPred_eq]
      have h1 : ν (z - x) = ν (y - x) + ν (z - y) := by
        rw [← map_add, add_comm, sub_add_sub_cancel]
      have h2 := hνb (z - y)
      have h3 : ‖z - y‖ < ρ := by simpa [dist_eq_norm] using hz
      have := (abs_le.1 h2).1
      linarith
    exact absurd (hB.trans ((measure_mono hS))) (not_le.2 hclose)

/-- Flatness of a reduced-boundary point at small scales, in original coordinates. -/
theorem eventually_volume_symmDiff_halfSpace_le {A : Set E} (hA : MeasurableSet A)
    {Ω : TopologicalSpace.Opens E}
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (symmDiff A
        {z | 0 < reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x (z - x)} ∩ ball x (2 * r)) ≤
      ENNReal.ofReal η * ENNReal.ofReal r ^ Module.finrank ℝ E := by
  set ν := reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x with hν
  have hT := blowup_tendsto_halfSpace hA hf hx hp 2
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (symmDiff (blowupSet A x r) {y | 0 < ν y} ∩
      ball (0 : E) 2) ≤ ENNReal.ofReal η :=
    hT.eventually (ge_mem_nhds (by simpa using ENNReal.ofReal_pos.2 hη))
  filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have hpre : volume {y : E | x + r • y ∈ symmDiff A {z | 0 < ν (z - x)} ∩ ball x (2 * r)} =
      volume (symmDiff (blowupSet A x r) {y | 0 < ν y} ∩ ball (0 : E) 2) := by
    congr 1
    ext y
    have hb := mem_ball_dilate_iff x hr0 2 y
    rw [mul_comm r 2] at hb
    simp only [mem_inter_iff, mem_symmDiff, mem_ofPred_eq, blowupSet, add_sub_cancel_left,
      map_smul, smul_eq_mul]
    rw [hb, mul_pos_iff_of_pos_left hr0]
  rw [volume_preimage_dilate x hr0] at hpre
  have hn : (ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹)) ≠ 0 := by
    simp [hr0]
  have hn' : ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol : volume (symmDiff A {z | 0 < ν (z - x)} ∩ ball x (2 * r)) =
      ENNReal.ofReal r ^ Module.finrank ℝ E *
        volume (symmDiff (blowupSet A x r) {y | 0 < ν y} ∩ ball (0 : E) 2) := by
    rw [← hpre, ← mul_assoc, ← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  rw [hvol, mul_comm]
  exact mul_le_mul_left hr _

end BV
