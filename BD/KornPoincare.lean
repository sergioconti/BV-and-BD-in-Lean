/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.KornPoincare.Rigid

/-!
# The Korn–Poincaré inequality on balls

For `u ∈ BD(B_t(z))` there is an infinitesimal rigid motion `ρ` with
`∫_{B_t(z)} |u - ρ| dx ≤ C t |Eu|(B_t(z))`, where `C` depends only on `n`.

The proof is direct, without compactness and without Korn's inequality in `L^p`:
`KornPoincare/Chord.lean` bounds `∬ |(u(x) - u(y))·(x - y)|` by `C t² |B_t| |Eu|(B_t)`, and
`KornPoincare/Rigid.lean` finds the rigid motion from this bound on the unit ball. This file does
the scaling.

## Main declarations

* `korn_poincare`
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ}

/-- Change of variables from the unit ball to `B_t(z)`. -/
theorem lintegral_unitBall_comp {g : E n → ℝ≥0∞} (hg : Measurable g) (z : E n) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ x in ball 0 1, g (z + t • x) = (ENNReal.ofReal t ^ n)⁻¹ * ∫⁻ y in ball z t, g y := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  have h := lintegral_comp_add_smul (hg.indicator (measurableSet_ball (x := z) (ε := t))) z ht
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow ht.le] at h
  rw [← h]
  refine lintegral_congr fun x ↦ ?_
  have hiff : z + t • x ∈ ball z t ↔ x ∈ ball (0 : E n) 1 := by
    rw [mem_ball_iff_norm, mem_ball_zero_iff, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    exact mul_lt_iff_lt_one_right ht
  by_cases hx : x ∈ ball (0 : E n) 1
  · rw [indicator_of_mem hx, indicator_of_mem (hiff.2 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h ↦ hx (hiff.1 h)]

theorem IsRigid.comp_rescale {ρ : E n → E n} (h : IsRigid ρ) (z : E n) (t : ℝ) :
    IsRigid fun y ↦ ρ (t⁻¹ • (y - z)) := by
  obtain ⟨A, b, hA, hρ⟩ := h
  refine ⟨t⁻¹ • A, WithLp.toLp 2 fun i ↦ b i - ∑ j, t⁻¹ * A i j * z j, ?_, fun x i ↦ ?_⟩
  · rw [Matrix.transpose_smul, hA, smul_neg]
  · rw [hρ]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.smul_apply]
    have : ∑ j, A i j * (t⁻¹ * (x j - z j)) =
        ∑ j, t⁻¹ * A i j * x j - ∑ j, t⁻¹ * A i j * z j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this]; ring

theorem lintegral_unitBall_comp₂ {F : E n → E n → ℝ≥0∞}
    (hF : Measurable fun p : E n × E n ↦ F p.1 p.2) (z : E n) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in ball 0 1, ∫⁻ y in ball 0 1, F (z + t • x) (z + t • y) =
      (ENNReal.ofReal t ^ n)⁻¹ * ((ENNReal.ofReal t ^ n)⁻¹ *
        ∫⁻ x in ball z t, ∫⁻ y in ball z t, F x y) := by
  have hP : (ENNReal.ofReal t ^ n)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (pow_ne_zero _ (ENNReal.ofReal_pos.2 ht).ne')
  have h1 : ∀ x : E n, ∫⁻ y in ball 0 1, F x (z + t • y) =
      (ENNReal.ofReal t ^ n)⁻¹ * ∫⁻ y in ball z t, F x y := fun x ↦
    lintegral_unitBall_comp (hF.comp (measurable_const.prodMk measurable_id)) z ht
  have h2 := lintegral_unitBall_comp (g := fun x ↦ ∫⁻ y in ball z t, F x y)
    hF.lintegral_prod_right' z ht
  rw [← h2, ← lintegral_const_mul' _ _ hP]
  exact lintegral_congr fun x ↦ h1 _

theorem enorm_chord_rescale (u : E n → E n) (z : E n) {t : ℝ} (ht : 0 < t) (x y : E n) :
    ‖chord (fun x ↦ u (z + t • x)) x y‖ₑ =
      (ENNReal.ofReal t)⁻¹ * ‖chord u (z + t • x) (z + t • y)‖ₑ := by
  have e1 : chord (fun x ↦ u (z + t • x)) x y = t⁻¹ * chord u (z + t • x) (z + t • y) := by
    rw [chord, chord, add_sub_add_left_eq_sub, ← smul_sub, real_inner_smul_right,
      inv_mul_cancel_left₀ ht.ne']
  rw [e1, eNorm_mul, ← ofReal_norm (t⁻¹), Real.norm_of_nonneg (inv_nonneg.2 ht.le),
    ENNReal.ofReal_inv_of_pos ht]

/-- Scaling of the double integral of the chords. -/
theorem chordInt_rescale {u : E n → E n} (hu : Measurable u) (z : E n) {t : ℝ} (ht : 0 < t) :
    chordInt (fun x ↦ u (z + t • x)) = (ENNReal.ofReal t)⁻¹ * ((ENNReal.ofReal t ^ n)⁻¹ *
      ((ENNReal.ofReal t ^ n)⁻¹ * ∫⁻ x in ball z t, ∫⁻ y in ball z t, ‖chord u x y‖ₑ)) := by
  have hT : (ENNReal.ofReal t)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ht).ne'
  rw [← lintegral_unitBall_comp₂ (F := fun x y ↦ ‖chord u x y‖ₑ) (measurable_chord hu).eNorm z ht,
    ← lintegral_const_mul' _ _ hT, chordInt]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ hT]
  exact lintegral_congr fun y ↦ enorm_chord_rescale u z ht x y

/-- **Korn–Poincaré inequality on balls**: there is an infinitesimal rigid motion `ρ` with
`∫_{B_t(z)} |u - ρ| dx ≤ C t |Eu|(B_t(z))`. -/
theorem korn_poincare (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ (z : E n) (t : ℝ), 0 < t → ∀ u : E n → E n, InBD (ball z t) u →
      ∃ ρ : E n → E n, IsRigid ρ ∧
        ∫⁻ y in ball z t, ‖u y - ρ y‖ₑ ≤
          C * ENNReal.ofReal t * strainMeasure (ball z t) u univ := by
  obtain ⟨C, hC, hmain⟩ := exists_isRigid_of_chord hn
  set W := volume (ball (0 : E n) 1) with hW
  have hWt : W ≠ ⊤ := measure_ball_lt_top.ne
  have hCt : C * 4 * 2 ^ n * W ≠ ⊤ := by finiteness
  refine ⟨(C * 4 * 2 ^ n * W).toNNReal, fun z t ht u hu ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hCt]
  obtain ⟨σ, hσ⟩ := hu.inBDloc.exists_density isOpen_ball
  set m := strainMeasure (ball z t) u with hm
  have hchord := hσ.lintegral_chord_le ht hu.1
  -- a measurable representative
  set v := hu.1.aestronglyMeasurable.mk u with hv
  have hvm : Measurable v := hu.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : u =ᵐ[volume.restrict (ball z t)] v := hu.1.aestronglyMeasurable.ae_eq_mk
  have hchordv : ∫⁻ x in ball z t, ∫⁻ y in ball z t, ‖chord v x y‖ₑ =
      ∫⁻ x in ball z t, ∫⁻ y in ball z t, ‖chord u x y‖ₑ := by
    refine lintegral_congr_ae (hae.mono fun x hx ↦ lintegral_congr_ae (hae.mono fun y hy ↦ ?_))
    simp only [chord, hx, hy]
  obtain ⟨ρ, hρ, hb⟩ := hmain (fun x ↦ v (z + t • x)) (hvm.comp (by fun_prop))
  refine ⟨_, hρ.comp_rescale z t, ?_⟩
  set T := ENNReal.ofReal t with hT
  have hT0 : T ≠ 0 := by simpa [hT] using ht
  have hTt : T ≠ ⊤ := ENNReal.ofReal_ne_top
  have hP0 : T ^ n ≠ 0 := pow_ne_zero _ hT0
  have hPt : T ^ n ≠ ⊤ := ENNReal.pow_ne_top hTt
  have hρm : Measurable fun y ↦ ρ (t⁻¹ • (y - z)) :=
    (hρ.comp_rescale z t).contDiff.continuous.measurable
  have hscale := lintegral_unitBall_comp (g := fun y ↦ ‖v y - ρ (t⁻¹ • (y - z))‖ₑ)
    (hvm.sub hρm).eNorm z ht
  simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hscale
  have hvol : volume (ball z t) = T ^ n * W := by
    rw [Measure.addHaar_ball_of_pos _ _ ht, finrank_euclideanSpace_fin, ENNReal.ofReal_pow ht.le]
  have h4 : ENNReal.ofReal ((2 * t) ^ 2) = 4 * T ^ 2 := by
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ht.le, hT]
    norm_num
  calc ∫⁻ y in ball z t, ‖u y - ρ (t⁻¹ • (y - z))‖ₑ
      = ∫⁻ y in ball z t, ‖v y - ρ (t⁻¹ • (y - z))‖ₑ :=
        lintegral_congr_ae (hae.mono fun y hy ↦ by simp only [hy])
    _ = T ^ n * ∫⁻ x in ball 0 1, ‖v (z + t • x) - ρ x‖ₑ := by
        rw [hscale, ← mul_assoc, ENNReal.mul_inv_cancel hP0 hPt, one_mul]
    _ ≤ T ^ n * (C * (T⁻¹ * ((T ^ n)⁻¹ * ((T ^ n)⁻¹ *
          (4 * T ^ 2 * (2 ^ n * (T ^ n * W) * m univ)))))) := by
        rw [chordInt_rescale hvm z ht, hchordv] at hb
        rw [h4, hvol] at hchord
        refine mul_le_mul_right (hb.trans ?_) _
        gcongr
    _ = (T ^ n * (T ^ n)⁻¹) * (T ^ n * (T ^ n)⁻¹) * (T * T⁻¹) *
          (C * 4 * 2 ^ n * W * T * m univ) := by ring
    _ = C * 4 * 2 ^ n * W * T * m univ := by
        rw [ENNReal.mul_inv_cancel hP0 hPt, ENNReal.mul_inv_cancel hT0 hTt]; simp

end BD
