/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.Rectifiable
import BV.GMT.HausdorffNormalization
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Cone pieces: projection onto the hyperplane and Hausdorff measure

For a unit functional `ν₀` let `V = ker ν₀` and `P` the orthogonal projection onto `V`. A set `T`
with the cone property `|ν₀(y - x)| ≤ θ‖y - x‖` (`θ < 1`) is mapped injectively by `P`, with
`√(1-θ²)‖y-x‖ ≤ ‖Py - Px‖ ≤ ‖y-x‖`; hence `μH[k] (P T) ≤ μH[k] T ≤ (1-θ²)^{-k/2} μH[k] (P T)`.

## Main declarations

* `hyperProj ν₀`, `ConeProp ν₀ θ T`: the projection `P` and the cone property.
* `hausdorff_piece_bounds`: the two inequalities above.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace BV

/-- The hyperplane `ker ν₀`. -/
abbrev hyper (ν₀ : E →L[ℝ] ℝ) : Submodule ℝ E := LinearMap.ker (ν₀ : E →ₗ[ℝ] ℝ)

/-- Orthogonal projection onto the hyperplane `ker ν₀`. -/
def hyperProj (ν₀ : E →L[ℝ] ℝ) : E →L[ℝ] hyper ν₀ := (hyper ν₀).orthogonalProjectionOnto

/-- The cone property on `T`. -/
def ConeProp (ν₀ : E →L[ℝ] ℝ) (θ : ℝ) (T : Set E) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, |ν₀ (y - x)| ≤ θ * ‖y - x‖

theorem coe_hyperProj (ν₀ : E →L[ℝ] ℝ) (hν : ‖ν₀‖ = 1) (w : E) :
    ∃ u : E, ‖u‖ = 1 ∧ (∀ v, ν₀ v = inner ℝ u v) ∧ ν₀ u = 1 ∧
      (hyperProj ν₀ w : E) = w - ν₀ w • u := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set u : E := (InnerProductSpace.toDual ℝ E).symm ν₀ with hu
  have hun : ‖u‖ = 1 := by rw [hu, LinearIsometryEquiv.norm_map, hν]
  have hνv : ∀ v, ν₀ v = inner ℝ u v := fun v ↦
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := ν₀)).symm
  have hνu : ν₀ u = 1 := by
    rw [hνv, real_inner_self_eq_norm_sq, hun]; norm_num
  refine ⟨u, hun, hνv, hνu, ?_⟩
  have hmem : w - ν₀ w • u ∈ hyper ν₀ := by simp [hνu]
  have := Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := hyper ν₀) (u := w)
    hmem (fun z hz ↦ by
      have hz' : ν₀ z = 0 := hz
      rw [sub_sub_cancel, inner_smul_left, ← hνv, hz']; simp)
  exact this

theorem norm_hyperProj_sq (ν₀ : E →L[ℝ] ℝ) (hν : ‖ν₀‖ = 1) (w : E) :
    ‖hyperProj ν₀ w‖ ^ 2 = ‖w‖ ^ 2 - (ν₀ w) ^ 2 := by
  obtain ⟨u, hun, hνv, hνu, h⟩ := coe_hyperProj ν₀ hν w
  have h1 : ‖hyperProj ν₀ w‖ = ‖w - ν₀ w • u‖ := by
    rw [← h]; rfl
  have hin : inner ℝ w u = ν₀ w := by rw [hνv w]; exact real_inner_comm u w
  rw [h1, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, hun, hin]
  simp [Real.norm_eq_abs, sq_abs]
  ring

theorem norm_hyperProj_le (ν₀ : E →L[ℝ] ℝ) (hν : ‖ν₀‖ = 1) (w : E) : ‖hyperProj ν₀ w‖ ≤ ‖w‖ := by
  have h := norm_hyperProj_sq ν₀ hν w
  by_contra hc
  push Not at hc
  nlinarith [mul_self_lt_mul_self (norm_nonneg w) hc, sq_nonneg (ν₀ w)]

theorem sqrt_mul_norm_le_norm_hyperProj {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {θ : ℝ} (_hθ : θ < 1)
    {T : Set E} (hT : ConeProp ν₀ θ T) {x y : E} (hx : x ∈ T) (hy : y ∈ T) :
    Real.sqrt (1 - θ ^ 2) * ‖y - x‖ ≤ ‖hyperProj ν₀ y - hyperProj ν₀ x‖ := by
  have hsub : hyperProj ν₀ y - hyperProj ν₀ x = hyperProj ν₀ (y - x) := (map_sub _ _ _).symm
  rw [hsub]
  by_cases hθ2 : 1 - θ ^ 2 ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hθ2, zero_mul]; exact norm_nonneg _
  push Not at hθ2
  have hc := hT x hx y hy
  have h1 : (ν₀ (y - x)) ^ 2 ≤ θ ^ 2 * ‖y - x‖ ^ 2 := by
    have h0 : 0 ≤ |ν₀ (y - x)| := abs_nonneg _
    have := pow_le_pow_left₀ h0 hc 2
    rwa [sq_abs, mul_pow] at this
  have h2 := norm_hyperProj_sq ν₀ hν (y - x)
  by_contra hcon
  push Not at hcon
  have hnn : 0 ≤ ‖hyperProj ν₀ (y - x)‖ := norm_nonneg _
  have h3 : ‖hyperProj ν₀ (y - x)‖ ^ 2 < (Real.sqrt (1 - θ ^ 2) * ‖y - x‖) ^ 2 :=
    pow_lt_pow_left₀ hcon hnn two_ne_zero
  rw [mul_pow, Real.sq_sqrt hθ2.le] at h3
  nlinarith

theorem injOn_hyperProj {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {θ : ℝ} (hθ : θ < 1)
    {T : Set E} (hT : ConeProp ν₀ θ T) : InjOn (hyperProj ν₀) T := by
  intro x hx y hy hxy
  by_contra hne
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have hθ0 : 0 ≤ θ := by
    have := hT x hx y hy
    by_contra h
    push Not at h
    nlinarith [abs_nonneg (ν₀ (y - x)), mul_neg_of_neg_of_pos h hpos]
  have hs : 0 < Real.sqrt (1 - θ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have := sqrt_mul_norm_le_norm_hyperProj hν hθ hT hx hy
  rw [hxy, sub_self, norm_zero] at this
  nlinarith [mul_pos hs hpos]

theorem finrank_hyper (ν₀ : E →L[ℝ] ℝ) (hν : ‖ν₀‖ = 1) :
    Module.finrank ℝ (hyper ν₀) = Module.finrank ℝ E - 1 := by
  have h : Module.finrank ℝ (hyper ν₀) + 1 = Module.finrank ℝ E :=
    finrank_ker_add_one ν₀ (by intro h; rw [h, norm_zero] at hν; exact zero_ne_one hν)
  omega

theorem lipschitzWith_hyperProj (ν₀ : E →L[ℝ] ℝ) (hν : ‖ν₀‖ = 1) :
    LipschitzWith 1 (hyperProj ν₀) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  simpa using norm_hyperProj_le ν₀ hν (a - b)

/-- Hausdorff measure of a cone piece vs. of its projection (dimension `k = n - 1`, no
normalization involved). -/
theorem hausdorff_piece_bounds {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    {T : Set E} (hT : ConeProp ν₀ θ T) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (hyperProj ν₀ '' T) ≤
        μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] T ∧
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] T ≤
        ENNReal.ofReal (Real.sqrt (1 - θ ^ 2))⁻¹ ^ (Module.finrank ℝ E - 1) *
          μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (hyperProj ν₀ '' T) := by
  set k : ℕ := Module.finrank ℝ E - 1 with hk
  have hd : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hs : 0 < Real.sqrt (1 - θ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  refine ⟨?_, ?_⟩
  · have := (lipschitzWith_hyperProj ν₀ hν).hausdorffMeasure_image_le hd T
    simpa using this
  · have hinj := injOn_hyperProj hν hθ hT
    set g := Function.invFunOn (hyperProj ν₀) T with hg
    have hleft : LeftInvOn g (hyperProj ν₀) T := hinj.leftInvOn_invFunOn
    set K : ℝ≥0 := (Real.sqrt (1 - θ ^ 2))⁻¹.toNNReal with hK
    have hKc : (K : ℝ) = (Real.sqrt (1 - θ ^ 2))⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hs.le)
    have hlip : LipschitzOnWith K g (hyperProj ν₀ '' T) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hleft hx, hleft hy, dist_eq_norm, dist_eq_norm, hKc]
      have := sqrt_mul_norm_le_norm_hyperProj hν hθ hT hy hx
      rw [norm_sub_rev x y, norm_sub_rev (hyperProj ν₀ x)] at *
      rw [inv_mul_eq_div, le_div_iff₀ hs]
      linarith
    have himg : g '' (hyperProj ν₀ '' T) = T := hleft.image_image
    have := hlip.hausdorffMeasure_image_le hd
    rw [himg] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [show ((K : ℝ≥0∞)) = ENNReal.ofReal (Real.sqrt (1 - θ ^ 2))⁻¹ from rfl,
      ENNReal.rpow_natCast]

end BV
