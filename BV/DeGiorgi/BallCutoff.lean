/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Perimeter.Coarea.Smooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth radial cutoffs of a ball (Euclidean space)

`ballCutoff x r ε y = ramp 1 ((r - ‖y - x‖)/ε)`: smooth (it is constant `1` near `x`, where the
norm is not differentiable), `0` outside `ball x r`, `1` on `closedBall x (r-ε)`, and
`|∂_v φ| ≤ ‖v‖ (ramp 1)'((r-‖y-x‖)/ε)/ε`. As `ε → 0` it increases to `1_{ball x r}`.

## Main declarations

* `ballCutoff x r ε`: the cutoff; `ballCutoffTest`: the same as a test function on `Ω`.
* `abs_lineDeriv_ballCutoff_le`: the bound on the directional derivatives.
* `tendsto_ballCutoff`: convergence to `1_{ball x r}` as `ε → 0`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- Smooth radial cutoff of the ball `ball x r` with transition layer of width `ε`. -/
def ballCutoff (x : E) (r ε : ℝ) : E → ℝ := fun y ↦ ramp 1 ((r - ‖y - x‖) / ε)

theorem ballCutoff_nonneg (x : E) (r ε : ℝ) (y : E) : 0 ≤ ballCutoff x r ε y :=
  ramp_nonneg _

theorem ballCutoff_le_one (x : E) (r ε : ℝ) (y : E) : ballCutoff x r ε y ≤ 1 :=
  ramp_le_one _

theorem ballCutoff_eq_zero {x y : E} {r ε : ℝ} (hε : 0 < ε) (h : r ≤ ‖y - x‖) :
    ballCutoff x r ε y = 0 :=
  ramp_of_nonpos one_pos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

theorem ballCutoff_eq_one {x y : E} {r ε : ℝ} (hε : 0 < ε) (h : ‖y - x‖ ≤ r - ε) :
    ballCutoff x r ε y = 1 :=
  ramp_of_ge one_pos ((one_le_div hε).2 (by linarith))

theorem contDiff_ballCutoff {x : E} {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ballCutoff x r ε) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y - x‖ < r - ε
  · have : ballCutoff x r ε =ᶠ[𝓝 y] fun _ ↦ 1 := by
      have hm : {z : E | ‖z - x‖ < r - ε} ∈ 𝓝 y :=
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
          continuous_const).mem_nhds hy
      filter_upwards [hm] with z hz using ballCutoff_eq_one hε hz.le
    exact (contDiffAt_const).congr_of_eventuallyEq this
  · have hne : y - x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hy
      exact hy (by linarith)
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E ↦ ‖y - x‖) y :=
      (contDiffAt_norm ℝ hne).comp y (contDiffAt_id.sub contDiffAt_const)
    exact ((contDiff_ramp one_pos).contDiffAt).comp y
      ((contDiffAt_const.sub h1).div_const ε)

theorem tsupport_ballCutoff_subset {x : E} {r ε : ℝ} (hε : 0 < ε) :
    tsupport (ballCutoff x r ε) ⊆ closedBall x r := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  by_contra h
  exact hy (ballCutoff_eq_zero hε (by
    rw [mem_closedBall, dist_eq_norm, not_le] at h; exact h.le))

/-- The cutoff as a test function on `Ω`, when `closedBall x r ⊆ Ω`. -/
def ballCutoffTest {x : E} {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (hΩ : closedBall x r ⊆ (Ω : Set E)) : 𝓓(Ω, ℝ) :=
  ⟨ballCutoff x r ε, contDiff_ballCutoff hε hεr,
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_ballCutoff_subset hε),
    (tsupport_ballCutoff_subset hε).trans hΩ⟩

theorem tendsto_ballCutoff (x : E) {r : ℝ} (hr : 0 < r) (y : E) :
    Tendsto (fun k : ℕ ↦ ballCutoff x r (r / (k + 2)) y) atTop
      (𝓝 ((ball x r).indicator (fun _ ↦ (1 : ℝ)) y)) := by
  have hpos (k : ℕ) : 0 < r / ((k : ℝ) + 2) := by positivity
  by_cases hy : y ∈ ball x r
  · rw [indicator_of_mem hy]
    have hy' : ‖y - x‖ < r := by simpa [dist_eq_norm] using hy
    have h1 : 0 < r - ‖y - x‖ := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (r / (r - ‖y - x‖))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    refine (ballCutoff_eq_one (hpos k) ?_).symm
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : r < ((k : ℝ) + 2) * (r - ‖y - x‖) := by
      have := (div_lt_iff₀ h1).1 hN
      nlinarith
    have : r / ((k : ℝ) + 2) ≤ r - ‖y - x‖ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      linarith
    linarith
  · rw [indicator_of_notMem hy]
    have hy' : r ≤ ‖y - x‖ := by simpa [dist_eq_norm] using hy
    exact tendsto_const_nhds.congr fun k ↦ (ballCutoff_eq_zero (hpos k) hy').symm

theorem abs_lineDeriv_ballCutoff_le {x : E} {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r) (v y : E) :
    |lineDeriv ℝ (ballCutoff x r ε) y v| ≤
      ‖v‖ * (deriv (ramp 1) ((r - ‖y - x‖) / ε) / ε) := by
  have hnn : 0 ≤ deriv (ramp 1) ((r - ‖y - x‖) / ε) / ε :=
    div_nonneg (deriv_ramp_nonneg one_pos _) hε.le
  by_cases hy : ‖y - x‖ < r - ε
  · have hm : {z : E | ‖z - x‖ < r - ε} ∈ 𝓝 y :=
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds hy
    have hev : ballCutoff x r ε =ᶠ[𝓝 y] fun _ ↦ 1 := by
      filter_upwards [hm] with z hz using ballCutoff_eq_one hε hz.le
    have hd : HasFDerivAt (ballCutoff x r ε) (0 : E →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hev
    rw [(hd.hasLineDerivAt v).lineDeriv]
    simpa using mul_nonneg (norm_nonneg v) hnn
  · have hne : y - x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hy
      exact hy (by linarith)
    have hlin : HasDerivAt (fun t : ℝ ↦ y - x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (y - x)
    have hn : DifferentiableAt ℝ (fun t : ℝ ↦ ‖y - x + t • v‖) 0 := by
      have h0 : y - x + (0 : ℝ) • v ≠ 0 := by simpa using hne
      exact ((contDiffAt_norm ℝ (n := 1) h0).differentiableAt (by norm_num)).comp (0 : ℝ)
        hlin.differentiableAt
    set d := deriv (fun t : ℝ ↦ ‖y - x + t • v‖) 0 with hdd
    have hdn : |d| ≤ ‖v‖ := by
      have hL : LipschitzWith ‖v‖₊ (fun t : ℝ ↦ ‖y - x + t • v‖) := by
        refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
        calc dist ‖y - x + a • v‖ ‖y - x + b • v‖
            ≤ ‖y - x + a • v - (y - x + b • v)‖ := dist_norm_norm_le _ _
          _ = ‖v‖₊ * dist a b := by
              rw [show y - x + a • v - (y - x + b • v) = (a - b) • v by module, norm_smul,
                Real.norm_eq_abs, Real.dist_eq]
              simp [mul_comm]
      have := norm_deriv_le_of_lipschitz hL (x₀ := 0)
      simpa using this
    have hcomp : HasDerivAt (fun t : ℝ ↦ ballCutoff x r ε (y + t • v))
        (deriv (ramp 1) ((r - ‖y - x‖) / ε) * ((-d) / ε)) 0 := by
      have e : ∀ t : ℝ, ballCutoff x r ε (y + t • v) = ramp 1 ((r - ‖y - x + t • v‖) / ε) := by
        intro t
        simp only [ballCutoff]
        rw [show y + t • v - x = y - x + t • v by abel]
      simp_rw [e]
      have h1 : HasDerivAt (fun t : ℝ ↦ (r - ‖y - x + t • v‖) / ε) ((-d) / ε) 0 :=
        ((hn.hasDerivAt.const_sub r).div_const ε)
      have h2 := (hasDerivAt_ramp one_pos ((r - ‖y - x + (0 : ℝ) • v‖) / ε))
      have h3 := HasDerivAt.comp (h₂ := ramp 1)
        (h := fun t : ℝ ↦ (r - ‖y - x + t • v‖) / ε) (0 : ℝ) h2 h1
      simp only [zero_smul, add_zero] at h3
      exact h3
    have : lineDeriv ℝ (ballCutoff x r ε) y v =
        deriv (ramp 1) ((r - ‖y - x‖) / ε) * ((-d) / ε) := hcomp.deriv
    rw [this, abs_mul, abs_of_nonneg (deriv_ramp_nonneg one_pos _), abs_div, abs_neg,
      abs_of_pos hε]
    calc deriv (ramp 1) ((r - ‖y - x‖) / ε) * (|d| / ε)
        ≤ deriv (ramp 1) ((r - ‖y - x‖) / ε) * (‖v‖ / ε) := by
          gcongr
          exact deriv_ramp_nonneg one_pos _
      _ = _ := by ring

end BV
