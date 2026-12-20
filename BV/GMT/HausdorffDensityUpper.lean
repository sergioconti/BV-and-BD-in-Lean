/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Upper density bounds

Let `ν` be a measure on a metric space and `k ≥ 1`. If the upper `k`-density
`limsup_{r ↓ 0} ν(B_r(x)) / r^k` is at most `ε` at every point of `S`, then
`ν(S) ≤ 2^k ε ℋ^k(S)` (for `ε < ∞`, and `ℋ^k(S) < ∞` if `ε = 0`). In particular `ν(S) = 0` if the
`k`-density of `ν` vanishes on a set `S` that is σ-finite for `ℋ^k`. This is the companion of the
lower density bound `hausdorffMeasure_mul_le_of_density`. Here `ℋ^k` is Mathlib's (unnormalized)
Hausdorff measure `μH[k]`, and no measurability of `S` is needed.

## Main declarations

* `measure_le_hausdorffMeasure_of_ball_le`: the bound with a uniform radius.
* `measure_le_hausdorffMeasure_of_limsup_lt`, `measure_le_hausdorffMeasure_of_limsup_le`: the bound
  from the upper density.
* `measure_eq_zero_of_density_zero`: zero density on a `ℋ^k`-σ-finite set.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BV

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Upper density bound with a uniform radius**: if `ν(B_r(x)) ≤ ε r^k` for all `x ∈ S` and
`0 < r < R`, with `0 < ε < ∞`, then `ν(S) ≤ 2^k ε ℋ^k(S)`. -/
theorem measure_le_hausdorffMeasure_of_ball_le (ν : Measure X) {k : ℕ} (hk : k ≠ 0) {S : Set X}
    {ε : ℝ≥0∞} {R : ℝ} (hR : 0 < R)
    (h : ∀ x ∈ S, ∀ r, 0 < r → r < R → ν (ball x r) ≤ ε * ENNReal.ofReal (r ^ k))
    (hε0 : ε ≠ 0) (hε : ε ≠ ⊤) :
    ν S ≤ 2 ^ k * ε * μH[(k : ℝ)] S := by
  set c : ℝ≥0∞ := 2 ^ k * ε with hc
  have hc0 : c ≠ 0 := mul_ne_zero (by positivity) hε0
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hε
  -- the estimate on sets of small diameter
  have key : ∀ s : Set X, ediam s ≤ ENNReal.ofReal (R / 4) →
      ν.restrict S s ≤ c * ediam s ^ (k : ℝ) := by
    intro s hs
    have hst : ediam s ≠ ⊤ := (hs.trans_lt ENNReal.ofReal_lt_top).ne
    set d := (ediam s).toReal with hd
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hdR : d ≤ R / 4 := ENNReal.toReal_le_of_le_ofReal (by linarith) hs
    have eds : ediam s = ENNReal.ofReal d := (ENNReal.ofReal_toReal hst).symm
    refine (measure_mono subset_closure).trans ?_
    rw [Measure.restrict_apply isClosed_closure.measurableSet]
    rcases (closure s ∩ S).eq_empty_or_nonempty with h0 | ⟨x, hxs, hxS⟩
    · rw [h0, measure_empty]; exact zero_le
    have inball : ∀ r, d < r → closure s ∩ S ⊆ ball x r := fun r hr y hy ↦ by
      have h1 : edist y x ≤ ediam s := by
        rw [← ediam_closure]; exact edist_le_ediam_of_mem hy.1 hxs
      rw [eds, edist_dist] at h1
      exact (((ENNReal.ofReal_le_ofReal_iff hd0).mp h1)).trans_lt hr
    rw [ENNReal.rpow_natCast, eds]
    rcases hd0.eq_or_lt with h0 | hpos
    · -- a single point
      have lim : Tendsto (fun r : ℝ ↦ ε * ENNReal.ofReal (r ^ k)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ ↦ r ^ k) (𝓝[>] 0) (𝓝 0) := by
          have := (continuous_pow k).tendsto (0 : ℝ)
          rw [zero_pow hk] at this
          exact this.mono_left nhdsWithin_le_nhds
        have h2 := ENNReal.Tendsto.const_mul (a := ε) (ENNReal.tendsto_ofReal h1) (Or.inr hε)
        rwa [ENNReal.ofReal_zero, mul_zero] at h2
      refine le_trans (ge_of_tendsto lim ?_) zero_le
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      exact (measure_mono (inball r (by rw [← h0]; exact hr.1))).trans (h x hxS r hr.1 hr.2)
    · calc ν (closure s ∩ S) ≤ ν (ball x (2 * d)) := measure_mono (inball _ (by linarith))
        _ ≤ ε * ENNReal.ofReal ((2 * d) ^ k) := h x hxS _ (by linarith) (by linarith)
        _ = c * ENNReal.ofReal d ^ k := by
            rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_pow hd0, ENNReal.ofReal_ofNat, hc]
            ring
  have le : c⁻¹ • ν.restrict S ≤ μH[(k : ℝ)] := Measure.le_hausdorffMeasure _ _ _
    (ENNReal.ofReal_pos.mpr (by linarith : 0 < R / 4)) fun s hs ↦ by
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hc0 hct]
      exact key s hs
  have := le S
  rwa [smul_apply, smul_eq_mul, Measure.restrict_apply_self,
    ENNReal.inv_mul_le_iff hc0 hct] at this

/-- **Upper density bound**: if `limsup_{r ↓ 0} ν(B_r(x)) / r^k < ε` for all `x ∈ S`, `ε < ∞`, then
`ν(S) ≤ 2^k ε ℋ^k(S)`. -/
theorem measure_le_hausdorffMeasure_of_limsup_lt (ν : Measure X) {k : ℕ} (hk : k ≠ 0)
    {S : Set X} {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (h : ∀ x ∈ S, limsup (fun r : ℝ ↦ ν (ball x r) / ENNReal.ofReal (r ^ k)) (𝓝[>] 0) < ε) :
    ν S ≤ 2 ^ k * ε * μH[(k : ℝ)] S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hε0 : ε ≠ 0 := (lt_of_le_of_lt zero_le (h x₀ hx₀)).ne'
  set T : ℕ → Set X := fun i ↦ {x ∈ S | ∀ r, 0 < r → r < 1 / ((i : ℝ) + 1) →
    ν (ball x r) ≤ ε * ENNReal.ofReal (r ^ k)} with hT
  have un : S = ⋃ i, T i := by
    refine subset_antisymm (fun x hx ↦ ?_) (iUnion_subset fun i x hx ↦ hx.1)
    have hev := eventually_lt_of_limsup_lt (h x hx)
    obtain ⟨R, hR, hb⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hev
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hR
    refine mem_iUnion.2 ⟨i, hx, fun r h0 h1 ↦ ?_⟩
    have hr : r ∈ Ioo 0 R := ⟨h0, h1.trans hi⟩
    have hpos : ENNReal.ofReal (r ^ k) ≠ 0 := by simp [pow_pos h0]
    exact (ENNReal.div_le_iff hpos ENNReal.ofReal_ne_top).1 (hb hr).le
  have mono : Monotone T := fun i j hij x hx ↦ ⟨hx.1, fun r h0 h1 ↦ hx.2 r h0
    (h1.trans_le (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hij)))⟩
  conv_lhs => rw [un, mono.measure_iUnion]
  refine iSup_le fun i ↦ ?_
  refine (measure_le_hausdorffMeasure_of_ball_le ν hk (S := T i)
    (show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity) (fun x hx ↦ hx.2) hε0 hε).trans ?_
  gcongr
  exact fun x hx ↦ hx.1

/-- **Upper density bound**: if `limsup_{r ↓ 0} ν(B_r(x)) / r^k ≤ ε` for all `x ∈ S`, `ε < ∞` and
`ℋ^k(S) < ∞`, then `ν(S) ≤ 2^k ε ℋ^k(S)`. -/
theorem measure_le_hausdorffMeasure_of_limsup_le (ν : Measure X) {k : ℕ} (hk : k ≠ 0)
    {S : Set X} {ε : ℝ≥0∞} (hε : ε ≠ ⊤) (hS : μH[(k : ℝ)] S ≠ ⊤)
    (h : ∀ x ∈ S, limsup (fun r : ℝ ↦ ν (ball x r) / ENNReal.ofReal (r ^ k)) (𝓝[>] 0) ≤ ε) :
    ν S ≤ 2 ^ k * ε * μH[(k : ℝ)] S := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set c : ℝ≥0∞ := 2 ^ k * μH[(k : ℝ)] S
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hS
  set η : ℝ≥0∞ := δ / (c + 1)
  have hη0 : η ≠ 0 := ENNReal.div_pos_iff.2 ⟨by simpa using hδ.ne', by finiteness⟩ |>.ne'
  have hηt : η ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top (by simp)
  have := measure_le_hausdorffMeasure_of_limsup_lt ν hk (ε := ε + η)
    (ENNReal.add_ne_top.2 ⟨hε, hηt⟩) fun x hx ↦ (h x hx).trans_lt
      (ENNReal.lt_add_right hε hη0)
  refine this.trans ?_
  calc 2 ^ k * (ε + η) * μH[(k : ℝ)] S = 2 ^ k * ε * μH[(k : ℝ)] S + c * η := by
        simp only [c]; ring
    _ ≤ 2 ^ k * ε * μH[(k : ℝ)] S + δ := by
        gcongr
        calc c * η ≤ (c + 1) * η := by gcongr; exact le_self_add
          _ = δ := ENNReal.mul_div_cancel (by simp) (by finiteness)

/-- **Zero density**: if `ν(B_r(x)) / r^k → 0` at every point of a set `S` that is σ-finite for
`ℋ^k`, then `ν(S) = 0`. -/
theorem measure_eq_zero_of_density_zero (ν : Measure X) {k : ℕ} (hk : k ≠ 0) {S : Set X}
    (hσ : SigmaFinite (μH[(k : ℝ)].restrict S))
    (h : ∀ x ∈ S, Tendsto (fun r : ℝ ↦ ν (ball x r) / ENNReal.ofReal (r ^ k)) (𝓝[>] 0) (𝓝 0)) :
    ν S = 0 := by
  have hS : S ⊆ ⋃ i, S ∩ spanningSets (μH[(k : ℝ)].restrict S) i := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  refine measure_mono_null hS (measure_iUnion_null fun i ↦ ?_)
  have hfin : μH[(k : ℝ)] (S ∩ spanningSets (μH[(k : ℝ)].restrict S) i) ≠ ⊤ := by
    have := measure_spanningSets_lt_top (μH[(k : ℝ)].restrict S) i
    rw [Measure.restrict_apply (measurableSet_spanningSets _ i), inter_comm] at this
    exact this.ne
  refine nonpos_iff_eq_zero.1 ((measure_le_hausdorffMeasure_of_limsup_le ν hk ENNReal.zero_ne_top
    hfin fun x hx ↦ (h x hx.1).limsup_eq.le).trans_eq (by simp))

end BV
