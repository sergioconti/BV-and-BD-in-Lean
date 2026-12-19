/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.ApproxLimit
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Approximate jump points

`x` is an *approximate jump point* of `u` if there are a nonzero functional `ν ∈ E*` (the analogue
of the unit normal, defining the two open half-balls `{±ν(y-x) > 0}`) and `a ≠ b` such that the
averages of `|u - a|` over the half balls `B_r(x) ∩ {ν(y-x) > 0}` and of `|u - b|` over
`B_r(x) ∩ {ν(y-x) < 0}` tend to `0`. The set of such points is `jumpSet u`; it is contained in the
approximate discontinuity set `approxDiscSet u`.

## Main declarations

* `halfBall x ν r`, `HasApproxLimitHalf`, `jumpSet`.
* `two_mul_volume_halfBall`, `volume_halfBall_add`: each half ball has half the volume of the
  ball.
* `jumpSet_subset_approxDiscSet`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

/-- The open half of the closed ball `B_r(x)` where `ν(y - x) > 0`. -/
def halfBall (x : E) (ν : E →L[ℝ] ℝ) (r : ℝ) : Set E :=
  closedBall x r ∩ {y | 0 < ν (y - x)}

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
theorem measurableSet_halfBall (x : E) (ν : E →L[ℝ] ℝ) (r : ℝ) : MeasurableSet (halfBall x ν r) :=
  measurableSet_closedBall.inter (measurableSet_lt measurable_const (by fun_prop))

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem mem_halfBall {x : E} {ν : E →L[ℝ] ℝ} {r : ℝ} {y : E} :
    y ∈ halfBall x ν r ↔ y ∈ closedBall x r ∧ 0 < ν (y - x) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The half ball does not change if the functional is multiplied by a positive number. -/
theorem halfBall_smul (x : E) (ν : E →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    halfBall x (c • ν) r = halfBall x ν r := by
  ext y
  simp only [halfBall, mem_inter_iff, mem_ofPred_eq, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, mul_pos_iff_of_pos_left hc]

/-- `z` is the approximate limit of `u` at `x` on the half ball determined by `ν`. -/
def HasApproxLimitHalf (u : E → ℝ) (x : E) (ν : E →L[ℝ] ℝ) (z : ℝ) : Prop :=
  Tendsto (fun r : ℝ ↦ ⨍ y in halfBall x ν r, |u y - z|) (𝓝[>] 0) (𝓝 0)

/-- The set of approximate jump points of `u`. -/
def jumpSet (u : E → ℝ) : Set E :=
  {x | ∃ ν : E →L[ℝ] ℝ, ν ≠ 0 ∧ ∃ a b : ℝ, a ≠ b ∧ HasApproxLimitHalf u x ν a ∧
    HasApproxLimitHalf u x (-ν) b}

theorem volume_halfBall_neg (x : E) (ν : E →L[ℝ] ℝ) (r : ℝ) :
    volume (halfBall x (-ν) r) = volume (halfBall x ν r) := by
  have h : halfBall x (-ν) r = (fun y ↦ (x + x) - y) ⁻¹' halfBall x ν r := by
    ext y
    simp only [halfBall, mem_inter_iff, mem_closedBall, dist_eq_norm, mem_ofPred_eq, mem_preimage,
      neg_apply]
    have e1 : x + x - y - x = -(y - x) := by abel
    have e2 : ‖x + x - y - x‖ = ‖y - x‖ := by rw [e1, norm_neg]
    rw [e2, e1, map_neg, neg_pos]
  rw [h]
  exact (volume.measurePreserving_sub_left (x + x)).measure_preimage
    (measurableSet_halfBall x ν r).nullMeasurableSet

theorem volume_halfBall_add {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) (x : E) (r : ℝ) :
    volume (halfBall x ν r) + volume (halfBall x (-ν) r) = volume (closedBall x r) := by
  have hZ : volume {y : E | ν (y - x) = 0} = 0 := by
    have hker : volume (LinearMap.ker (ν : E →ₗ[ℝ] ℝ) : Set E) = 0 :=
      Measure.addHaar_submodule volume _ (by
        intro h
        apply hν
        ext y
        have := LinearMap.ker_eq_top.1 h
        simpa using congrFun (congrArg DFunLike.coe this) y)
    have h2 : {y : E | ν (y - x) = 0} =
        (fun y ↦ y + (-x)) ⁻¹' (LinearMap.ker (ν : E →ₗ[ℝ] ℝ) : Set E) := by
      ext y; simp [sub_eq_add_neg]
    rw [h2, measure_preimage_add_right]
    exact hker
  have hC : closedBall x r ⊆ (halfBall x ν r ∪ halfBall x (-ν) r) ∪ {y : E | ν (y - x) = 0} := by
    intro y hy
    rcases lt_trichotomy (ν (y - x)) 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hy, by simpa using h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨hy, h⟩)
  have hd : Disjoint (halfBall x ν r) (halfBall x (-ν) r) := by
    refine Set.disjoint_left.2 fun y h1 h2 ↦ ?_
    have := h1.2; have := h2.2
    simp only [mem_ofPred_eq, neg_apply] at *
    linarith
  have hsub : halfBall x ν r ∪ halfBall x (-ν) r ⊆ closedBall x r :=
    union_subset inter_subset_left inter_subset_left
  rw [← measure_union hd (measurableSet_halfBall x (-ν) r)]
  refine le_antisymm (measure_mono hsub) ?_
  calc volume (closedBall x r) ≤ volume ((halfBall x ν r ∪ halfBall x (-ν) r) ∪
        {y : E | ν (y - x) = 0}) := measure_mono hC
    _ ≤ volume (halfBall x ν r ∪ halfBall x (-ν) r) + volume {y : E | ν (y - x) = 0} :=
        measure_union_le _ _
    _ = _ := by rw [hZ, add_zero]

/-- Each half ball has half the volume of the ball. -/
theorem two_mul_volume_halfBall {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) (x : E) (r : ℝ) :
    2 * volume (halfBall x ν r) = volume (closedBall x r) := by
  rw [two_mul, ← volume_halfBall_add hν, volume_halfBall_neg]

/-- The average of a nonnegative function over a half ball is at most twice its average over
the ball. -/
theorem setAverage_halfBall_le {g : E → ℝ} (hg0 : ∀ y, 0 ≤ g y) {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0)
    (x : E) {r : ℝ} (hr : 0 < r) (hgi : IntegrableOn g (closedBall x r)) :
    ⨍ y in halfBall x ν r, g y ≤ 2 * ⨍ y in closedBall x r, g y := by
  have hC : (volume (closedBall x r)).toReal = 2 * (volume (halfBall x ν r)).toReal := by
    rw [← two_mul_volume_halfBall hν x r, ENNReal.toReal_mul]; simp
  have hCpos : 0 < (volume (closedBall x r)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne
  have hHpos : 0 < (volume (halfBall x ν r)).toReal := by linarith
  rw [setAverage_eq, setAverage_eq, Measure.real, Measure.real, hC, smul_eq_mul, smul_eq_mul]
  have hle : ∫ y in halfBall x ν r, g y ≤ ∫ y in closedBall x r, g y :=
    setIntegral_mono_set hgi (Eventually.of_forall hg0) (Eventually.of_forall inter_subset_left)
  rw [show (2 * (volume (halfBall x ν r)).toReal)⁻¹ =
      (2 : ℝ)⁻¹ * ((volume (halfBall x ν r)).toReal)⁻¹ by
    rw [mul_inv]]
  have := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hHpos.le)
  calc _ ≤ _ := this
    _ = _ := by field_simp

theorem HasApproxLimitHalf.eq_of_hasApproxLimit {u : E → ℝ} (hu : LocallyIntegrable u) {x : E}
    {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) {a z : ℝ} (ha : HasApproxLimitHalf u x ν a)
    (hz : HasApproxLimit u x z) : a = z := by
  have h1 : ∀ r : ℝ, 0 < r → |a - z| ≤ (⨍ y in halfBall x ν r, |u y - a|) +
      2 * ⨍ y in closedBall x r, |u y - z| := by
    intro r hr
    have hBi : ∀ c : ℝ, IntegrableOn (fun y ↦ |u y - c|) (closedBall x r) := fun c ↦
      ((hu.integrableOn_isCompact (isCompact_closedBall x r)).sub
        (integrableOn_const (by exact measure_closedBall_lt_top.ne))).abs
    have hHi : ∀ c : ℝ, IntegrableOn (fun y ↦ |u y - c|) (halfBall x ν r) := fun c ↦
      (hBi c).mono_set inter_subset_left
    have hH0 : volume (halfBall x ν r) ≠ 0 := by
      intro h0
      have := two_mul_volume_halfBall hν x r
      rw [h0, mul_zero] at this
      exact (measure_closedBall_pos volume x hr).ne this
    have hHtop : volume (halfBall x ν r) ≠ ∞ :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_left)
    have hconst : ⨍ y in halfBall x ν r, |a - z| = |a - z| := setAverage_const hH0 hHtop _
    have hmono :
        ⨍ y in halfBall x ν r, |a - z| ≤ ⨍ y in halfBall x ν r, (|u y - a| + |u y - z|) := by
      rw [setAverage_eq, setAverage_eq]
      refine smul_le_smul_of_nonneg_left (setIntegral_mono_on (integrableOn_const hHtop)
        ((hHi a).add (hHi z)) (measurableSet_halfBall x ν r) fun y _ ↦ ?_) (by positivity)
      calc |a - z| = |(u y - z) - (u y - a)| := by ring_nf
        _ ≤ |u y - z| + |u y - a| := abs_sub _ _
        _ = _ := add_comm _ _
    have hadd : ⨍ y in halfBall x ν r, (|u y - a| + |u y - z|) =
        (⨍ y in halfBall x ν r, |u y - a|) + ⨍ y in halfBall x ν r, |u y - z| := by
      simp only [setAverage_eq]
      rw [integral_add (hHi a) (hHi z), smul_add]
    have h2 :=
      setAverage_halfBall_le (g := fun y ↦ |u y - z|) (fun y ↦ abs_nonneg _) hν x hr (hBi z)
    rw [← hconst]
    linarith
  have hlim : Tendsto (fun r : ℝ ↦ (⨍ y in halfBall x ν r, |u y - a|) +
      2 * ⨍ y in closedBall x r, |u y - z|) (𝓝[>] 0) (𝓝 (0 + 2 * 0)) :=
    ha.add (hz.const_mul 2)
  have : |a - z| ≤ 0 + 2 * 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr ↦ h1 r hr)
  have := abs_nonneg (a - z)
  have h0 : |a - z| = 0 := by linarith
  exact sub_eq_zero.1 (abs_eq_zero.1 h0)

theorem jumpSet_subset_approxDiscSet {u : E → ℝ} (hu : LocallyIntegrable u) :
    jumpSet u ⊆ approxDiscSet u := by
  rintro x ⟨ν, hν, a, b, hab, ha, hb⟩ ⟨z, hz⟩
  have h1 := ha.eq_of_hasApproxLimit hu hν hz
  have h2 := hb.eq_of_hasApproxLimit hu (neg_ne_zero.2 hν) hz
  exact hab (h1.trans h2.symm)

end BV
