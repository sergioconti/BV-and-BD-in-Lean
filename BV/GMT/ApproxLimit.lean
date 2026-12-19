/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Approximate limits

For `u : E → ℝ` (with `E` a finite-dimensional normed space with Haar measure), `z` is the
*approximate limit* of `u` at `x` if `⨍_{B_r(x)} |u - z| → 0` as `r → 0`. The set `S_u` of points
where no approximate limit exists is the *approximate discontinuity set*; it is a Borel set when `u`
is integrable, and it depends only on the a.e. class of `u`.

## Main declarations

* `HasApproxLimit u x z`, `approxDiscSet u`.
* `HasApproxLimit.unique`, `HasApproxLimit.congr_ae`.
* `measurableSet_approxDiscSet`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

/-- `z` is the approximate limit of `u` at `x`: `⨍_{B_r(x)} |u - z| → 0` as `r → 0+`. -/
def HasApproxLimit (u : E → ℝ) (x : E) (z : ℝ) : Prop :=
  Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r, |u y - z|) (𝓝[>] 0) (𝓝 0)

/-- The approximate discontinuity set `S_u`: points where `u` has no approximate limit. -/
def approxDiscSet (u : E → ℝ) : Set E := {x | ¬ ∃ z, HasApproxLimit u x z}

/-- The ball average `⨍_{B_r(x)} |u - q|`. -/
def ballAvg (u : E → ℝ) (x : E) (q r : ℝ) : ℝ := ⨍ y in closedBall x r, |u y - q|

theorem hasApproxLimit_iff {u : E → ℝ} {x : E} {z : ℝ} :
    HasApproxLimit u x z ↔ Tendsto (ballAvg u x z) (𝓝[>] 0) (𝓝 0) := Iff.rfl

section Basic

variable {u : E → ℝ} {x : E}

theorem ballAvg_nonneg (q r : ℝ) : 0 ≤ ballAvg u x q r := by
  unfold ballAvg
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun y ↦ abs_nonneg _)

theorem measure_closedBall_ne_zero {r : ℝ} (hr : 0 < r) : volume (closedBall x r) ≠ 0 :=
  (Metric.measure_closedBall_pos volume x hr).ne'

theorem integrableOn_abs_sub (hu : LocallyIntegrable u) (q r : ℝ) :
    IntegrableOn (fun y ↦ |u y - q|) (closedBall x r) :=
  ((hu.integrableOn_isCompact (isCompact_closedBall x r)).sub
    (integrableOn_const measure_closedBall_lt_top.ne)).abs

theorem setAverage_mono' {s : Set E} {f g : E → ℝ} (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (h : ∀ y, f y ≤ g y) : ⨍ y in s, f y ≤ ⨍ y in s, g y := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono hf hg h) (inv_nonneg.2 measureReal_nonneg)

theorem setAverage_add' {s : Set E} {f g : E → ℝ} (hf : IntegrableOn f s) (hg : IntegrableOn g s) :
    ⨍ y in s, (f y + g y) = (⨍ y in s, f y) + ⨍ y in s, g y := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hf hg, smul_add]

theorem ballAvg_le_add (hu : LocallyIntegrable u) {r : ℝ} (hr : 0 < r) (q z : ℝ) :
    ballAvg u x q r ≤ ballAvg u x z r + |z - q| := by
  have hc : IntegrableOn (fun _ : E ↦ |z - q|) (closedBall x r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have h1 := setAverage_mono' (integrableOn_abs_sub hu q r)
    ((integrableOn_abs_sub hu z r).add hc) (s := closedBall x r)
    (g := fun y ↦ |u y - z| + |z - q|) fun y ↦ by
      calc |u y - q| = |(u y - z) + (z - q)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
  rw [setAverage_add' (integrableOn_abs_sub hu z r) hc,
    setAverage_const (measure_closedBall_ne_zero hr) measure_closedBall_lt_top.ne] at h1
  exact h1

theorem abs_sub_le_ballAvg_add (hu : LocallyIntegrable u) {r : ℝ} (hr : 0 < r) (q₁ q₂ : ℝ) :
    |q₁ - q₂| ≤ ballAvg u x q₁ r + ballAvg u x q₂ r := by
  have hc : IntegrableOn (fun _ : E ↦ |q₁ - q₂|) (closedBall x r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have h1 := setAverage_mono' hc ((integrableOn_abs_sub hu q₁ r).add
    (integrableOn_abs_sub hu q₂ r)) (s := closedBall x r)
    (g := fun y ↦ |u y - q₁| + |u y - q₂|) fun y ↦ by
      calc |q₁ - q₂| = |(u y - q₂) - (u y - q₁)| := by ring_nf
        _ ≤ |u y - q₂| + |u y - q₁| := abs_sub _ _
        _ = _ := add_comm _ _
  rw [setAverage_add' (integrableOn_abs_sub hu q₁ r) (integrableOn_abs_sub hu q₂ r),
    setAverage_const (measure_closedBall_ne_zero hr) measure_closedBall_lt_top.ne] at h1
  exact h1

/-- The approximate limit is unique. -/
theorem HasApproxLimit.unique {u : E → ℝ} {x : E} {z z' : ℝ} (hz : HasApproxLimit u x z)
    (hz' : HasApproxLimit u x z') (hint : LocallyIntegrable u) : z = z' := by
  have h := hz.add hz'
  rw [add_zero] at h
  have : |z - z'| ≤ 0 := ge_of_tendsto h (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact abs_sub_le_ballAvg_add hint hr z z')
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem HasApproxLimit.congr_ae {u u' : E → ℝ} {x : E} {z : ℝ} (h : u =ᵐ[volume] u')
    (hz : HasApproxLimit u x z) : HasApproxLimit u' x z := by
  refine hz.congr fun r ↦ ?_
  exact average_congr (ae_restrict_of_ae (h.mono fun y hy ↦ by simp [hy]))

theorem approxDiscSet_congr_ae {u u' : E → ℝ} (h : u =ᵐ[volume] u') :
    approxDiscSet u = approxDiscSet u' := by
  ext x
  simp only [approxDiscSet, Set.mem_ofPred_eq, not_exists]
  exact ⟨fun H z hz ↦ H z (hz.congr_ae h.symm), fun H z hz ↦ H z (hz.congr_ae h)⟩

end Basic

section Continuity

variable {u : E → ℝ} {x : E}

theorem volume_sphere_eq_zero {r : ℝ} (hr : 0 < r) : volume (sphere x r) = 0 := by
  rcases subsingleton_or_nontrivial E with h | h
  · have : sphere x r = ∅ := by
      ext y
      simp [Subsingleton.elim y x, hr.ne]
    simp [this]
  · exact Measure.addHaar_sphere volume x r

theorem continuousAt_setIntegral_closedBall (hu : Integrable u) (q : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousAt (fun r ↦ ∫ y in closedBall x r, |u y - q|) r₀ := by
  set g : E → ℝ := fun y ↦ |u y - q| with hg
  have hgi : IntegrableOn g (closedBall x (r₀ + 1)) :=
    integrableOn_abs_sub hu.locallyIntegrable q _
  have hbound : Integrable ((closedBall x (r₀ + 1)).indicator g) :=
    (integrable_indicator_iff measurableSet_closedBall).2 hgi
  have hgm : AEStronglyMeasurable g volume :=
    (hu.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
  have e : (fun r ↦ ∫ y in closedBall x r, g y) = fun r ↦ ∫ y, (closedBall x r).indicator g y := by
    funext r
    rw [integral_indicator measurableSet_closedBall]
  change Tendsto (fun r ↦ ∫ y in closedBall x r, g y) (𝓝 r₀) (𝓝 (∫ y in closedBall x r₀, g y))
  rw [e, ← integral_indicator measurableSet_closedBall]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun r y ↦ (closedBall x r).indicator g y) (bound := (closedBall x (r₀ + 1)).indicator g)
    (Eventually.of_forall fun r ↦ hgm.indicator measurableSet_closedBall) ?_ hbound ?_
  · filter_upwards [Iio_mem_nhds (show r₀ < r₀ + 1 by linarith)] with r hr
    refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ closedBall x r
    · have hy' : y ∈ closedBall x (r₀ + 1) := closedBall_subset_closedBall (le_of_lt hr) hy
      rw [indicator_of_mem hy, indicator_of_mem hy']
      exact le_of_eq (Real.norm_of_nonneg (abs_nonneg _))
    · rw [indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun y _ ↦ abs_nonneg _) y
  · filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (volume_sphere_eq_zero (x := x) hr₀))]
      with y hy
    have hne : dist y x ≠ r₀ := hy
    rcases lt_or_gt_of_ne hne with h | h
    · rw [indicator_of_mem (mem_closedBall.2 h.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_nhds h] with r hr
      rw [indicator_of_mem (mem_closedBall.2 (le_of_lt hr))]
    · rw [indicator_of_notMem (by simpa using h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds h] with r hr
      rw [indicator_of_notMem (by simpa using hr)]

theorem continuousAt_ballAvg (hu : Integrable u) (q : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousAt (ballAvg u x q) r₀ := by
  have hc : ∀ᶠ r in 𝓝 r₀, 0 < r := lt_mem_nhds hr₀
  have hmeas : ∀ r, 0 < r → volume.real (closedBall x r) =
      r ^ Module.finrank ℝ E * (volume (ball (0 : E) 1)).toReal := by
    intro r hr
    rw [measureReal_def, Measure.addHaar_closedBall volume x hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hpos : 0 < (volume (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) one_pos).ne'
      measure_ball_lt_top.ne
  have h1 : ContinuousAt (fun r : ℝ ↦ (r ^ Module.finrank ℝ E *
      (volume (ball (0 : E) 1)).toReal)⁻¹ * ∫ y in closedBall x r, |u y - q|) r₀ := by
    refine ContinuousAt.mul (ContinuousAt.inv₀ ((continuousAt_id.pow _).mul_const _) ?_)
      (continuousAt_setIntegral_closedBall hu q hr₀)
    exact (mul_pos (pow_pos hr₀ _) hpos).ne'
  refine h1.congr ?_
  filter_upwards [hc] with r hr
  unfold ballAvg
  rw [setAverage_eq, smul_eq_mul, hmeas r hr]

end Continuity

section Measurability

variable {u : E → ℝ}

theorem measurable_ballAvg (hu : StronglyMeasurable u) (q : ℝ) {r : ℝ} :
    Measurable (fun x ↦ ballAvg u x q r) := by
  have hset : MeasurableSet {p : E × E | dist p.2 p.1 ≤ r} :=
    measurableSet_le (continuous_snd.dist continuous_fst).measurable measurable_const
  have hf : StronglyMeasurable (fun p : E × E ↦
      ({p : E × E | dist p.2 p.1 ≤ r}).indicator (fun p ↦ |u p.2 - q|) p) := by
    refine StronglyMeasurable.indicator ?_ hset
    exact ((hu.comp_measurable measurable_snd).sub stronglyMeasurable_const).norm
  have h : ∀ x, ballAvg u x q r = (volume.real (closedBall (0 : E) r))⁻¹ *
      ∫ y, ({p : E × E | dist p.2 p.1 ≤ r}).indicator (fun p ↦ |u p.2 - q|) (x, y) := by
    intro x
    unfold ballAvg
    rw [setAverage_eq, smul_eq_mul, measureReal_def, Measure.addHaar_closedBall_center volume x r,
      ← measureReal_def, ← integral_indicator measurableSet_closedBall]
    congr 2
  simp_rw [h]
  exact (hf.integral_prod_right' (ν := volume)).measurable.const_mul _

/-- Replace `r` by a rational: a continuous function on `(0, δ)` bounded by `c` at rational
points is bounded by `c`. -/
theorem le_of_forall_rat_of_continuousOn {φ : ℝ → ℝ} {δ c : ℝ}
    (hφ : ContinuousOn φ (Set.Ioo 0 δ)) (h : ∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) < δ → φ r ≤ c)
    {r : ℝ} (hr0 : 0 < r) (hrδ : r < δ) : φ r ≤ c := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen (Set.Ioo 0 δ ∩ φ ⁻¹' Set.Ioi c) :=
    hφ.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ :=
    Dense.exists_mem_open (Rat.denseRange_cast (𝕜 := ℝ)) hopen ⟨r, ⟨hr0, hrδ⟩, hlt⟩
  exact absurd (h q hq.1.1 hq.1.2) (not_le.2 hq.2)

theorem exists_hasApproxLimit_iff (hu : Integrable u) (x : E) :
    (∃ z, HasApproxLimit u x z) ↔ ∀ ε : ℚ, 0 < ε → ∃ q : ℚ, ∃ δ : ℚ, 0 < δ ∧
      ∀ r : ℚ, 0 < r → r < δ → ballAvg u x q r ≤ ε := by
  have hloc := hu.locallyIntegrable
  constructor
  · rintro ⟨z, hz⟩ ε hε
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show z - ε / 2 < z by linarith)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 hz (ε / 2) (by positivity)
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn hδ
    refine ⟨q, d, by exact_mod_cast hd1, fun r hr hrd ↦ ?_⟩
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hrd' : (r : ℝ) < d := by exact_mod_cast hrd
    have h1 : dist (ballAvg u x z r) 0 < ε / 2 := hδ' (show (r : ℝ) ∈ Set.Ioi 0 from hr')
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hr']; linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ballAvg_nonneg _ _)] at h1
    have h2 := ballAvg_le_add hloc hr' (q : ℝ) z (x := x)
    rw [abs_of_nonneg (by linarith : 0 ≤ z - q)] at h2
    linarith
  · intro H
    choose q δ hδpos hq using fun n : ℕ ↦ H (1 / ((n : ℚ) + 1)) (by positivity)
    have key : ∀ n m : ℕ, |(q n : ℝ) - q m| ≤ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
      intro n m
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (0 : ℝ) < min (δ n : ℝ) (δ m : ℝ) from
        lt_min (by exact_mod_cast hδpos n) (by exact_mod_cast hδpos m))
      have hr0 : (0 : ℚ) < r := by exact_mod_cast hr1
      have hn := hq n r hr0 (by exact_mod_cast hr2.trans_le (min_le_left _ _))
      have hm := hq m r hr0 (by exact_mod_cast hr2.trans_le (min_le_right _ _))
      have := abs_sub_le_ballAvg_add hloc (x := x) (by exact_mod_cast hr0 : (0 : ℝ) < r)
        (q n : ℝ) (q m : ℝ)
      push_cast at hn hm
      linarith
    have hcauchy : CauchySeq fun n ↦ (q n : ℝ) := by
      refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ 2 * (1 / ((N : ℝ) + 1)))
        (fun n m N hn hm ↦ ?_) ?_
      · rw [Real.dist_eq]
        refine (key n m).trans ?_
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        linarith
      · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hqz : ∀ n : ℕ, |(q n : ℝ) - z| ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have h1 : Tendsto (fun m : ℕ ↦ |(q n : ℝ) - q m|) atTop (𝓝 |(q n : ℝ) - z|) :=
        (tendsto_const_nhds.sub hz).abs
      have h2 : Tendsto (fun m : ℕ ↦ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) atTop
          (𝓝 (1 / ((n : ℝ) + 1) + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h2
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall (key n))
    refine ⟨z, ?_⟩
    rw [hasApproxLimit_iff, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    have hn2 : 2 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hn
      nlinarith
    refine ⟨δ n, by exact_mod_cast hδpos n, fun r hr hrd ↦ ?_⟩
    have hr' : 0 < r := hr
    have hrd' : r < δ n := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr'] at hrd; exact hrd
    have hcont : ContinuousOn (ballAvg u x (q n)) (Set.Ioo 0 (δ n : ℝ)) := fun s hs ↦
      (continuousAt_ballAvg hu (q n : ℝ) hs.1).continuousWithinAt
    have h1 := le_of_forall_rat_of_continuousOn hcont (c := 1 / ((n : ℝ) + 1))
      (fun r hr0 hrδ ↦ by
        have := hq n r (by exact_mod_cast hr0) (by exact_mod_cast hrδ)
        push_cast at this
        exact this) hr' hrd'
    have h2 := ballAvg_le_add hloc hr' z (q n : ℝ) (x := x)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ballAvg_nonneg _ _)]
    have := hqz n
    calc _ ≤ 1 / ((n : ℝ) + 1) + |(q n : ℝ) - z| := by linarith [h1, h2]
      _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by linarith
      _ = 2 / ((n : ℝ) + 1) := by ring
      _ < ε := hn2

/-- **`S_u` is a Borel set** for integrable `u`. -/
theorem measurableSet_approxDiscSet (hu : Integrable u) : MeasurableSet (approxDiscSet u) := by
  have hvm : StronglyMeasurable (hu.1.mk u) := hu.1.stronglyMeasurable_mk
  have huv : u =ᵐ[volume] hu.1.mk u := hu.1.ae_eq_mk
  have hvi : Integrable (hu.1.mk u) := hu.congr huv
  rw [approxDiscSet_congr_ae huv]
  have e : approxDiscSet (hu.1.mk u) = (⋂ ε : ℚ, ⋂ (_ : 0 < ε), ⋃ q : ℚ, ⋃ δ : ℚ, ⋃ (_ : 0 < δ),
      ⋂ r : ℚ, ⋂ (_ : 0 < r), ⋂ (_ : r < δ), {x | ballAvg (hu.1.mk u) x q r ≤ ε})ᶜ := by
    ext x
    rw [Set.mem_compl_iff]
    change (¬ ∃ z, HasApproxLimit (hu.1.mk u) x z) ↔ _
    rw [exists_hasApproxLimit_iff hvi]
    simp
  rw [e]
  refine MeasurableSet.compl (MeasurableSet.iInter fun ε ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun δ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_)
  exact measurableSet_le (measurable_ballAvg hvm _) measurable_const

end Measurability

end BV
