/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.BlowUp
import BV.GMT.HausdorffDensityVitali

/-!
# Federer's theorem: density `1/2` on the reduced boundary

## Main declarations

* `HasDensity t A x`: `A` has Lebesgue density `t` at `x`.
* `federer`: `∂*A ⊆ A^{1/2}`, and `A^{1/2} ∖ ∂*A` is `μH[n-1]`-null.

More precisely, for a measurable `A` with `1_A ∈ BV(Ω)`:
* every point of `∂*A` has Lebesgue density `1/2` (`hasDensity_half_of_mem_reducedBoundary`);
* the points of `Ω` that are neither of density `0` nor of density `1`, and are not in `∂*A`, form
  an `μH[n-1]`-null set (`hausdorff_null_essentialBoundary_sdiff`).
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- The density ratio `|A ∩ B_r(x)| / |B_r(x)|`. -/
def volRatio (A : Set E) (x : E) (r : ℝ) : ℝ :=
  (volume (A ∩ ball x r)).toReal / (volume (ball x r)).toReal

/-- `A` has Lebesgue density `t` at `x`. -/
def HasDensity (t : ℝ) (A : Set E) (x : E) : Prop :=
  Tendsto (volRatio A x) (𝓝[>] 0) (𝓝 t)

theorem continuous_volume_inter_ball [Nontrivial E] {S : Set E} (x : E) :
    Continuous fun r : ℝ ↦ (volume (S ∩ ball x r)).toReal := by
  refine continuous_iff_continuousAt.2 fun r₀ ↦ ?_
  set μ : Measure E := volume.restrict (S ∩ ball x (|r₀| + 1)) with hμ
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
  have hF : ∀ r : ℝ, r < |r₀| + 1 → (volume (S ∩ ball x r)).toReal =
      ∫ y, (ball x r).indicator (1 : E → ℝ) y ∂μ := by
    intro r hr
    rw [integral_indicator_one measurableSet_ball, hμ, Measure.real,
      Measure.restrict_apply measurableSet_ball]
    congr 2
    ext y
    simp only [mem_inter_iff, mem_ball]
    constructor
    · rintro ⟨hy, hyr⟩; exact ⟨hyr, hy, hyr.trans hr⟩
    · rintro ⟨hyr, hy, -⟩; exact ⟨hy, hyr⟩
  have hev : ∀ᶠ r in 𝓝 r₀, r < |r₀| + 1 := by
    refine (isOpen_Iio.mem_nhds ?_)
    simp only [mem_Iio]; linarith [le_abs_self r₀]
  have hcongr : (fun r : ℝ ↦ (volume (S ∩ ball x r)).toReal) =ᶠ[𝓝 r₀]
      fun r ↦ ∫ y, (ball x r).indicator (1 : E → ℝ) y ∂μ :=
    hev.mono fun r hr ↦ hF r hr
  refine ContinuousAt.congr ?_ hcongr.symm
  refine continuousAt_of_dominated (bound := fun _ ↦ 1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun r ↦
      (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
  · exact Eventually.of_forall fun r ↦ ae_of_all _ fun y ↦ by
      by_cases hy : y ∈ ball x r <;> simp [hy]
  · have hnull : μ (sphere x r₀) = 0 := by
      rw [hμ, Measure.restrict_apply isClosed_sphere.measurableSet]
      exact measure_mono_null inter_subset_left (Measure.addHaar_sphere _ _ _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    have hy' : dist y x ≠ r₀ := hy
    rcases lt_or_gt_of_ne hy' with h | h
    · have : ∀ᶠ r in 𝓝 r₀, (ball x r).indicator (1 : E → ℝ) y = 1 := by
        filter_upwards [Ioi_mem_nhds h] with r hr
        have hr' : dist y x < r := hr
        simp [mem_ball, hr']
      exact (continuousAt_const).congr (this.mono fun r hr ↦ hr.symm)
    · have : ∀ᶠ r in 𝓝 r₀, (ball x r).indicator (1 : E → ℝ) y = 0 := by
        filter_upwards [Iio_mem_nhds h] with r hr
        have hr' : r < dist y x := hr
        simp [mem_ball, not_lt.2 hr'.le]
      exact (continuousAt_const).congr (this.mono fun r hr ↦ hr.symm)

theorem volume_ball_toReal_pos [Nontrivial E] (x : E) {r : ℝ} (hr : 0 < r) :
    0 < (volume (ball x r)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne

theorem volRatio_nonneg (A : Set E) (x : E) (r : ℝ) : 0 ≤ volRatio A x r :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem volRatio_le_one (A : Set E) (x : E) {r : ℝ} (hr : 0 < r) [Nontrivial E] :
    volRatio A x r ≤ 1 := by
  rw [volRatio, div_le_one (volume_ball_toReal_pos x hr)]
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right)

theorem continuousOn_volRatio [Nontrivial E] (A : Set E) (x : E) :
    ContinuousOn (volRatio A x) (Ioi 0) := by
  refine (continuous_volume_inter_ball x).continuousOn.div
    (continuous_volume_inter_ball (S := univ) x |>.congr (fun r ↦ by simp)).continuousOn
    fun r hr ↦ (volume_ball_toReal_pos x hr).ne'

/-- If `x` has density neither `0` nor `1`, then `volRatio` stays in a band `[δ, 1-δ]` along a
sequence of radii tending to `0`. -/
theorem exists_band [Nontrivial E] {A : Set E} {x : E} (h0 : ¬ HasDensity 0 A x)
    (h1 : ¬ HasDensity 1 A x) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ᶠ r in 𝓝[>] (0 : ℝ), δ ≤ volRatio A x r ∧
      volRatio A x r ≤ 1 - δ := by
  have hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨ε₁, hε₁, hf₁⟩ : ∃ ε > 0, ∃ᶠ r in 𝓝[>] (0 : ℝ), ε ≤ volRatio A x r := by
    by_contra hcon
    push Not at hcon
    refine h0 (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
    have := hcon ε hε
    filter_upwards [this] with r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (volRatio_nonneg A x r)]
    exact hr
  obtain ⟨ε₂, hε₂, hf₂⟩ : ∃ ε > 0, ∃ᶠ r in 𝓝[>] (0 : ℝ), volRatio A x r ≤ 1 - ε := by
    by_contra hcon
    push Not at hcon
    refine h1 (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
    have := hcon ε hε
    filter_upwards [this, hfin] with r hr hr0
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [volRatio_le_one A x hr0])]
    linarith [hr]
  set δ := min (min ε₁ ε₂) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hε₁ hε₂) (by norm_num)
  have hδ1 : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨δ, hδ0, hδ3, ?_⟩
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨u, hu, hUsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
  obtain ⟨r, hr, hr1⟩ := (hf₁.and_eventually (Ioo_mem_nhdsGT hu)).exists
  obtain ⟨r', hr', hr2⟩ := (hf₂.and_eventually (Ioo_mem_nhdsGT hu)).exists
  by_cases hcase : volRatio A x r ≤ 1 - δ
  · exact ⟨r, hUsub hr1, hδ1.trans hr, hcase⟩
  · push Not at hcase
    have hsub : uIcc r' r ⊆ Ioi 0 := by
      intro s hs
      rcases mem_uIcc.1 hs with h | h
      · exact lt_of_lt_of_le hr2.1 h.1
      · exact lt_of_lt_of_le hr1.1 h.1
    have hmem : (1 - δ) ∈ uIcc (volRatio A x r') (volRatio A x r) := by
      rw [mem_uIcc]
      left
      exact ⟨by linarith, hcase.le⟩
    obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc
      ((continuousOn_volRatio A x).mono hsub) hmem
    have hsU : s ∈ Ioo 0 u := by
      rcases mem_uIcc.1 hs with h | h
      · exact ⟨lt_of_lt_of_le hr2.1 h.1, h.2.trans_lt hr1.2⟩
      · exact ⟨lt_of_lt_of_le hr1.1 h.1, h.2.trans_lt hr2.2⟩
    refine ⟨s, hUsub hsU, ?_, hsv.le⟩
    rw [hsv]; linarith

theorem volume_halfSpace_inter_ball [Nontrivial E] {ν : E →L[ℝ] ℝ} {e : E} (he : ν e = 1) :
    volume ({y : E | 0 < ν y} ∩ ball (0 : E) 1) = volume (ball (0 : E) 1) / 2 := by
  set H : Set E := {y | 0 < ν y} with hH
  set H' : Set E := {y | ν y < 0} with hH'
  have hHm : MeasurableSet H := (isOpen_lt continuous_const ν.continuous).measurableSet
  have hH'm : MeasurableSet H' := (isOpen_lt ν.continuous continuous_const).measurableSet
  have hneg : volume (H' ∩ ball (0 : E) 1) = volume (H ∩ ball (0 : E) 1) := by
    have : H' ∩ ball (0 : E) 1 = (fun y : E ↦ -y) ⁻¹' (H ∩ ball (0 : E) 1) := by
      ext y; simp [hH, hH', mem_ball]
    rw [this]
    exact Measure.measure_preimage_neg _ _
  have hdis : Disjoint (H ∩ ball (0 : E) 1) (H' ∩ ball (0 : E) 1) := by
    refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
    have h1 : 0 < ν y := hy.1
    have h2 : ν y < 0 := hy'.1
    linarith
  have hlow : volume (H ∩ ball (0 : E) 1) + volume (H' ∩ ball (0 : E) 1) ≤
      volume (ball (0 : E) 1) := by
    rw [← measure_union hdis (hH'm.inter measurableSet_ball)]
    exact measure_mono (union_subset inter_subset_right inter_subset_right)
  have hup : volume (ball (0 : E) 1) ≤ volume (H ∩ ball (0 : E) 1) +
      volume (H' ∩ ball (0 : E) 1) := by
    have hcov : ball (0 : E) 1 ⊆ (H ∩ ball (0 : E) 1) ∪ (H' ∩ ball (0 : E) 1) ∪
        {y : E | ν y = 0} := by
      intro y hy
      rcases lt_trichotomy (ν y) 0 with h | h | h
      · exact Or.inl (Or.inr ⟨h, hy⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨h, hy⟩)
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    rw [volume_hyperplane_eq_zero ν e he 0, add_zero]
    exact measure_union_le _ _
  rw [hneg] at hlow hup
  have : volume (ball (0 : E) 1) = 2 * volume (H ∩ ball (0 : E) 1) := by
    rw [two_mul]; exact le_antisymm hup hlow
  exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2 this.symm

/-- Every point of the reduced boundary is a point of density `1/2`. -/
theorem hasDensity_half_of_mem_reducedBoundary {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    HasDensity (1 / 2) A x := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set ν := reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x with hν
  obtain ⟨e, he⟩ := exists_apply_eq_one_of_ne_zero ν (by
    intro h; have := norm_reducedNormal hx; rw [← hν, h, norm_zero] at this; exact zero_ne_one this)
  set H : Set E := {y | 0 < ν y} with hH
  have hs := blowup_tendsto_halfSpace hA hf hx hp 1
  -- the ratio equals the normalized blow-up volume in `B₁`
  have hratio : ∀ r : ℝ, 0 < r → volRatio A x r =
      (volume (blowupSet A x r ∩ ball (0 : E) 1)).toReal / (volume (ball (0 : E) 1)).toReal := by
    intro r hr
    have h1 := volume_blowupSet_inter_ball (A := A) x hr 1
    have hn : (volume (ball x r)).toReal =
        r ^ Module.finrank ℝ E * (volume (ball (0 : E) 1)).toReal := by
      rw [Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    have h2 : (volume (A ∩ ball x r)).toReal = r ^ Module.finrank ℝ E *
        (volume (blowupSet A x r ∩ ball (0 : E) 1)).toReal := by
      rw [h1, mul_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    rw [volRatio, h2, hn, mul_div_mul_left _ _ (by positivity)]
  have hb : 0 < (volume (ball (0 : E) 1)).toReal := volume_ball_toReal_pos 0 one_pos
  have hfin : ∀ S : Set E, volume (S ∩ ball (0 : E) 1) ≠ ∞ := fun S ↦
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hd := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
  rw [ENNReal.toReal_zero] at hd
  have hkey : Tendsto (fun r : ℝ ↦ (volume (blowupSet A x r ∩ ball (0 : E) 1)).toReal)
      (𝓝[>] 0) (𝓝 (volume (H ∩ ball (0 : E) 1)).toReal) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun r ↦ dist_nonneg) (fun r ↦ ?_) hd
    set X := blowupSet A x r
    have hS : (symmDiff X H ∩ ball (0 : E) 1) = symmDiff X H ∩ ball (0 : E) 1 := rfl
    have h1 : volume (X ∩ ball (0 : E) 1) ≤ volume (H ∩ ball (0 : E) 1) +
        volume (symmDiff X H ∩ ball (0 : E) 1) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro y ⟨hy, hb'⟩
      by_cases hyH : y ∈ H
      · exact Or.inl ⟨hyH, hb'⟩
      · exact Or.inr ⟨Or.inl ⟨hy, hyH⟩, hb'⟩
    have h2 : volume (H ∩ ball (0 : E) 1) ≤ volume (X ∩ ball (0 : E) 1) +
        volume (symmDiff X H ∩ ball (0 : E) 1) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro y ⟨hy, hb'⟩
      by_cases hyX : y ∈ X
      · exact Or.inl ⟨hyX, hb'⟩
      · exact Or.inr ⟨Or.inr ⟨hy, hyX⟩, hb'⟩
    have hd' := hfin (symmDiff X H)
    have h1' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin H, hd'⟩) h1
    have h2' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin X, hd'⟩) h2
    rw [ENNReal.toReal_add (hfin H) hd'] at h1'
    rw [ENNReal.toReal_add (hfin X) hd'] at h2'
    simp only [Function.comp_apply]
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hlim := hkey.div_const (volume (ball (0 : E) 1)).toReal
  have hval : (volume (H ∩ ball (0 : E) 1)).toReal / (volume (ball (0 : E) 1)).toReal = 1 / 2 := by
    rw [volume_halfSpace_inter_ball he, ENNReal.toReal_div]
    simp only [ENNReal.toReal_ofNat]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hratio r hr).symm

/-- Quantitative lower bound for the perimeter in balls where both `A` and its complement have
proportion at least `δ`. The constant does not depend on the set `A`. -/
theorem exists_varMeasure_lower_of_band (Ω : Opens E) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Set E}, MeasurableSet A →
      MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)) → ∀ (x : E) (r δ : ℝ), 0 < δ → 0 < r →
      ball x r ⊆ (Ω : Set E) → δ ≤ volRatio A x r → volRatio A x r ≤ 1 - δ →
      c * δ ^ (1 / (p : ℝ)) * r ^ (Module.finrank ℝ E - 1) ≤
        (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set n := Module.finrank ℝ E with hn
  have hnpos : 0 < n := by exact_mod_cast hp.pos
  have hsum : (n : ℝ)⁻¹ + (p : ℝ)⁻¹ = 1 := by simpa using hp.coe.inv_add_inv_eq_one
  set q : ℝ := 1 / (p : ℝ) with hq
  have hnq : (n : ℝ) * q = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnpos, hq, one_div]
    have : (p : ℝ)⁻¹ = 1 - (n : ℝ)⁻¹ := by linarith
    rw [this]; field_simp; simp
  obtain ⟨Cr, hCr, hiso⟩ := exists_isoperimetric_real Ω hp
  set ω : ℝ := (volume (ball (0 : E) 1)).toReal with hω
  have hω0 : 0 < ω := volume_ball_toReal_pos 0 one_pos
  refine ⟨ω ^ q / Cr, by positivity, fun {A} hA hf x r δ hδ hr hball h1 h2 ↦ ?_⟩
  have hw : (volume (ball x r)).toReal = r ^ n * ω := by
    rw [Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hw0 : 0 < (volume (ball x r)).toReal := volume_ball_toReal_pos x hr
  set w := (volume (ball x r)).toReal with hwdef
  set u := (volume (A ∩ ball x r)).toReal with hu
  have hrat : volRatio A x r = u / w := rfl
  have hu1 : δ * w ≤ u := by
    rw [hrat, le_div_iff₀ hw0] at h1; exact h1
  have hu2 : u ≤ (1 - δ) * w := by
    rw [hrat, div_le_iff₀ hw0] at h2; exact h2
  have hdiff : (volume (ball x r \ A)).toReal = w - u := by
    have := measure_inter_add_sdiff (μ := volume) (ball x r) hA
    rw [inter_comm] at this
    have h3 := congrArg ENNReal.toReal this
    rw [ENNReal.toReal_add ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne] at h3
    linarith
  have hmin : δ * w ≤ min u (volume (ball x r \ A)).toReal := by
    rw [hdiff]; exact le_min hu1 (by nlinarith)
  have hI := hiso hA hf x r hr hball
  have h4 : (δ * w) ^ q ≤ Cr * (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal :=
    (Real.rpow_le_rpow (by positivity) hmin (by positivity)).trans hI
  have h5 : (δ * w) ^ q = δ ^ q * ω ^ q * r ^ (n - 1) := by
    rw [Real.mul_rpow hδ.le hw0.le, hw, Real.mul_rpow (by positivity) hω0.le,
      ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, hnq, Real.rpow_natCast]
    ring
  rw [h5] at h4
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hCr]
  linarith

/-- **Federer's theorem (null set part)**: up to an `μH[n-1]`-null set, every point of `Ω` that is
neither of density `0` nor of density `1` lies in the reduced boundary. -/
theorem hausdorff_null_essentialBoundary_sdiff {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
      ({x | x ∈ (Ω : Set E) ∧ ¬ HasDensity 0 A x ∧ ¬ HasDensity 1 A x} \
        reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k := Module.finrank ℝ E - 1 with hk
  set f : E → ℝ := A.indicator fun _ ↦ (1 : ℝ) with hfdef
  set Z : Set E := {x | x ∈ (Ω : Set E) ∧ ¬ HasDensity 0 A x ∧ ¬ HasDensity 1 A x} \
    reducedBoundary Ω f with hZ
  obtain ⟨c, hc, hlow⟩ := exists_varMeasure_lower_of_band Ω hp
  set q : ℝ := 1 / (p : ℝ) with hq
  set Zj : ℕ → Set E := fun j ↦ {x | x ∈ Z ∧ ∃ᶠ r in 𝓝[>] (0 : ℝ),
    1 / ((j : ℝ) + 1) ≤ volRatio A x r ∧ volRatio A x r ≤ 1 - 1 / ((j : ℝ) + 1)} with hZj
  have hcov : Z ⊆ ⋃ j, Zj j := by
    intro x hx
    obtain ⟨δ, hδ0, -, hfr⟩ := exists_band hx.1.2.1 hx.1.2.2
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ0
    exact mem_iUnion.2 ⟨j, hx, hfr.mono fun r hr ↦ ⟨hj.le.trans hr.1, by linarith [hr.2]⟩⟩
  have hnull : varPush Ω f {y | ¬ (y ∈ reducedBoundary Ω f ∧ reducedNormal Ω f y = polarExt Ω f y)}
      = 0 := ae_iff.1 hf.ae_mem_reducedBoundary_varPush
  refine measure_mono_null hcov (measure_iUnion_null fun j ↦ ?_)
  set δ : ℝ := 1 / ((j : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hvZ : varPush Ω f (Zj j) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) hnull
    exact fun h ↦ hy.1.2 h.1
  set t : ℝ≥0∞ := ENNReal.ofReal (c * δ ^ q / 2 ^ k) with ht
  have ht0 : t ≠ 0 := by
    rw [ht, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hdens : ∀ x ∈ Zj j, ∃ᶠ r in 𝓝[>] (0 : ℝ),
      t * ENNReal.ofReal (2 * r) ^ k ≤ varPush Ω f (closedBall x r) := by
    intro x hx
    obtain ⟨R, hRpos, hR⟩ := exists_closedBall_subset_opens hx.1.1.1
    refine (hx.2.and_eventually (Ioo_mem_nhdsGT hRpos)).mono fun r hr ↦ ?_
    obtain ⟨⟨hl, hu⟩, hr0, hrR⟩ := hr
    have hball : ball x r ⊆ (Ω : Set E) :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall hrR.le).trans hR)
    have h1 := hlow hA hf x r δ hδ0 hr0 hball hl hu
    have h2 : ENNReal.ofReal (c * δ ^ q * r ^ k) ≤ varPush Ω f (closedBall x r) := by
      calc ENNReal.ofReal (c * δ ^ q * r ^ k)
          ≤ ENNReal.ofReal (varMeasure Ω f (ball x r)).toReal := ENNReal.ofReal_le_ofReal h1
        _ = varMeasure Ω f (ball x r) := ENNReal.ofReal_toReal (measure_ne_top _ _)
        _ = varPush Ω f (ball x r) := varMeasure_eq_varPush f measurableSet_ball
        _ ≤ varPush Ω f (closedBall x r) := measure_mono ball_subset_closedBall
    have h3 : t * ENNReal.ofReal (2 * r) ^ k = ENNReal.ofReal (c * δ ^ q * r ^ k) := by
      rw [ht, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]; field_simp
    rw [h3]; exact h2
  have hle := HausdorffDensity.hausdorffMeasure_mul_le_vitali (varPush Ω f) k (Zj j) t hdens
  rw [hvZ, mul_zero] at hle
  exact (mul_eq_zero.1 (le_antisymm hle bot_le)).resolve_left ht0

theorem not_hasDensity_zero_of_half {A : Set E} {x : E} (h : HasDensity (1 / 2) A x) :
    ¬ HasDensity 0 A x := fun h0 ↦ by
  have := tendsto_nhds_unique h h0; norm_num at this

theorem not_hasDensity_one_of_half {A : Set E} {x : E} (h : HasDensity (1 / 2) A x) :
    ¬ HasDensity 1 A x := fun h1 ↦ by
  have := tendsto_nhds_unique h h1; norm_num at this

/-- **Federer's theorem**: `∂*A ⊆ A^{1/2}`, and `A^{1/2} ∖ ∂*A` is `μH[n-1]`-null. -/
theorem federer {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) ⊆
        {x | x ∈ (Ω : Set E) ∧ HasDensity (1 / 2) A x} ∧
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
        ({x | x ∈ (Ω : Set E) ∧ HasDensity (1 / 2) A x} \
          reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) = 0 := by
  refine ⟨fun x hx ↦ ⟨hx.1, hasDensity_half_of_mem_reducedBoundary hA hf hx hp⟩, ?_⟩
  refine measure_mono_null (fun x hx ↦ ?_) (hausdorff_null_essentialBoundary_sdiff hA hf hp)
  exact ⟨⟨hx.1.1, not_hasDensity_zero_of_half hx.1.2, not_hasDensity_one_of_half hx.1.2⟩, hx.2⟩

end BV
