/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Fine.Normals
import BV.Vector.ApproxLimit

/-!
# The jump set of a vector-valued function

`x` is an approximate jump point of `u : E → F` if there are `a ≠ b` in `F` and a unit covector `ν`
such that `u` has the limit `a` on the half balls `{ν(y - x) > 0}` and `b` on `{ν(y - x) < 0}`,
in the `L¹` sense. The triple `(a, b, ν)` is unique up to the change to `(b, a, -ν)`.

## Main declarations

* `HasApproxLimitHalfVec`, `IsApproxJump`, `jumpSetVec`.
* `HasApproxLimitHalfVec.comp_lipschitz`, `.add`, `hasApproxLimitHalfVec_of_vcomp`.
* `IsApproxJump.unique`: uniqueness up to the sign.
* `upperTrace`, `lowerTrace`, `jumpNormal`: a choice of `(u⁺, u⁻, ν_u)`;
  `IsApproxJump.eq_jumpTriple`: any jump triple is this one up to sign.
* `HasApproxLimitVec.unique`: uniqueness of the approximate limit.
* `mem_jumpSet_iff_exists_isApproxJump`: the scalar jump set `jumpSet` in terms of `IsApproxJump`.
* `IntegrableNear.tendsto_setLAverage_iff`: averages in `[0, ∞]` and Bochner averages.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] {G : Type*} [NormedAddCommGroup G]

namespace BV

/-- `z` is the approximate limit of `u` at `x` on the half ball determined by `ν`. -/
def HasApproxLimitHalfVec (u : E → F) (x : E) (ν : E →L[ℝ] ℝ) (z : F) : Prop :=
  Tendsto (fun r : ℝ ↦ ⨍ y in halfBall x ν r, ‖u y - z‖) (𝓝[>] 0) (𝓝 0)

theorem hasApproxLimitHalfVec_iff {u : E → ℝ} {x : E} {ν : E →L[ℝ] ℝ} {z : ℝ} :
    HasApproxLimitHalfVec u x ν z ↔ HasApproxLimitHalf u x ν z := Iff.rfl

/-- `u` is integrable on small balls around `x`. -/
def IntegrableNear (u : E → F) (x : E) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn u (closedBall x r)

theorem integrableNear_of_mem {u : E → F} (hu : IntegrableOn u Ω) {x : E} (hx : x ∈ (Ω : Set E)) :
    IntegrableNear u x := by
  obtain ⟨R, hR, hRΩ⟩ := exists_closedBall_subset_opens hx
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  exact hu.mono_set ((closedBall_subset_closedBall hr.2.le).trans hRΩ)

theorem halfBall_subset (x : E) (ν : E →L[ℝ] ℝ) (r : ℝ) : halfBall x ν r ⊆ closedBall x r :=
  inter_subset_left

theorem integrableOn_norm_sub_closedBall {u : E → F} {x : E} {r : ℝ}
    (hu : IntegrableOn u (closedBall x r)) (z : F) :
    IntegrableOn (fun y ↦ ‖u y - z‖) (closedBall x r) :=
  (hu.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm

theorem setAverage_norm_nonneg (u : E → F) (z : F) (S : Set E) : 0 ≤ ⨍ y in S, ‖u y - z‖ := by
  rw [setAverage_eq]
  exact smul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)

/-- For `u` integrable near `x` and sets `S r ⊆ B_r(x)`, the averages `⨍⁻_{S r} ‖u - z‖ₑ` in
`[0, ∞]` tend to `0` iff the Bochner averages `⨍_{S r} ‖u - z‖` do. -/
theorem IntegrableNear.tendsto_setLAverage_iff {u : E → F} {x : E} (hu : IntegrableNear u x)
    {S : ℝ → Set E} (hS : ∀ r, S r ⊆ closedBall x r) (z : F) :
    Tendsto (fun r ↦ ⨍⁻ y in S r, ‖u y - z‖ₑ) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun r ↦ ⨍ y in S r, ‖u y - z‖) (𝓝[>] 0) (𝓝 0) := by
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ⨍⁻ y in S r, ‖u y - z‖ₑ = ENNReal.ofReal (⨍ y in S r, ‖u y - z‖) := by
    filter_upwards [hu] with r hr
    have hi : IntegrableOn (fun y ↦ ‖u y - z‖) (S r) :=
      (integrableOn_norm_sub_closedBall hr z).mono_set (hS r)
    rw [ofReal_setAverage hi (ae_of_all _ fun y ↦ norm_nonneg _), setLAverage_eq]
    simp_rw [ofReal_norm]
  constructor
  · intro h
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h2
    refine h2.congr' ?_
    filter_upwards [heq] with r hr
    rw [Function.comp_apply, hr, ENNReal.toReal_ofReal (setAverage_norm_nonneg u z (S r))]
  · intro h
    have h2 := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at h2
    exact h2.congr' (heq.mono fun r hr ↦ hr.symm)

/-- **Uniqueness of the approximate limit** of a function integrable near `x`. -/
theorem HasApproxLimitVec.unique {u : E → F} {x : E} (hu : IntegrableNear u x) {z z' : F}
    (hz : HasApproxLimitVec u x z) (hz' : HasApproxLimitVec u x z') : z = z' := by
  have hlim := hz.add hz'
  rw [add_zero] at hlim
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖z - z'‖ ≤
      (⨍ y in closedBall x r, ‖u y - z‖) + ⨍ y in closedBall x r, ‖u y - z'‖ := by
    filter_upwards [hu, self_mem_nhdsWithin] with r hr hr0
    have h0 : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr0).ne'
    have h1 : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    have hi1 := integrableOn_norm_sub_closedBall hr z
    have hi2 := integrableOn_norm_sub_closedBall hr z'
    calc ‖z - z'‖ = ⨍ _ in closedBall x r, ‖z - z'‖ := (setAverage_const h0 h1 _).symm
      _ ≤ ⨍ y in closedBall x r, (‖u y - z‖ + ‖u y - z'‖) := by
          rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left (integral_mono (integrableOn_const h1)
            (hi1.add hi2) fun y ↦ ?_) (inv_nonneg.2 measureReal_nonneg)
          calc ‖z - z'‖ = ‖(u y - z') - (u y - z)‖ := by congr 1; abel
            _ ≤ ‖u y - z'‖ + ‖u y - z‖ := norm_sub_le _ _
            _ = ‖u y - z‖ + ‖u y - z'‖ := add_comm _ _
      _ = _ := by
          rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hi1 hi2, smul_add]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto hlim hle))

/-- A Lipschitz function preserves limits on half balls. -/
theorem HasApproxLimitHalfVec.comp_lipschitz {u : E → F} {x : E} (hu : IntegrableNear u x)
    {ν : E →L[ℝ] ℝ} {z : F} (hz : HasApproxLimitHalfVec u x ν z) {φ : F → G} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) : HasApproxLimitHalfVec (φ ∘ u) x ν (φ z) := by
  refine squeeze_zero' (Eventually.of_forall fun r ↦ setAverage_norm_nonneg _ _ _) ?_
    (by simpa using hz.const_mul (K : ℝ))
  filter_upwards [hu] with r hr
  have hI := ((integrableOn_norm_sub_closedBall hr z).mono_set (halfBall_subset x ν r)).const_mul
    (K : ℝ)
  have hle : ∀ y, ‖(φ ∘ u) y - φ z‖ ≤ K * ‖u y - z‖ := fun y ↦ by
    simpa [dist_eq_norm] using hφ.dist_le_mul (u y) z
  calc ⨍ y in halfBall x ν r, ‖(φ ∘ u) y - φ z‖
      ≤ ⨍ y in halfBall x ν r, (K : ℝ) * ‖u y - z‖ := by
        refine setAverage_mono' (Integrable.mono' hI ?_ (ae_of_all _ fun y ↦ ?_)) hI hle
        · exact ((hφ.continuous.comp_aestronglyMeasurable
            (hr.mono_set (halfBall_subset x ν r)).1).sub aestronglyMeasurable_const).norm
        · rw [norm_norm]; exact hle y
    _ = (K : ℝ) * ⨍ y in halfBall x ν r, ‖u y - z‖ := by
        rw [setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]; ring

theorem HasApproxLimitHalfVec.add {u w : E → F} {x : E} (hu : IntegrableNear u x)
    (hw : IntegrableNear w x) {ν : E →L[ℝ] ℝ} {a b : F} (ha : HasApproxLimitHalfVec u x ν a)
    (hb : HasApproxLimitHalfVec w x ν b) : HasApproxLimitHalfVec (u + w) x ν (a + b) := by
  refine squeeze_zero' (Eventually.of_forall fun r ↦ setAverage_norm_nonneg _ _ _) ?_
    (by simpa using Tendsto.add ha hb)
  filter_upwards [hu, hw] with r hr hr'
  have h1 := (integrableOn_norm_sub_closedBall hr a).mono_set (halfBall_subset x ν r)
  have h2 := (integrableOn_norm_sub_closedBall hr' b).mono_set (halfBall_subset x ν r)
  rw [← setAverage_add' h1 h2]
  refine setAverage_mono' ((integrableOn_norm_sub_closedBall (hr.add hr') _).mono_set
    (halfBall_subset x ν r)) (h1.add h2) fun y ↦ ?_
  calc ‖(u + w) y - (a + b)‖ = ‖(u y - a) + (w y - b)‖ := by
        rw [Pi.add_apply]; congr 1; abel
    _ ≤ _ := norm_add_le _ _

theorem HasApproxLimitVec.half {u : E → F} {x : E} (hu : IntegrableNear u x) {z : F}
    (hz : HasApproxLimitVec u x z) {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) :
    HasApproxLimitHalfVec u x ν z := by
  refine squeeze_zero' (Eventually.of_forall fun r ↦ setAverage_norm_nonneg _ _ _) ?_
    (by simpa using hz.const_mul 2)
  filter_upwards [hu, self_mem_nhdsWithin] with r hr hr0
  exact setAverage_halfBall_le (fun y ↦ norm_nonneg _) hν x hr0
    (integrableOn_norm_sub_closedBall hr z)

/-- If the limits on the two half balls agree, there is an approximate limit. -/
theorem HasApproxLimitHalfVec.hasApproxLimitVec {u : E → F} {x : E} (hu : IntegrableNear u x)
    {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) {z : F} (h1 : HasApproxLimitHalfVec u x ν z)
    (h2 : HasApproxLimitHalfVec u x (-ν) z) : HasApproxLimitVec u x z := by
  have hlim : Tendsto (fun r : ℝ ↦ ((⨍ y in halfBall x ν r, ‖u y - z‖) +
      ⨍ y in halfBall x (-ν) r, ‖u y - z‖) / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Tendsto.add h1 h2).div_const 2
  refine hlim.congr' ?_
  filter_upwards [hu, self_mem_nhdsWithin] with r hr hr0
  have hI := integrableOn_norm_sub_closedBall hr z
  have hd : Disjoint (halfBall x ν r) (halfBall x (-ν) r) := by
    refine Set.disjoint_left.2 fun y h1 h2 ↦ ?_
    have h3 := h1.2; have h4 := h2.2
    simp only [mem_ofPred_eq, neg_apply] at h3 h4
    linarith
  have hsub : halfBall x ν r ∪ halfBall x (-ν) r ⊆ closedBall x r :=
    union_subset (halfBall_subset _ _ _) (halfBall_subset _ _ _)
  have hae : (halfBall x ν r ∪ halfBall x (-ν) r : Set E) =ᵐ[volume] closedBall x r := by
    refine ae_eq_of_subset_of_measure_ge hsub (le_of_eq ?_)
      ((measurableSet_halfBall x ν r).union (measurableSet_halfBall x (-ν) r)).nullMeasurableSet
      measure_closedBall_lt_top.ne
    rw [measure_union hd (measurableSet_halfBall x (-ν) r), volume_halfBall_add hν]
  have hV : volume.real (closedBall x r) = 2 * volume.real (halfBall x ν r) := by
    rw [measureReal_def, ← two_mul_volume_halfBall hν x r, ENNReal.toReal_mul]; rfl
  have hV' : volume.real (halfBall x (-ν) r) = volume.real (halfBall x ν r) := by
    rw [measureReal_def, volume_halfBall_neg]; rfl
  rw [setAverage_eq, setAverage_eq, setAverage_eq, ← setIntegral_congr_set hae,
    setIntegral_union hd (measurableSet_halfBall x (-ν) r) (hI.mono_set (halfBall_subset _ _ _))
      (hI.mono_set (halfBall_subset _ _ _)), hV, hV', smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_inv]
  ring

/-- If the half spaces `{ν > 0}` and `{μ > 0}` intersect, the limits on the half balls agree. -/
theorem HasApproxLimitHalfVec.eq_of_pos {u : E → F} {x : E} (hu : IntegrableNear u x)
    {ν μ : E →L[ℝ] ℝ} {a b : F} (ha : HasApproxLimitHalfVec u x ν a)
    (hb : HasApproxLimitHalfVec u x μ b) {y : E} (h1 : 0 < ν y) (h2 : 0 < μ y) : a = b := by
  have hν : ν ≠ 0 := by rintro rfl; simp at h1
  have hμ : μ ≠ 0 := by rintro rfl; simp at h2
  have hnt : Nontrivial E := ⟨y, 0, by rintro rfl; simp at h1⟩
  set A : Set E := {z | 0 < μ (z - x)} with hA
  set V := volume.real (halfBall (0 : E) ν 1) with hV
  have hV0 : 0 < V := volume_halfBall_zero_one_toReal_pos hν
  set W : Set E := {z | 0 < μ z} ∩ halfBall 0 ν 1 with hW
  have hWpos : 0 < volume.real W := by
    refine ENNReal.toReal_pos (ne_of_gt ?_)
      ((measure_mono inter_subset_right).trans_lt (volume_halfBall_ne_top ν 0 1).lt_top).ne
    have hopen : IsOpen ({z | 0 < μ z} ∩ ({z | 0 < ν z} ∩ ball (0 : E) 1)) :=
      (isOpen_lt continuous_const μ.continuous).inter
        ((isOpen_lt continuous_const ν.continuous).inter isOpen_ball)
    have hy0 : y ≠ 0 := by rintro rfl; simp at h1
    have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
    refine (hopen.measure_pos volume ⟨(2 * ‖y‖)⁻¹ • y, ?_, ?_, ?_⟩).trans_le (measure_mono ?_)
    · simp only [mem_ofPred_eq, map_smul, smul_eq_mul]; positivity
    · simp only [mem_ofPred_eq, map_smul, smul_eq_mul]; positivity
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, norm_mul, norm_norm, Real.norm_ofNat]
      field_simp; norm_num
    · rintro z ⟨hz1, hz2, hz3⟩
      exact ⟨hz1, ball_subset_closedBall hz3, by simpa using hz2⟩
  have hVr : ∀ r : ℝ, 0 < r → 0 < volume.real (halfBall x ν r) ∧
      volume.real (halfBall x μ r) = volume.real (halfBall x ν r) ∧
      volume.real (A ∩ halfBall x ν r) = volume.real W / V * volume.real (halfBall x ν r) := by
    intro r hr
    have hc := measure_closedBall_pos volume x hr
    have e1 := two_mul_volume_halfBall hν x r
    have e2 := two_mul_volume_halfBall hμ x r
    have hp : 0 < volume.real (halfBall x ν r) := by
      refine ENNReal.toReal_pos (fun h0 ↦ ?_) (volume_halfBall_ne_top ν x r)
      rw [h0, mul_zero] at e1; exact hc.ne e1
    refine ⟨hp, ?_, ?_⟩
    · have e3 := congrArg ENNReal.toReal (e2.trans e1.symm)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at e3
      simp only [measureReal_def]; linarith
    · have h := toReal_volume_halfBall_ratio (ν := ν) A x hr
      have hb : blowupSet A x r = {z | 0 < μ z} := by
        ext z
        change 0 < μ (x + r • z - x) ↔ 0 < μ z
        rw [add_sub_cancel_left, map_smul, smul_eq_mul, mul_pos_iff_of_pos_left hr]
      rw [hb] at h
      exact (div_eq_iff hp.ne').1 h
  have hlim : Tendsto (fun r : ℝ ↦ (⨍ z in halfBall x ν r, ‖u z - a‖) +
      ⨍ z in halfBall x μ r, ‖u z - b‖) (𝓝[>] 0) (𝓝 0) := by simpa using Tendsto.add ha hb
  have hle : ‖a - b‖ * (volume.real W / V) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hu, self_mem_nhdsWithin] with r hr hr0
    obtain ⟨hp, hμν, hAr⟩ := hVr r hr0
    have hAm : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
    have hm := hAm.inter (measurableSet_halfBall x ν r)
    have hfin : volume (A ∩ halfBall x ν r) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (volume_halfBall_ne_top ν x r).lt_top).ne
    have hs1 : A ∩ halfBall x ν r ⊆ halfBall x ν r := inter_subset_right
    have hs2 : A ∩ halfBall x ν r ⊆ halfBall x μ r := fun z hz ↦ ⟨hz.2.1, hz.1⟩
    have hIa := integrableOn_norm_sub_closedBall hr a
    have hIb := integrableOn_norm_sub_closedBall hr b
    have key : ‖a - b‖ * volume.real (A ∩ halfBall x ν r) ≤
        (∫ z in halfBall x ν r, ‖u z - a‖) + ∫ z in halfBall x μ r, ‖u z - b‖ := by
      calc ‖a - b‖ * volume.real (A ∩ halfBall x ν r)
          = ∫ _ in A ∩ halfBall x ν r, ‖a - b‖ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in A ∩ halfBall x ν r, (‖u z - a‖ + ‖u z - b‖) := by
            refine setIntegral_mono_on (integrableOn_const hfin)
              ((hIa.mono_set (hs1.trans (halfBall_subset _ _ _))).add
                (hIb.mono_set (hs1.trans (halfBall_subset _ _ _)))) hm fun z _ ↦ ?_
            calc ‖a - b‖ = ‖(u z - b) - (u z - a)‖ := by congr 1; abel
              _ ≤ ‖u z - b‖ + ‖u z - a‖ := norm_sub_le _ _
              _ = _ := add_comm _ _
        _ = (∫ z in A ∩ halfBall x ν r, ‖u z - a‖) + ∫ z in A ∩ halfBall x ν r, ‖u z - b‖ :=
            integral_add (hIa.mono_set (hs1.trans (halfBall_subset _ _ _)))
              (hIb.mono_set (hs1.trans (halfBall_subset _ _ _)))
        _ ≤ _ := add_le_add
            (setIntegral_mono_set (hIa.mono_set (halfBall_subset _ _ _))
              (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hs1))
            (setIntegral_mono_set (hIb.mono_set (halfBall_subset _ _ _))
              (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hs2))
    rw [hAr, ← mul_assoc] at key
    rw [setAverage_eq, setAverage_eq, hμν, smul_eq_mul, smul_eq_mul, ← mul_add,
      inv_mul_eq_div, le_div_iff₀ hp]
    exact key
  have h0 : ‖a - b‖ ≤ 0 := by
    by_contra h
    exact absurd hle (not_le.2 (mul_pos (not_le.1 h) (div_pos hWpos hV0)))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-! ### Jump points -/

/-- `x` is an approximate jump point of `u` with one-sided limits `a`, `b` and normal `ν`. -/
structure IsApproxJump (u : E → F) (x : E) (a b : F) (ν : E →L[ℝ] ℝ) : Prop where
  norm_eq : ‖ν‖ = 1
  ne : a ≠ b
  pos : HasApproxLimitHalfVec u x ν a
  neg : HasApproxLimitHalfVec u x (-ν) b

theorem ne_zero_of_norm_eq_one {ν : E →L[ℝ] ℝ} (h : ‖ν‖ = 1) : ν ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [h])

theorem IsApproxJump.swap {u : E → F} {x : E} {a b : F} {ν : E →L[ℝ] ℝ}
    (h : IsApproxJump u x a b ν) : IsApproxJump u x b a (-ν) :=
  ⟨(norm_neg ν).trans h.1, h.2.symm, h.4, by rw [neg_neg]; exact h.3⟩

/-- **The triple `(u⁺, u⁻, ν_u)` is unique up to the change to `(u⁻, u⁺, -ν_u)`.** -/
theorem IsApproxJump.unique {u : E → F} {x : E} (hu : IntegrableNear u x) {a b a' b' : F}
    {ν μ : E →L[ℝ] ℝ} (h : IsApproxJump u x a b ν) (h' : IsApproxJump u x a' b' μ) :
    (a = a' ∧ b = b' ∧ ν = μ) ∨ (a = b' ∧ b = a' ∧ ν = -μ) := by
  have key : ∀ {c d c' d' : F} {μ' : E →L[ℝ] ℝ}, IsApproxJump u x c d μ' →
      IsApproxJump u x c' d' μ' → c = c' ∧ d = d' := fun {c d c' d' μ'} h1 h2 ↦ by
    obtain ⟨y, hy⟩ := exists_apply_eq_one_of_ne_zero μ' (ne_zero_of_norm_eq_one h1.1)
    have hy' : 0 < (-μ') (-y) := by simp [hy]
    exact ⟨h1.3.eq_of_pos hu h2.3 (y := y) (by simp [hy]) (by simp [hy]),
      h1.4.eq_of_pos hu h2.4 hy' hy'⟩
  by_cases h1 : ∀ y, 0 < ν y → 0 ≤ μ y
  · left
    obtain rfl := eq_of_forall_pos_nonneg h.1 h'.1 h1
    exact ⟨(key h h').1, (key h h').2, rfl⟩
  by_cases h2 : ∀ y, 0 < ν y → 0 ≤ (-μ) y
  · right
    obtain rfl := eq_of_forall_pos_nonneg h.1 h'.swap.1 h2
    exact ⟨(key h h'.swap).1, (key h h'.swap).2, rfl⟩
  exfalso
  push Not at h1 h2
  obtain ⟨y, hy1, hy2⟩ := h1
  obtain ⟨z, hz1, hz2⟩ := h2
  refine h'.2 ?_
  rw [← h.3.eq_of_pos hu h'.4 hy1 (by simpa using hy2), ← h.3.eq_of_pos hu h'.3 hz1 (by
    simpa using hz2)]

/-- The set of approximate jump points. -/
def jumpSetVec (u : E → F) : Set E := {x | ∃ a b ν, IsApproxJump u x a b ν}

/-- The scalar definition agrees with the one in `JumpSet`. -/
theorem jumpSetVec_subset_jumpSet (u : E → ℝ) : jumpSetVec u ⊆ jumpSet u := by
  rintro x ⟨a, b, ν, h⟩
  exact ⟨ν, ne_zero_of_norm_eq_one h.1, a, b, h.2, h.3, h.4⟩

/-- The jump set consists of the jump points `IsApproxJump` (with a unit normal). -/
theorem mem_jumpSet_iff_exists_isApproxJump {f : E → ℝ} {x : E} :
    x ∈ jumpSet f ↔ ∃ a b ν, IsApproxJump f x a b ν := by
  constructor
  · rintro ⟨ν, hν, a, b, hab, ha, hb⟩
    have hc : 0 < ‖ν‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hν)
    refine ⟨a, b, ‖ν‖⁻¹ • ν, norm_smul_inv_norm hν, hab, ?_, ?_⟩
    · simp only [hasApproxLimitHalfVec_iff, HasApproxLimitHalf, halfBall_smul x ν hc]
      exact ha
    · simp only [hasApproxLimitHalfVec_iff, HasApproxLimitHalf, ← smul_neg, halfBall_smul x _ hc]
      exact hb
  · rintro ⟨a, b, ν, h⟩
    exact ⟨ν, ne_zero_of_norm_eq_one h.norm_eq, a, b, h.ne, h.pos, h.neg⟩

/-- A choice of the one-sided limit `u⁺` on the jump set (`0` elsewhere). -/
def upperTrace (u : E → F) (x : E) : F :=
  open Classical in if h : x ∈ jumpSetVec u then h.choose else 0

/-- The one-sided limit `u⁻` opposite to `upperTrace`. -/
def lowerTrace (u : E → F) (x : E) : F :=
  open Classical in if h : x ∈ jumpSetVec u then h.choose_spec.choose else 0

/-- The normal to the jump set, pointing to the side of `upperTrace`. -/
def jumpNormal (u : E → F) (x : E) : E →L[ℝ] ℝ :=
  open Classical in if h : x ∈ jumpSetVec u then h.choose_spec.choose_spec.choose else 0

theorem isApproxJump_of_mem {u : E → F} {x : E} (h : x ∈ jumpSetVec u) :
    IsApproxJump u x (upperTrace u x) (lowerTrace u x) (jumpNormal u x) := by
  rw [upperTrace, lowerTrace, jumpNormal, dite_eq_left h, dite_eq_left h, dite_eq_left h]
  exact h.choose_spec.choose_spec.choose_spec

/-- Off the jump set, the chosen triple `(u⁺, u⁻, ν_u)` is `0`. -/
theorem jumpTriple_eq_zero_of_notMem {u : E → F} {x : E} (hx : x ∉ jumpSetVec u) :
    upperTrace u x = 0 ∧ lowerTrace u x = 0 ∧ jumpNormal u x = 0 := by
  simp [upperTrace, lowerTrace, jumpNormal, hx]

/-- **The jump triple is determined up to sign**: a jump point with one-sided limits `a`, `b` and
normal `ν` has `(a, b, ν) = (u⁺, u⁻, ν_u)` or `(a, b, ν) = (u⁻, u⁺, -ν_u)`. -/
theorem IsApproxJump.eq_jumpTriple {u : E → F} {x : E} (hu : IntegrableNear u x) {a b : F}
    {ν : E →L[ℝ] ℝ} (h : IsApproxJump u x a b ν) :
    (a = upperTrace u x ∧ b = lowerTrace u x ∧ ν = jumpNormal u x) ∨
      (a = lowerTrace u x ∧ b = upperTrace u x ∧ ν = -jumpNormal u x) :=
  h.unique hu (isApproxJump_of_mem ⟨a, b, ν, h⟩)

theorem notMem_approxDiscSetVec_of_half {u : E → F} {x : E} (hu : IntegrableNear u x)
    {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) {z : F} (h1 : HasApproxLimitHalfVec u x ν z)
    (h2 : HasApproxLimitHalfVec u x (-ν) z) : x ∉ approxDiscSetVec u :=
  fun h ↦ h ⟨z, h1.hasApproxLimitVec hu hν h2⟩

/-- `J_u ⊆ S_u`. -/
theorem mem_approxDiscSetVec_of_mem_jumpSetVec {u : E → F} {x : E} (hu : IntegrableNear u x)
    (h : x ∈ jumpSetVec u) : x ∈ approxDiscSetVec u := by
  rintro ⟨z, hz⟩
  have h := isApproxJump_of_mem h
  have hν := ne_zero_of_norm_eq_one h.1
  obtain ⟨y, hy⟩ := exists_apply_eq_one_of_ne_zero (jumpNormal u x) hν
  have hy' : 0 < (-jumpNormal u x) (-y) := by simp [hy]
  have hy1 : 0 < jumpNormal u x y := by simp [hy]
  exact h.2 ((h.3.eq_of_pos hu (hz.half hu hν) hy1 hy1).trans
    (h.4.eq_of_pos hu (hz.half hu (neg_ne_zero.2 hν)) hy' hy').symm)

/-- Limits on half balls can be checked on the components. -/
theorem hasApproxLimitHalfVec_of_vcomp [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {u : E → F} {x : E} (hu : IntegrableNear u x) {ν : E →L[ℝ] ℝ} {z : F}
    (h : ∀ i, HasApproxLimitHalf (vcomp u i) x ν (inner ℝ (vbasis F i) z)) :
    HasApproxLimitHalfVec u x ν z := by
  have hs : Tendsto (fun r : ℝ ↦ ∑ i, ⨍ y in halfBall x ν r,
      |vcomp u i y - inner ℝ (vbasis F i) z|) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ h i
  refine squeeze_zero' (Eventually.of_forall fun r ↦ setAverage_norm_nonneg _ _ _) ?_ hs
  filter_upwards [hu] with r hr
  have hle : ∀ y, ‖u y - z‖ ≤ ∑ i, |vcomp u i y - inner ℝ (vbasis F i) z| := fun y ↦ by
    conv_lhs => rw [← (vbasis F).sum_repr' (u y - z)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_)
    rw [norm_smul, (vbasis F).orthonormal.1 i, mul_one, inner_sub_right, Real.norm_eq_abs]
    rfl
  have hI : ∀ i, IntegrableOn (fun y ↦ |vcomp u i y - inner ℝ (vbasis F i) z|)
      (halfBall x ν r) := fun i ↦ by
    have hi : IntegrableOn (vcomp u i) (closedBall x r) :=
      (innerSL ℝ (vbasis F i)).integrable_comp hr
    exact (integrableOn_norm_sub_closedBall hi _).mono_set (halfBall_subset x ν r)
  have hint := (integrableOn_norm_sub_closedBall hr z).mono_set (halfBall_subset x ν r)
  simp only [setAverage_eq]
  rw [← Finset.smul_sum, ← integral_finsetSum (f := fun i y ↦
    |vcomp u i y - inner ℝ (vbasis F i) z|) _ fun i _ ↦ hI i]
  exact smul_le_smul_of_nonneg_left (integral_mono hint (integrable_finsetSum _ fun i _ ↦ hI i) hle)
    (by positivity)

end BV
