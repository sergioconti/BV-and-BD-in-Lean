/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Decomposition

/-!
# Special fields of bounded deformation

`u ∈ SBD(Ω)` if `u ∈ BD(Ω)` and the Cantor part of `Eu` vanishes (`IsSBD`), so that
`Eu = e(u) dx + Eu ⌞ J_u`, where `Eu ⌞ J_u = (u⁺ - u⁻) ⊙ ν_u 𝓗^{n-1} ⌞ J_u` on measurable subsets of
`J_u` (`BD/Jump/Formula.lean`); `u ∈ SBD^p(Ω)` if moreover `e(u) ∈ L^p(Ω)` and
`ℋ^{n-1}(J_u) < ∞` (`IsSBDp`). Since the Cantor part does not charge `ℋ^{n-1}`-σ-finite sets, a
field of `BD(Ω)` whose singular part is concentrated on such a set is in `SBD(Ω)`. Examples: `C¹`
fields, and the field equal to `a` above a Lipschitz graph and to `b` below it, which lies in
`SBD^p(Ω)` for every bounded open `Ω` and every `p`.

## Main declarations

* `IsSBD.strainSing_eq`, `IsSBD.strainMeasure_eq`: `|E^s u| = |Eu| ⌞ J_u` and
  `|Eu| = |e(u)| dx + |Eu| ⌞ J_u`; `isSBD_iff`.
* `InBD.isSBD_of_concentrated`: the criterion.
* `isSBD_of_contDiff`, `jumpSetL1_twoValued_subset`, `isSBDp_twoValued`: examples.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n}

theorem IsSBD.inBD (h : IsSBD Ω u) : InBD Ω u := h.1

/-- For `u ∈ SBD(Ω)` the singular part of `Eu` is the jump part. -/
theorem IsSBD.strainSing_eq (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsSBD Ω u) :
    strainSing Ω u = strainJump Ω u := by
  rw [h.1.inBDloc.strainSing_eq_add hn hΩ, h.2, add_zero]

/-- **The structure of `SBD` fields**: `|Eu| = |e(u)| dx + |Eu| ⌞ J_u`. -/
theorem IsSBD.strainMeasure_eq (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsSBD Ω u) :
    strainMeasure Ω u =
      volume.withDensity (fun x ↦ ‖strainDensity Ω u x‖ₑ) + strainJump Ω u := by
  rw [← h.strainSing_eq hn hΩ]
  exact h.1.inBDloc.strainMeasure_eq_add hΩ

/-- `u ∈ SBD(Ω)` if and only if `u ∈ BD(Ω)` and `|E^s u| = |Eu| ⌞ J_u`. -/
theorem isSBD_iff (hn : 2 ≤ n) (hΩ : IsOpen Ω) :
    IsSBD Ω u ↔ InBD Ω u ∧ strainSing Ω u = strainJump Ω u := by
  refine ⟨fun h ↦ ⟨h.1, h.strainSing_eq hn hΩ⟩, fun ⟨hu, h⟩ ↦ ⟨hu, ?_⟩⟩
  have hadd := hu.inBDloc.strainSing_eq_add hn hΩ
  rw [h] at hadd
  ext s hs
  have hfin : strainJump Ω u s ≠ ⊤ :=
    ((Measure.restrict_apply_le _ s).trans (measure_mono (subset_univ s))).trans_lt hu.2.2 |>.ne
  have := congrArg (fun μ : Measure (E n) ↦ μ s) hadd
  simp only [add_apply] at this
  rw [FunLike.coe_zero, Pi.zero_apply]
  exact ((ENNReal.add_right_inj hfin).1 (by rw [add_zero]; exact this.symm))

/-- **Criterion**: a field of `BD(Ω)` whose singular part is concentrated on a set that is σ-finite
for `ℋ^{n-1}` is in `SBD(Ω)`. -/
theorem InBD.isSBD_of_concentrated (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBD Ω u) {S : Set (E n)}
    (hS : SigmaFinite (μH[(n : ℝ) - 1].restrict S)) (hsing : strainSing Ω u Sᶜ = 0) :
    IsSBD Ω u := by
  refine ⟨hu, Measure.measure_univ_eq_zero.1 (le_antisymm ?_ bot_le)⟩
  calc strainCantor Ω u univ ≤ strainCantor Ω u S + strainCantor Ω u Sᶜ := by
        rw [← union_compl_self S]; exact measure_union_le _ _
    _ ≤ 0 + strainSing Ω u Sᶜ := add_le_add
        (hu.inBDloc.strainCantor_eq_zero_of_sigmaFinite hn hΩ hS).le (strainCantor_le Ω u _)
    _ = 0 := by rw [hsing, add_zero]

/-! ### Examples -/

/-- **`C¹` fields** of `BD(Ω)` are in `SBD(Ω)`. -/
theorem isSBD_of_contDiff (hn : 2 ≤ n) (hΩ : IsOpen Ω) {v : E n → E n} (hv : ContDiff ℝ 1 v)
    (hvΩ : InBD Ω v) : IsSBD Ω v := by
  have h := (isStrain_of_contDiff hv).restrict hΩ (subset_univ Ω)
  have hsing : strainSing Ω v = 0 := by
    rw [strainSing, strainMeasure_eq hΩ h]
    refine Measure.singularPart_eq_zero_of_ac ?_
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
      (withDensity_absolutelyContinuous _ _)
  refine hvΩ.isSBD_of_concentrated hn hΩ (S := ∅) (by rw [Measure.restrict_empty]; infer_instance)
    ?_
  rw [hsing, FunLike.coe_zero, Pi.zero_apply]

section TwoValued

variable {e : E n} {g : E n → ℝ} {L : ℝ≥0}

theorem measurable_twoValued (he : ‖e‖ = 1) (hg : LipschitzWith L g) (a b : E n) :
    Measurable (twoValued e g a b) := by
  have hU : MeasurableSet {x | 0 < BV.graphHeight e g x} :=
    (isOpen_lt continuous_const (BV.lipschitzWith_graphHeight he hg).continuous).measurableSet
  rw [twoValued_eq]
  exact measurable_const.add (measurable_const.indicator hU)

/-- The jump set of a two-valued field lies on the graph. -/
theorem jumpSetL1_twoValued_subset (he : ‖e‖ = 1) (hg : LipschitzWith L g) (a b : E n) :
    jumpSetL1 Ω (twoValued e g a b) ⊆ BV.lipGraph e g := by
  set w := twoValued e g a b
  have hcont := (BV.lipschitzWith_graphHeight he hg).continuous
  rintro x ⟨-, ν, a', b', hν, hab, ha, hb⟩
  by_contra hxΓ
  have hx0 : BV.graphHeight e g x ≠ 0 := hxΓ
  -- `w` is constant near `x`
  have hloc : ∀ᶠ y in 𝓝 x, w y = w x := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds h] with y hy
      simp only [w, twoValued, not_lt.2 (le_of_lt (show BV.graphHeight e g y < 0 from hy)),
        not_lt.2 h.le, ite_false]
    · filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
        (show x ∈ {y | (0 : ℝ) < BV.graphHeight e g y} from h)] with y hy
      simp only [w, twoValued, show 0 < BV.graphHeight e g y from hy, h, ite_true]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hloc
  have hconst : ∀ κ : E n, MeanLimit w (halfBall x κ) (w x) := fun κ ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [setLIntegral_congr_fun (measurableSet_halfBall x κ r) (g := fun _ ↦ 0)
      fun y hy ↦ by rw [hball y (ball_subset_ball hr.2.le hy.1), sub_self, eNorm_zero],
      lintegral_zero, ENNReal.zero_div]
  have hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable w (volume.restrict (ball x r)) :=
    Eventually.of_forall fun _ ↦ (measurable_twoValued he hg a b).aestronglyMeasurable
  have hν0 : ν ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hν; exact zero_ne_one hν
  have hpos : 0 < ⟪ν, ν⟫ := real_inner_self_pos.2 hν0
  have h1 : a' = w x := MeanLimit.eq_of_inner_pos hm ha (hconst ν) hpos hpos
  have hpos' : 0 < ⟪-ν, -ν⟫ := by rwa [inner_neg_neg]
  have h2 : b' = w x := MeanLimit.eq_of_inner_pos hm hb (hconst (-ν)) hpos' hpos'
  exact hab (h1.trans h2.symm)

/-- **A two-valued field is in `SBD^p(Ω)`** for every bounded open `Ω` and every `p`: `e(w) = 0`,
`J_w ⊆ Γ`. -/
theorem isSBDp_twoValued (hn : 2 ≤ n) (he : ‖e‖ = 1) (hg : LipschitzWith L g) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (a b : E n) (p : ℝ≥0∞) :
    IsSBDp p Ω (twoValued e g a b) := by
  set w := twoValued e g a b
  set Γ := BV.lipGraph e g
  have hΓ : MeasurableSet Γ := (BV.isClosed_lipGraph e hg.continuous).measurableSet
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  set M₀ := (graphMeasure e g).withDensity fun x ↦ ‖symProd (a - b) (BV.graphNormal e g x)‖ₑ
  have h := (isStrain_twoValued hn he hg a b).restrict hΩ (subset_univ Ω)
  have hM : strainMeasure Ω w = M₀.restrict Ω := strainMeasure_eq hΩ h
  have hM₀Γ : M₀ Γᶜ = 0 := by
    have h0 : graphMeasure e g Γᶜ = 0 := by
      rw [graphMeasure, smul_apply, Measure.restrict_apply hΓ.compl, compl_inter_self,
        measure_empty, smul_zero]
    rw [withDensity_apply _ hΓ.compl, Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
  have hMΓ : strainMeasure Ω w Γᶜ = 0 := by
    rw [hM, Measure.restrict_apply hΓ.compl]
    exact measure_mono_null inter_subset_left hM₀Γ
  have hBD : InBD Ω w := by
    refine ⟨?_, ⟨_, _, h⟩, ?_⟩
    · have hU : MeasurableSet {x | 0 < BV.graphHeight e g x} :=
        (isOpen_lt continuous_const (BV.lipschitzWith_graphHeight he hg).continuous).measurableSet
      have hvol : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
      rw [show w = _ from twoValued_eq e g a b]
      exact (integrableOn_const hvol).add ((integrableOn_const hvol).indicator hU)
    · rw [hM, Measure.restrict_apply_univ]
      calc M₀ Ω ≤ M₀ (closure Ω) := measure_mono subset_closure
        _ = ∫⁻ x in closure Ω, ‖symProd (a - b) (BV.graphNormal e g x)‖ₑ ∂graphMeasure e g :=
            withDensity_apply _ isClosed_closure.measurableSet
        _ ≤ ∫⁻ _ in closure Ω, ‖a - b‖ₑ ∂graphMeasure e g := by
            refine lintegral_mono fun x ↦ ?_
            rw [← ofReal_norm, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal ((norm_symProd_le _ _).trans
              (mul_le_of_le_one_right (norm_nonneg _) (BV.norm_graphNormal_le e g x)))
        _ < ⊤ := by
            rw [lintegral_const, Measure.restrict_apply_univ]
            exact ENNReal.mul_lt_top eNorm_lt_top (graphMeasure_lt_top hn he hg hK)
  have hSBD : IsSBD Ω w := hBD.isSBD_of_concentrated hn hΩ (S := Γ)
    (sigmaFinite_lipGraph hn he hg) (le_antisymm ((strainSing_le Ω w Γᶜ).trans hMΓ.le) bot_le)
  have := hBD.inBDloc.sigmaFinite_strainMeasure hΩ
  refine ⟨hSBD, ?_, ?_⟩
  · -- `e(w) = 0` almost everywhere
    have hsing : strainMeasure Ω w ⟂ₘ volume :=
      ⟨Γᶜ, hΓ.compl, hMΓ, by rw [compl_compl]; exact volume_lipGraph (by omega) he hg⟩
    have h0 : strainDensity Ω w =ᵐ[volume.restrict Ω] 0 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [(Measure.rnDeriv_eq_zero _ _).2 hsing] with x hx
      simp [strainDensity, hx]
    exact MemLp.zero.ae_eq h0.symm
  · calc μH[(n : ℝ) - 1] (jumpSetL1 Ω w) ≤ μH[(n : ℝ) - 1] (closure Ω ∩ Γ) :=
          measure_mono fun x hx ↦ ⟨subset_closure hx.1, jumpSetL1_twoValued_subset he hg a b hx⟩
      _ = μH[(n : ℝ) - 1].restrict Γ (closure Ω) :=
          (Measure.restrict_apply isClosed_closure.measurableSet).symm
      _ < ⊤ := (isFiniteMeasureOnCompacts_lipGraph hn he hg).lt_top_of_isCompact hK

end TwoValued

end BD
