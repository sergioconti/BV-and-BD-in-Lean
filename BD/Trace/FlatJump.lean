/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Trace.Flat

/-!
# The jump part on `U × {0}`

If `∂_t G = q m` and `G` has the one-sided traces `γ⁺, γ⁻` in the `L¹` sense of
`HasVertDeriv.exists_trace`, then the restriction of `q m` to `U × {0}` is `(γ⁺ - γ⁻) dy`. In
particular `q = 0` `m`-almost everywhere on the part of `U × {0}` where `γ⁺ = γ⁻`.

## Proof

Test with `ψ(y) K_s(t)`, `K_s(t) = (1 - |t|/s)⁺`: the left side is `∫ ψ (A⁻_s - A⁺_s)`, which
tends to `∫ ψ (γ⁻ - γ⁺)`, and the right side tends to `-∫_{U × {0}} ψ q dm`. Two finite signed
measures on `U` which agree on smooth test functions agree: with the dominating measure
`μ = dy⌞U + ν`, `ν = Prod.fst_* (m⌞(U × {0}))`, the difference of the Radon–Nikodym densities
vanishes `μ`-a.e. on `U` (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).

## Main declarations

* `HasVertDeriv.integral_trace_sub_eq`: `∫_U ψ (γ⁺ - γ⁻) = ∫_{U × {0}} ψ q dm`.
* `HasVertDeriv.ae_eq_zero_of_trace_eq`.
* `HasVertDeriv.setIntegral_trace_sub_eq`: `∫_A (γ⁺ - γ⁻) dy = ∫_{A × {0}} q dm`.
* `FlatJump.tent`: the tent function `K_s`; `FlatJump.integral_deriv_tent`: Fubini for it.
* `FlatJump.measure_eq_zero_of_integral_eq`, `FlatJump.setIntegral_eq_of_integral_eq`: uniqueness.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace BD

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

namespace FlatJump

/-- The tent function `K_s(t) = (1 - |t|/s)⁺`. -/
def tent (s t : ℝ) : ℝ := max (1 - |t| / s) 0

lemma continuous_tent (s : ℝ) : Continuous (tent s) := by
  unfold tent; fun_prop

lemma tent_nonneg (s t : ℝ) : 0 ≤ tent s t := le_max_right _ _

lemma tent_le_one {s : ℝ} (hs : 0 < s) (t : ℝ) : tent s t ≤ 1 :=
  max_le (by have := div_nonneg (abs_nonneg t) hs.le; linarith) zero_le_one

lemma norm_tent_le_one {s : ℝ} (hs : 0 < s) (t : ℝ) : ‖tent s t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (tent_nonneg s t)]; exact tent_le_one hs t

lemma tent_zero (s : ℝ) : tent s 0 = 1 := by
  simp [tent]

lemma tent_of_lt {s t : ℝ} (hs : 0 < s) (ht : s ≤ |t|) : tent s t = 0 := by
  rw [tent, max_eq_right]
  rw [sub_nonpos, one_le_div hs]; exact ht

lemma lipschitzWith_tent {s : ℝ} (hs : 0 < s) : LipschitzWith (Real.toNNReal s⁻¹) (tent s) := by
  refine LipschitzWith.of_dist_le_mul fun t u => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hs.le), Real.dist_eq, Real.dist_eq, tent, tent]
  calc |max (1 - |t| / s) 0 - max (1 - |u| / s) 0| ≤ |(1 - |t| / s) - (1 - |u| / s)| :=
        abs_max_sub_max_le_abs _ _ _
    _ = s⁻¹ * |(|u| - |t|)| := by
        rw [show (1 - |t| / s) - (1 - |u| / s) = s⁻¹ * (|u| - |t|) by ring, abs_mul,
          abs_of_pos (inv_pos.2 hs)]
    _ ≤ s⁻¹ * |t - u| := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hs.le)
        exact (abs_abs_sub_abs_le_abs_sub u t).trans (abs_sub_comm u t).le

lemma tsupport_tent_subset {s : ℝ} (hs : 0 < s) : tsupport (tent s) ⊆ Icc (-s) s := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  rw [mem_Icc, ← abs_le]
  by_contra h'
  exact ht (tent_of_lt hs (not_le.1 h').le)

lemma deriv_tent_of_neg {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo (-s) 0) :
    deriv (tent s) t = s⁻¹ := by
  have : tent s =ᶠ[𝓝 t] fun u => 1 + u / s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [tent, abs_of_neg hu.2, max_eq_left (by rw [sub_nonneg, div_le_one hs]; linarith [hu.1])]
    ring
  rw [this.deriv_eq, (((hasDerivAt_id' t).div_const s).const_add 1).deriv, one_div]

lemma deriv_tent_of_pos {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo 0 s) :
    deriv (tent s) t = -s⁻¹ := by
  have : tent s =ᶠ[𝓝 t] fun u => 1 - u / s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [tent, abs_of_pos hu.1, max_eq_left (by rw [sub_nonneg, div_le_one hs]; linarith [hu.2])]
  rw [this.deriv_eq, (((hasDerivAt_id' t).div_const s).const_sub 1).deriv, one_div]

lemma deriv_tent_of_lt {s t : ℝ} (hs : 0 < s) (ht : s < |t|) : deriv (tent s) t = 0 := by
  have : tent s =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with u hu
    exact tent_of_lt hs (le_of_lt hu)
  rw [this.deriv_eq, deriv_const]


/-- Fubini for the tent: the left side of the weak equation tested with `ψ(y) K_s(t)`. -/
lemma integral_deriv_tent {U : Set W} {δ s : ℝ} {G : W × ℝ → ℝ} (hU : MeasurableSet U)
    (hG : IntegrableOn G (U ×ˢ Ioo (-δ) δ)) {ψ : W → ℝ} (hψ : Continuous ψ) {C : ℝ}
    (hC : ∀ y, ‖ψ y‖ ≤ C) (hs : s ∈ Ioo 0 δ) :
    ∫ p in U ×ˢ Ioo (-δ) δ, G p * (ψ p.1 * deriv (tent s) p.2) =
      ∫ y in U, ψ y * (s⁻¹ * (∫ t in Ioo (-s) 0, G (y, t)) - s⁻¹ * (∫ t in Ioo 0 s, G (y, t))) := by
  obtain ⟨hs0, hsδ⟩ := hs
  set F : W × ℝ → ℝ := fun p => ψ p.1 * G p with hFdef
  have hF : IntegrableOn F (U ×ˢ Ioo (-δ) δ) :=
    hG.bdd_mul (hψ.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => hC p.1)
  have hsub1 : U ×ˢ Ioo (-s) 0 ⊆ U ×ˢ Ioo (-δ) δ :=
    prod_mono subset_rfl (Ioo_subset_Ioo (by linarith) (by linarith))
  have hsub2 : U ×ˢ Ioo 0 s ⊆ U ×ˢ Ioo (-δ) δ :=
    prod_mono subset_rfl (Ioo_subset_Ioo (by linarith) hsδ.le)
  have hm1 : MeasurableSet (U ×ˢ Ioo (-s) 0) := hU.prod measurableSet_Ioo
  have hm2 : MeasurableSet (U ×ˢ Ioo 0 s) := hU.prod measurableSet_Ioo
  have hnull : (volume : Measure (W × ℝ)) (univ ×ˢ ({-s, 0, s} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      (Set.toFinite ({-s, 0, s} : Set ℝ)).measure_zero volume, mul_zero]
  have hae : ∀ᵐ p ∂(volume.restrict (U ×ˢ Ioo (-δ) δ)),
      G p * (ψ p.1 * deriv (tent s) p.2) =
        s⁻¹ * (U ×ˢ Ioo (-s) 0).indicator F p - s⁻¹ * (U ×ˢ Ioo 0 s).indicator F p := by
    filter_upwards [ae_restrict_mem (hU.prod measurableSet_Ioo),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with p hp hp'
    simp only [mem_prod, mem_univ, true_and, mem_insert_iff, mem_singleton_iff, not_or] at hp'
    obtain ⟨hpa, hpb, hpc⟩ := hp'
    by_cases h1 : p.2 ∈ Ioo (-s) 0
    · rw [deriv_tent_of_neg hs0 h1, indicator_of_mem (mem_prod.2 ⟨hp.1, h1⟩),
        indicator_of_notMem (fun (h : p ∈ U ×ˢ Ioo 0 s) => lt_asymm h1.2 h.2.1)]
      simp only [hFdef]; ring
    by_cases h2 : p.2 ∈ Ioo 0 s
    · rw [deriv_tent_of_pos hs0 h2,
        indicator_of_notMem (fun (h : p ∈ U ×ˢ Ioo (-s) 0) => lt_asymm h2.1 h.2.2),
        indicator_of_mem (mem_prod.2 ⟨hp.1, h2⟩)]
      simp only [hFdef]; ring
    have h3 : s < |p.2| := by
      by_contra hle
      obtain ⟨hl, hr⟩ := abs_le.1 (not_lt.1 hle)
      rcases lt_or_gt_of_ne hpb with h0 | h0
      · exact h1 ⟨lt_of_le_of_ne hl (Ne.symm hpa), h0⟩
      · exact h2 ⟨h0, lt_of_le_of_ne hr hpc⟩
    rw [deriv_tent_of_lt hs0 h3, indicator_of_notMem (fun (h : p ∈ U ×ˢ Ioo (-s) 0) => h1 h.2),
      indicator_of_notMem (fun (h : p ∈ U ×ˢ Ioo 0 s) => h2 h.2)]
    ring
  have hI : ∀ {a b : ℝ}, U ×ˢ Ioo a b ⊆ U ×ˢ Ioo (-δ) δ →
      Integrable (fun y => ψ y * ∫ t in Ioo a b, G (y, t)) (volume.restrict U) := by
    intro a b hab
    have := hF.mono_set hab
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at this
    simpa only [hFdef, integral_const_mul] using this.integral_prod_left
  have e1 : ∫ p in U ×ˢ Ioo (-s) 0, F p = ∫ y in U, ∫ t in Ioo (-s) 0, F (y, t) :=
    setIntegral_prod F (hF.mono_set hsub1)
  have e2 : ∫ p in U ×ˢ Ioo 0 s, F p = ∫ y in U, ∫ t in Ioo 0 s, F (y, t) :=
    setIntegral_prod F (hF.mono_set hsub2)
  rw [integral_congr_ae hae, integral_sub ((hF.indicator hm1).const_mul _)
    ((hF.indicator hm2).const_mul _), integral_const_mul, integral_const_mul,
    setIntegral_indicator hm1, setIntegral_indicator hm2, inter_eq_right.2 hsub1,
    inter_eq_right.2 hsub2, e1, e2]
  simp only [hFdef, integral_const_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hI hsub1).const_mul _) ((hI hsub2).const_mul _)]
  congr 1; ext y; ring

/-- A function at finite `L¹` distance from an integrable function is integrable. -/
lemma integrableOn_of_lintegral_le {U : Set W} (hU' : MeasurableSet U) {A γ : W → ℝ}
    (hA : IntegrableOn A U)
    (hγ : Measurable γ) {c : ℝ≥0∞} (hc : c < ⊤) (hb : ∫⁻ y in U, ‖A y - γ y‖ₑ ≤ c) :
    IntegrableOn γ U := by
  have : IntegrableOn (fun y => A y - γ y) U :=
    ⟨hA.aestronglyMeasurable.sub hγ.aestronglyMeasurable, hb.trans_lt hc⟩
  exact (hA.sub this).congr_fun (fun y _ => by simp) hU'

/-- `L¹` convergence `A_s → γ` on `U`, controlled by `M s → 0`, gives convergence of the integrals
against a bounded `ψ`. -/
lemma tendsto_setIntegral_mul_sub {U : Set W} {δ : ℝ} {A : ℝ → W → ℝ} {γ : W → ℝ}
    {M : ℝ → ℝ≥0∞} (hb : ∀ s ∈ Ioo 0 δ, ∫⁻ y in U, ‖A s y - γ y‖ₑ ≤ M s)
    (hM : Tendsto M (𝓝[>] 0) (𝓝 0)) (hδ : 0 < δ) {ψ : W → ℝ} {C : ℝ} (hC : ∀ y, ‖ψ y‖ ≤ C) :
    Tendsto (fun s => ∫ y in U, ψ y * (A s y - γ y)) (𝓝[>] 0) (𝓝 0) := by
  have hle : ∀ᶠ s in 𝓝[>] 0,
      ‖∫ y in U, ψ y * (A s y - γ y)‖ₑ ≤ ENNReal.ofReal C * M s := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    calc _ ≤ ∫⁻ y in U, ‖ψ y * (A s y - γ y)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y in U, ENNReal.ofReal C * ‖A s y - γ y‖ₑ := by
          refine lintegral_mono fun y => ?_
          rw [eNorm_mul, ← ofReal_norm]
          gcongr
          exact hC y
      _ = ENNReal.ofReal C * ∫⁻ y in U, ‖A s y - γ y‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C * M s := by gcongr; exact hb s hs
  have h0 : Tendsto (fun s => ‖∫ y in U, ψ y * (A s y - γ y)‖ₑ) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hM (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal C)
    rw [mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
      (Eventually.of_forall fun _ => zero_le) hle
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0

/-- Uniqueness: if `∫_U ψ f dy = ∫ ψ g dν` for all smooth `ψ` compactly supported in `U`, then `ν`
does not charge the part of `U` where `f = 0` and `g ≠ 0`. -/
lemma measure_eq_zero_of_integral_eq {U : Set W} (hU : IsOpen U) {f g : W → ℝ}
    (hf : IntegrableOn f U) (ν : Measure W) [IsFiniteMeasure ν] (hg : Measurable g)
    (hgb : ∀ y, ‖g y‖ ≤ 1)
    (h : ∀ ψ : W → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ y in U, ψ y * f y = ∫ y, ψ y * g y ∂ν)
    {S : Set W} (hS : MeasurableSet S) (hSU : S ⊆ U) (hfS : ∀ y ∈ S, f y = 0)
    (hgS : ∀ y ∈ S, g y ≠ 0) : ν S = 0 := by
  set μ : Measure W := volume.restrict U + ν with hμ
  have h1 : volume.restrict U ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right _
  have h2 : ν ≪ μ := by
    intro s hs
    rw [hμ, add_apply, add_eq_zero] at hs
    exact hs.2
  have hgi : Integrable g ν :=
    (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ hgb)
  have hint : Integrable (fun y => ((volume.restrict U).rnDeriv μ y).toReal * f y -
      (ν.rnDeriv μ y).toReal * g y) μ :=
    ((integrable_toReal_rnDeriv_mul_iff h1).2 hf).sub
      ((integrable_toReal_rnDeriv_mul_iff h2).2 hgi)
  have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hint.locallyIntegrable.locallyIntegrableOn U) (fun ψ hψ hψc hψU => by
      obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
      have hψf : Integrable (fun y => ψ y * f y) (volume.restrict U) :=
        hf.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
      have hψg : Integrable (fun y => ψ y * g y) ν :=
        hgi.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
      have e : (fun y => ψ y • (((volume.restrict U).rnDeriv μ y).toReal * f y -
          (ν.rnDeriv μ y).toReal * g y)) = fun y =>
          ((volume.restrict U).rnDeriv μ y).toReal * (ψ y * f y) -
            (ν.rnDeriv μ y).toReal * (ψ y * g y) := by
        ext y; rw [smul_eq_mul]; ring
      rw [e, integral_sub ((integrable_toReal_rnDeriv_mul_iff h1).2 hψf)
        ((integrable_toReal_rnDeriv_mul_iff h2).2 hψg), integral_toReal_rnDeriv_mul h1,
        integral_toReal_rnDeriv_mul h2, h ψ hψ hψc hψU, sub_self])
  have hS0 : ∀ᵐ y ∂μ, y ∈ S → ν.rnDeriv μ y = 0 := by
    filter_upwards [hzero, Measure.rnDeriv_lt_top ν μ] with y hy hlt hyS
    have := hy (hSU hyS)
    rw [hfS y hyS, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at this
    rcases this with h0 | h0
    · exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right hlt.ne
    · exact absurd h0 (hgS y hyS)
  rw [← Measure.setLIntegral_rnDeriv h2 S]
  rw [lintegral_congr_ae ((ae_restrict_iff' hS).2 hS0)]
  simp

/-- Uniqueness: if `∫_U ψ f dy = ∫ ψ g dν` for all smooth `ψ` compactly supported in `U`, then
`∫_S f dy = ∫_S g dν` for every measurable `S ⊆ U`. -/
lemma setIntegral_eq_of_integral_eq {U : Set W} (hU : IsOpen U) {f g : W → ℝ}
    (hf : IntegrableOn f U) (ν : Measure W) [IsFiniteMeasure ν] (hg : Measurable g)
    (hgb : ∀ y, ‖g y‖ ≤ 1)
    (h : ∀ ψ : W → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ y in U, ψ y * f y = ∫ y, ψ y * g y ∂ν)
    {S : Set W} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    ∫ y in S, f y = ∫ y in S, g y ∂ν := by
  set μ : Measure W := volume.restrict U + ν with hμ
  have h1 : volume.restrict U ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right _
  have h2 : ν ≪ μ := by
    intro s hs
    rw [hμ, add_apply, add_eq_zero] at hs
    exact hs.2
  have hgi : Integrable g ν :=
    (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ hgb)
  have hint : Integrable (fun y => ((volume.restrict U).rnDeriv μ y).toReal * f y -
      (ν.rnDeriv μ y).toReal * g y) μ :=
    ((integrable_toReal_rnDeriv_mul_iff h1).2 hf).sub
      ((integrable_toReal_rnDeriv_mul_iff h2).2 hgi)
  have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hint.locallyIntegrable.locallyIntegrableOn U) (fun ψ hψ hψc hψU => by
      obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
      have hψf : Integrable (fun y => ψ y * f y) (volume.restrict U) :=
        hf.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
      have hψg : Integrable (fun y => ψ y * g y) ν :=
        hgi.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
      have e : (fun y => ψ y • (((volume.restrict U).rnDeriv μ y).toReal * f y -
          (ν.rnDeriv μ y).toReal * g y)) = fun y =>
          ((volume.restrict U).rnDeriv μ y).toReal * (ψ y * f y) -
            (ν.rnDeriv μ y).toReal * (ψ y * g y) := by
        ext y; rw [smul_eq_mul]; ring
      rw [e, integral_sub ((integrable_toReal_rnDeriv_mul_iff h1).2 hψf)
        ((integrable_toReal_rnDeriv_mul_iff h2).2 hψg), integral_toReal_rnDeriv_mul h1,
        integral_toReal_rnDeriv_mul h2, h ψ hψ hψc hψU, sub_self])
  have eS : ∫ y in S, f y = ∫ y in U, S.indicator f y := by
    rw [integral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.2 hSU]
  rw [eS, ← integral_indicator hS, ← integral_toReal_rnDeriv_mul h1,
    ← integral_toReal_rnDeriv_mul h2]
  refine integral_congr_ae ?_
  filter_upwards [hzero] with y hy
  by_cases hyS : y ∈ S
  · rw [indicator_of_mem hyS, indicator_of_mem hyS]
    exact sub_eq_zero.1 (hy (hSU hyS))
  · simp [indicator_of_notMem hyS]

end FlatJump

open FlatJump in
/-- **The jump part on `U × {0}`**: `∫_U ψ (γ⁺ - γ⁻) dy = ∫_{U × {0}} ψ q dm` for smooth `ψ` with
compact support in `U`; the traces are integrable on `U`. -/
theorem HasVertDeriv.integral_trace_sub_eq {U : Set W} {δ : ℝ} {G : W × ℝ → ℝ}
    {m : Measure (W × ℝ)} {q : W × ℝ → ℝ} (h : HasVertDeriv U δ G m q) {γp γm : W → ℝ}
    (hp : Measurable γp) (hm : Measurable γm)
    (h1p : ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in U, ‖s⁻¹ * (∫ t in Ioo 0 s, G (y, t)) - γp y‖ₑ ≤ m (U ×ˢ Ioc 0 s))
    (h1m : ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in U, ‖s⁻¹ * (∫ t in Ioo (-s) 0, G (y, t)) - γm y‖ₑ ≤ m (U ×ˢ Ico (-s) 0)) :
    IntegrableOn γp U ∧ IntegrableOn γm U ∧
      ∀ ψ : W → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∫ y in U, ψ y * (γp y - γm y) = ∫ p in U ×ˢ {0}, ψ p.1 * q p ∂m := by
  have hUm : MeasurableSet U := h.isOpen.measurableSet
  have hδ := h.pos
  have hs2 : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  -- the averages are integrable on `U`
  have hA : ∀ a b, -δ ≤ a → b ≤ δ →
      Integrable (fun y => ∫ t in Ioo a b, G (y, t)) (volume.restrict U) := by
    intro a b ha hb
    have := h.integrableOn.mono_set (prod_mono subset_rfl (Ioo_subset_Ioo ha hb))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at this
    exact this.integral_prod_left
  have hAp : ∀ s ∈ Ioo 0 δ,
      Integrable (fun y => s⁻¹ * ∫ t in Ioo 0 s, G (y, t)) (volume.restrict U) :=
    fun s hs => (hA 0 s (by linarith [hs.1]) hs.2.le).const_mul _
  have hAm : ∀ s ∈ Ioo 0 δ,
      Integrable (fun y => s⁻¹ * ∫ t in Ioo (-s) 0, G (y, t)) (volume.restrict U) :=
    fun s hs => (hA (-s) 0 (by linarith [hs.2]) hδ.le).const_mul _
  have hfinp : ∀ s ∈ Ioo 0 δ, m (U ×ˢ Ioc 0 s) < ⊤ := by
    intro s hs
    have : U ×ˢ Ioc 0 s ⊆ U ×ˢ Ioo (-δ) δ :=
      Set.prod_mono subset_rfl fun t ht => ⟨by linarith [ht.1], ht.2.trans_lt hs.2⟩
    exact (measure_mono this).trans_lt h.finite
  have hfinm : ∀ s ∈ Ioo 0 δ, m (U ×ˢ Ico (-s) 0) < ⊤ := by
    intro s hs
    have : U ×ˢ Ico (-s) 0 ⊆ U ×ˢ Ioo (-δ) δ :=
      Set.prod_mono subset_rfl fun t ht => ⟨by linarith [ht.1, hs.2], ht.2.trans hδ⟩
    exact (measure_mono this).trans_lt h.finite
  have hγp : IntegrableOn γp U :=
    integrableOn_of_lintegral_le hUm (hAp _ hs2) hp (hfinp _ hs2) (h1p _ hs2)
  have hγm : IntegrableOn γm U :=
    integrableOn_of_lintegral_le hUm (hAm _ hs2) hm (hfinm _ hs2) (h1m _ hs2)
  -- the measures of the thin layers tend to `0`
  have hMp : Tendsto (fun s => m (U ×ˢ Ioc 0 s)) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_measure_biInter_gt (μ := m) (s := fun s => U ×ˢ Ioc 0 s) (a := 0)
      (fun r _ => (hUm.prod measurableSet_Ioc).nullMeasurableSet)
      (fun i j _ hij => prod_mono subset_rfl (Ioc_subset_Ioc_right hij))
      ⟨δ / 2, hs2.1, (hfinp _ hs2).ne⟩
    have he : (⋂ r > (0 : ℝ), U ×ˢ Ioc 0 r) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
      simp only [mem_iInter, mem_prod, mem_Ioc] at hp
      have h0 := (hp 1 one_pos).2.1
      linarith [(hp (p.2 / 2) (half_pos h0)).2.2]
    rw [he, measure_empty] at this
    exact this
  have hMm : Tendsto (fun s => m (U ×ˢ Ico (-s) 0)) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_measure_biInter_gt (μ := m) (s := fun s => U ×ˢ Ico (-s) 0) (a := 0)
      (fun r _ => (hUm.prod measurableSet_Ico).nullMeasurableSet)
      (fun i j _ hij => prod_mono subset_rfl (Ico_subset_Ico_left (neg_le_neg hij)))
      ⟨δ / 2, hs2.1, (hfinm _ hs2).ne⟩
    have he : (⋂ r > (0 : ℝ), U ×ˢ Ico (-r) 0) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
      simp only [mem_iInter, mem_prod, mem_Ico] at hp
      have h0 := (hp 1 one_pos).2.2
      linarith [(hp (-p.2 / 2) (by linarith)).2.1]
    rw [he, measure_empty] at this
    exact this
  -- the identity `∫_U ψ (γ⁺ - γ⁻) = ∫_{U × {0}} ψ q dm`
  have key : ∀ ψ : W → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ y in U, ψ y * (γp y - γm y) = ∫ p in U ×ˢ {0}, ψ p.1 * q p ∂m := by
    intro ψ hψ hψc hψU
    obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hmul : ∀ X : W → ℝ, Integrable X (volume.restrict U) →
        Integrable (fun y => ψ y * X y) (volume.restrict U) := fun X hX =>
      hX.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have hL : Tendsto (fun s => ∫ y in U, ψ y * (s⁻¹ * (∫ t in Ioo (-s) 0, G (y, t)) -
        s⁻¹ * (∫ t in Ioo 0 s, G (y, t)))) (𝓝[>] 0)
        (𝓝 (∫ y in U, ψ y * (γm y - γp y))) := by
      have h1 := tendsto_setIntegral_mul_sub
        (A := fun s y => s⁻¹ * ∫ t in Ioo 0 s, G (y, t)) h1p hMp hδ hC
      have h2 := tendsto_setIntegral_mul_sub
        (A := fun s y => s⁻¹ * ∫ t in Ioo (-s) 0, G (y, t)) h1m hMm hδ hC
      have h3 := (h2.sub h1).add_const (∫ y in U, ψ y * (γm y - γp y))
      rw [sub_zero, zero_add] at h3
      refine h3.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      have i1 : Integrable (fun y => ψ y * (s⁻¹ * (∫ t in Ioo (-s) 0, G (y, t)) - γm y))
          (volume.restrict U) := hmul _ ((hAm s hs).sub hγm)
      have i2 : Integrable (fun y => ψ y * (s⁻¹ * (∫ t in Ioo 0 s, G (y, t)) - γp y))
          (volume.restrict U) := hmul _ ((hAp s hs).sub hγp)
      have i3 : Integrable (fun y => ψ y * (γm y - γp y)) (volume.restrict U) :=
        hmul _ (hγm.sub hγp)
      rw [← integral_sub i1 i2, ← integral_add (f := fun y => _ - _) (i1.sub i2) i3]
      congr 1; ext y; ring
    have : IsFiniteMeasure (m.restrict (U ×ˢ Ioo (-δ) δ)) :=
      isFiniteMeasure_restrict.2 h.finite.ne
    have hR : Tendsto (fun s => ∫ p in U ×ˢ Ioo (-δ) δ, ψ p.1 * tent s p.2 * q p ∂m) (𝓝[>] 0)
        (𝓝 (∫ p in U ×ˢ Ioo (-δ) δ,
          (Prod.snd ⁻¹' {0}).indicator (fun p => ψ p.1 * q p) p ∂m)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
        (Eventually.of_forall fun s => ?_) ?_ (integrable_const C) (ae_of_all _ fun p => ?_)
      · exact (((hψ.continuous.comp continuous_fst).mul
          ((continuous_tent s).comp continuous_snd)).aestronglyMeasurable).mul
          h.measurable.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        refine ae_of_all _ fun p => ?_
        rw [norm_mul, norm_mul]
        calc ‖ψ p.1‖ * ‖tent s p.2‖ * ‖q p‖ ≤ C * 1 * 1 := by
              gcongr
              · exact hC _
              · exact norm_tent_le_one hs _
              · exact (Real.norm_eq_abs _).trans_le (h.abs_le p)
          _ = C := by ring
      · by_cases hp0 : p.2 = 0
        · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' {0} from hp0)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          rw [hp0, tent_zero s, mul_one]
        · rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' {0} from hp0)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hp0)] with s hs
          rw [tent_of_lt hs.1 hs.2.le, mul_zero, zero_mul]
    have hLR : ∀ᶠ s in 𝓝[>] 0, ∫ y in U, ψ y * (s⁻¹ * (∫ t in Ioo (-s) 0, G (y, t)) -
        s⁻¹ * (∫ t in Ioo 0 s, G (y, t))) =
        -∫ p in U ×ˢ Ioo (-δ) δ, ψ p.1 * tent s p.2 * q p ∂m := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      rw [← integral_deriv_tent hUm h.integrableOn hψ.continuous hC hs]
      exact h.eq ψ hψ hψc hψU (tent s) _ (lipschitzWith_tent hs.1)
        ((tsupport_tent_subset hs.1).trans (Icc_subset_Ioo (neg_lt_neg hs.2) hs.2))
    have hlim := tendsto_nhds_unique (hL.congr' hLR) hR.neg
    have hset : U ×ˢ Ioo (-δ) δ ∩ Prod.snd ⁻¹' {0} = U ×ˢ ({0} : Set ℝ) := by
      ext ⟨y, t⟩
      by_cases ht : t = 0 <;> simp [ht, hδ]
    rw [show (fun y => ψ y * (γp y - γm y)) = fun y => -(ψ y * (γm y - γp y)) by ext; ring,
      integral_neg, hlim, neg_neg,
      setIntegral_indicator ((measurableSet_singleton 0).preimage measurable_snd), hset]
  exact ⟨hγp, hγm, key⟩

open FlatJump in
/-- **`q = 0` on the part of `U × {0}` where the traces agree.** -/
theorem HasVertDeriv.ae_eq_zero_of_trace_eq {U : Set W} {δ : ℝ} {G : W × ℝ → ℝ}
    {m : Measure (W × ℝ)} {q : W × ℝ → ℝ} (h : HasVertDeriv U δ G m q) {γp γm : W → ℝ}
    (hp : Measurable γp) (hm : Measurable γm)
    (h1p : ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in U, ‖s⁻¹ * (∫ t in Ioo 0 s, G (y, t)) - γp y‖ₑ ≤ m (U ×ˢ Ioc 0 s))
    (h1m : ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in U, ‖s⁻¹ * (∫ t in Ioo (-s) 0, G (y, t)) - γm y‖ₑ ≤ m (U ×ˢ Ico (-s) 0)) :
    ∀ᵐ p ∂m, p.2 = 0 → p.1 ∈ U → γp p.1 = γm p.1 → q p = 0 := by
  have hUm : MeasurableSet U := h.isOpen.measurableSet
  have hδ := h.pos
  obtain ⟨hγp, hγm, key⟩ := h.integral_trace_sub_eq hp hm h1p h1m
  -- the measure `ν = Prod.fst_* (m ⌞ U × {0})`
  have h0U : U ×ˢ ({0} : Set ℝ) ⊆ U ×ˢ Ioo (-δ) δ :=
    Set.prod_mono subset_rfl (singleton_subset_iff.2 ⟨neg_lt_zero.2 hδ, hδ⟩)
  have : IsFiniteMeasure (m.restrict (U ×ˢ ({0} : Set ℝ))) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top h.finite.ne (measure_mono h0U))
  set ν : Measure W := (m.restrict (U ×ˢ ({0} : Set ℝ))).map Prod.fst with hν
  have hq0 : Measurable fun y : W => q (y, 0) := h.measurable.comp measurable_prodMk_right
  have key' : ∀ ψ : W → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ y in U, ψ y * (γp y - γm y) = ∫ y, ψ y * q (y, 0) ∂ν := by
    intro ψ hψ hψc hψU
    rw [key ψ hψ hψc hψU, hν, integral_map (f := fun y => ψ y * q (y, 0))
      measurable_fst.aemeasurable (hψ.continuous.measurable.mul hq0).aestronglyMeasurable]
    refine setIntegral_congr_fun (hUm.prod (measurableSet_singleton 0)) fun p hp => ?_
    obtain ⟨-, hp2⟩ := hp
    rw [mem_singleton_iff] at hp2
    simp only [← hp2]
  set S : Set W := U ∩ {y | γp y = γm y} ∩ (fun y => q (y, 0)) ⁻¹' {0}ᶜ with hSdef
  have hS : MeasurableSet S :=
    (hUm.inter (measurableSet_eq_fun hp hm)).inter (hq0 (measurableSet_singleton 0).compl)
  have hν0 : ν S = 0 := measure_eq_zero_of_integral_eq h.isOpen (hγp.sub hγm) ν hq0
    (fun y => (Real.norm_eq_abs _).trans_le (h.abs_le (y, 0))) key' hS
    (fun y hy => hy.1.1) (fun y hy => sub_eq_zero.2 hy.1.2) (fun y hy => hy.2)
  rw [hν, Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS)] at hν0
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) hν0
  simp only [mem_ofPred_eq, not_imp] at hp
  obtain ⟨h2, h1, h3, h4⟩ := hp
  refine ⟨⟨⟨h1, h3⟩, ?_⟩, h1, h2⟩
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
  rwa [show ((p.1, 0) : W × ℝ) = p from Prod.ext rfl h2.symm]

open FlatJump in
/-- **The jump part on `U × {0}`**, measure form: `∫_A (γ⁺ - γ⁻) dy = ∫_{A × {0}} q dm` for every
measurable `A ⊆ U`. -/
theorem HasVertDeriv.setIntegral_trace_sub_eq {U : Set W} {δ : ℝ} {G : W × ℝ → ℝ}
    {m : Measure (W × ℝ)} {q : W × ℝ → ℝ} (h : HasVertDeriv U δ G m q) {γp γm : W → ℝ}
    (hp : Measurable γp) (hm : Measurable γm)
    (h1p : ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in U, ‖s⁻¹ * (∫ t in Ioo 0 s, G (y, t)) - γp y‖ₑ ≤ m (U ×ˢ Ioc 0 s))
    (h1m : ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in U, ‖s⁻¹ * (∫ t in Ioo (-s) 0, G (y, t)) - γm y‖ₑ ≤ m (U ×ˢ Ico (-s) 0))
    {A : Set W} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    ∫ y in A, (γp y - γm y) = ∫ p in A ×ˢ {0}, q p ∂m := by
  have hUm : MeasurableSet U := h.isOpen.measurableSet
  have hδ := h.pos
  obtain ⟨hγp, hγm, key⟩ := h.integral_trace_sub_eq hp hm h1p h1m
  have h0U : U ×ˢ ({0} : Set ℝ) ⊆ U ×ˢ Ioo (-δ) δ :=
    Set.prod_mono subset_rfl (singleton_subset_iff.2 ⟨neg_lt_zero.2 hδ, hδ⟩)
  have : IsFiniteMeasure (m.restrict (U ×ˢ ({0} : Set ℝ))) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top h.finite.ne (measure_mono h0U))
  set ν : Measure W := (m.restrict (U ×ˢ ({0} : Set ℝ))).map Prod.fst with hν
  have hq0 : Measurable fun y : W => q (y, 0) := h.measurable.comp measurable_prodMk_right
  have key' : ∀ ψ : W → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ y in U, ψ y * (γp y - γm y) = ∫ y, ψ y * q (y, 0) ∂ν := by
    intro ψ hψ hψc hψU
    rw [key ψ hψ hψc hψU, hν, integral_map (f := fun y => ψ y * q (y, 0))
      measurable_fst.aemeasurable (hψ.continuous.measurable.mul hq0).aestronglyMeasurable]
    refine setIntegral_congr_fun (hUm.prod (measurableSet_singleton 0)) fun p hp => ?_
    obtain ⟨-, hp2⟩ := hp
    rw [mem_singleton_iff] at hp2
    simp only [← hp2]
  rw [setIntegral_eq_of_integral_eq (f := fun y => γp y - γm y) h.isOpen (hγp.sub hγm) ν hq0
    (fun y => (Real.norm_eq_abs _).trans_le (h.abs_le (y, 0))) key' hA hAU, hν,
    setIntegral_map hA hq0.aestronglyMeasurable measurable_fst.aemeasurable,
    Measure.restrict_restrict (measurable_fst hA)]
  have e : Prod.fst ⁻¹' A ∩ U ×ˢ ({0} : Set ℝ) = A ×ˢ {0} := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hAU h.1, h.2⟩⟩
  rw [e]
  refine setIntegral_congr_fun (hA.prod (measurableSet_singleton 0)) fun p hp => ?_
  obtain ⟨-, hp2⟩ := hp
  rw [mem_singleton_iff] at hp2
  simp only [← hp2]

end BD
