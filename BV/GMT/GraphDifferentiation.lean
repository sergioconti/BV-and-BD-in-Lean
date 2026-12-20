/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.GraphMeasure
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Differentiation of measures on a Lipschitz graph

Let `Γ = lipGraph e g` with `‖e‖ = 1`, `g` Lipschitz, and `m + 1 = dim E`. Since
`ℋ^m(Γ ∩ B_r(x))` is comparable to `r^m` for `x ∈ Γ` (`GraphMeasure.lean`), Besicovitch's
differentiation theorem for the locally finite measure `ℋ^m ⌞ Γ` gives, at `ℋ^m`-a.e. `x ∈ Γ`:

* `ρ(B_r(x)) / r^m → 0` for every measure `ρ` that is locally finite and does not charge `Γ`;
* `r^{-m} ∫_{Γ ∩ B_r(x)} |f - f(x)| dℋ^m → 0` for every `f` that is locally integrable for
  `ℋ^m ⌞ Γ` (Lebesgue points).

Both hold also locally: in an open set `U`, for `ρ` finite on compact subsets of `U` with
`ρ(Γ ∩ U) = 0`, and for `f` integrable on `Γ ∩ K` for every compact `K ⊆ U`.

## Main declarations

* `ae_tendsto_measure_ball_lipGraph`, `ae_tendsto_measure_ball_lipGraph_of_isOpen`
* `ae_tendsto_lintegral_lipGraph`, `ae_tendsto_lintegral_lipGraph_of_isOpen`
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {e : E} {g : E → ℝ} {L : ℝ≥0} {m : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- An open set is a countable union of balls whose closures it contains. -/
theorem exists_countable_balls_subset {U : Set E} (hU : IsOpen U) :
    ∃ (t : Set E) (s : E → ℝ), t.Countable ∧ (∀ q ∈ t, 0 < s q ∧ closedBall q (s q) ⊆ U) ∧
      U ⊆ ⋃ q ∈ t, ball q (s q) := by
  have h : ∀ x, ∃ r : ℝ, x ∈ U → 0 < r ∧ closedBall x r ⊆ U := fun x ↦ by
    by_cases hx : x ∈ U
    · obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
      exact ⟨r, fun _ ↦ ⟨hr, h⟩⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose s hs using h
  obtain ⟨t, ht, htc, hc⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x ↦ ball x (s x)) (s := U)
    fun x hx ↦ mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hs x hx).1)
  exact ⟨t, s, htc, fun x hx ↦ hs x (ht hx), hc⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem eventually_ball_subset_of_mem_ball {q x : E} {s : ℝ} (hx : x ∈ ball q s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ball x r ⊆ ball q s := by
  have h : 0 < s - dist x q := sub_pos.2 hx
  filter_upwards [Ioo_mem_nhdsGT h] with r hr
  exact ball_subset_ball' (by linarith [hr.2])

/-- The key comparison: if `F(r) ≤ G(r)` and `G(r) / ℋ^m(Γ ∩ B̄_r(x)) → 0` at `x ∈ Γ`, then
`F(r) / r^m → 0`. -/
theorem tendsto_div_pow_of_tendsto_div_lipGraph (hm : m + 1 = finrank ℝ E) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) {x : E} (hx : x ∈ lipGraph e g) {F G : ℝ → ℝ≥0∞}
    (hFG : ∀ r, 0 < r → F r ≤ G r)
    (hG : Tendsto (fun r ↦ G r / μH[(m : ℝ)].restrict (lipGraph e g) (closedBall x r))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ F r / ENNReal.ofReal (r ^ m)) (𝓝[>] 0) (𝓝 0) := by
  set C : ℝ≥0∞ := ((1 + L : ℝ≥0) : ℝ≥0∞) ^ m * (2 ^ m * 2 ^ m)
  have hC : C ≠ ⊤ := by finiteness
  have hlim : Tendsto (fun r ↦ G r / μH[(m : ℝ)].restrict (lipGraph e g) (closedBall x r) * C)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hG (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hpos : μH[(m : ℝ)].restrict (lipGraph e g) (closedBall x r) ≠ 0 := by
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
    refine (lt_of_lt_of_le ?_ (measure_mono (inter_comm (lipGraph e g) (ball x r) ▸
      inter_subset_inter_left _ ball_subset_closedBall))).ne'
    refine lt_of_lt_of_le ?_ (le_hausdorffMeasure_lipGraph_inter_ball hm he hg hx hr)
    have : 0 < r / (1 + L) := div_pos hr (by positivity)
    positivity
  have hup : μH[(m : ℝ)].restrict (lipGraph e g) (closedBall x r) ≤ C * ENNReal.ofReal (r ^ m) := by
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm]
    calc μH[(m : ℝ)] (lipGraph e g ∩ closedBall x r)
        ≤ μH[(m : ℝ)] (lipGraph e g ∩ ball x (2 * r)) :=
          measure_mono (inter_subset_inter_right _ (closedBall_subset_ball (by linarith)))
      _ ≤ ((1 + L : ℝ≥0) : ℝ≥0∞) ^ m * (2 ^ m * ENNReal.ofReal (2 * r) ^ m) :=
          hausdorffMeasure_lipGraph_inter_ball_le hm he hg x (by linarith)
      _ = C * ENNReal.ofReal (r ^ m) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_pow,
            ENNReal.ofReal_pow hr.le]
          ring
  have hfin : μH[(m : ℝ)].restrict (lipGraph e g) (closedBall x r) ≠ ⊤ :=
    (hup.trans_lt (by finiteness)).ne
  set M := μH[(m : ℝ)].restrict (lipGraph e g) (closedBall x r)
  refine ENNReal.div_le_of_le_mul ?_
  calc F r ≤ G r := hFG r hr
    _ = G r / M * M := (ENNReal.div_mul_cancel hpos hfin).symm
    _ ≤ G r / M * (C * ENNReal.ofReal (r ^ m)) := by gcongr
    _ = _ := by ring

/-- **Differentiation on a Lipschitz graph, singular measures**: for a locally finite measure `ρ`
with `ρ(Γ) = 0`, `ρ(B_r(x)) / r^m → 0` at `ℋ^m`-a.e. `x ∈ Γ`. -/
theorem ae_tendsto_measure_ball_lipGraph (hm : m + 1 = finrank ℝ E) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) (ρ : Measure E) [IsLocallyFiniteMeasure ρ]
    (hρ : ρ (lipGraph e g) = 0) :
    ∀ᵐ x ∂μH[(m : ℝ)], x ∈ lipGraph e g →
      Tendsto (fun r ↦ ρ (ball x r) / ENNReal.ofReal (r ^ m)) (𝓝[>] 0) (𝓝 0) := by
  have hΓ : MeasurableSet (lipGraph e g) := (isClosed_lipGraph e hg.continuous).measurableSet
  have := isFiniteMeasureOnCompacts_restrict_lipGraph hm he hg
  have hsing : ρ ⟂ₘ μH[(m : ℝ)].restrict (lipGraph e g) := ⟨lipGraph e g, hΓ, hρ, by
    rw [Measure.restrict_apply hΓ.compl, compl_inter_self, measure_empty]⟩
  have h0 := (Measure.rnDeriv_eq_zero ρ _).2 hsing
  refine (ae_restrict_iff' hΓ).1 ?_
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ρ (μH[(m : ℝ)].restrict (lipGraph e g)), h0,
    ae_restrict_mem hΓ] with x hx hx0 hxΓ
  rw [hx0, Pi.zero_apply] at hx
  exact tendsto_div_pow_of_tendsto_div_lipGraph hm he hg hxΓ
    (fun r _ ↦ measure_mono ball_subset_closedBall) hx

/-- **Lebesgue points on a Lipschitz graph**: for `f` locally integrable for `ℋ^m ⌞ Γ`,
`r^{-m} ∫_{Γ ∩ B_r(x)} |f - f(x)| dℋ^m → 0` at `ℋ^m`-a.e. `x ∈ Γ`. -/
theorem ae_tendsto_lintegral_lipGraph (hm : m + 1 = finrank ℝ E) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : LocallyIntegrable f (μH[(m : ℝ)].restrict (lipGraph e g))) :
    ∀ᵐ x ∂μH[(m : ℝ)], x ∈ lipGraph e g →
      Tendsto (fun r ↦ (∫⁻ y in lipGraph e g ∩ ball x r, ‖f y - f x‖ₑ ∂μH[(m : ℝ)]) /
        ENNReal.ofReal (r ^ m)) (𝓝[>] 0) (𝓝 0) := by
  have hΓ : MeasurableSet (lipGraph e g) := (isClosed_lipGraph e hg.continuous).measurableSet
  have := isFiniteMeasureOnCompacts_restrict_lipGraph hm he hg
  refine (ae_restrict_iff' hΓ).1 ?_
  filter_upwards [(Besicovitch.vitaliFamily
    (μH[(m : ℝ)].restrict (lipGraph e g))).ae_tendsto_lintegral_eNorm_sub_div
    hf, ae_restrict_mem hΓ] with x hx hxΓ
  refine tendsto_div_pow_of_tendsto_div_lipGraph hm he hg hxΓ (fun r _ ↦ ?_)
    (hx.comp (Besicovitch.tendsto_filterAt _ x))
  rw [Measure.restrict_restrict isClosed_closedBall.measurableSet]
  exact lintegral_mono_set fun y hy ↦ ⟨ball_subset_closedBall hy.2, hy.1⟩

/-- **Differentiation on a Lipschitz graph, local form**: in an open set `U`, for `ρ` finite on
compact subsets of `U` with `ρ(Γ ∩ U) = 0`, `ρ(B_r(x)) / r^m → 0` at `ℋ^m`-a.e. `x ∈ Γ ∩ U`. -/
theorem ae_tendsto_measure_ball_lipGraph_of_isOpen (hm : m + 1 = finrank ℝ E) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) {U : Set E} (hU : IsOpen U) (ρ : Measure E)
    (hρK : ∀ K ⊆ U, IsCompact K → ρ K < ⊤) (hρ : ρ (lipGraph e g ∩ U) = 0) :
    ∀ᵐ x ∂μH[(m : ℝ)], x ∈ lipGraph e g → x ∈ U →
      Tendsto (fun r ↦ ρ (ball x r) / ENNReal.ofReal (r ^ m)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨t, s, htc, hts, hcov⟩ := exists_countable_balls_subset hU
  have key : ∀ q ∈ t, ∀ᵐ x ∂μH[(m : ℝ)], x ∈ lipGraph e g → x ∈ ball q (s q) →
      Tendsto (fun r ↦ ρ (ball x r) / ENNReal.ofReal (r ^ m)) (𝓝[>] 0) (𝓝 0) := by
    intro q hq
    have : IsFiniteMeasure (ρ.restrict (ball q (s q))) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono ball_subset_closedBall).trans_lt
        (hρK _ (hts q hq).2 (isCompact_closedBall q (s q)))⟩
    filter_upwards [ae_tendsto_measure_ball_lipGraph hm he hg (ρ.restrict (ball q (s q)))
      (by rw [Measure.restrict_apply (isClosed_lipGraph e hg.continuous).measurableSet]
          exact measure_mono_null (inter_subset_inter_right _
            (ball_subset_closedBall.trans (hts q hq).2)) hρ)] with x hx hxΓ hxq
    refine (hx hxΓ).congr' ?_
    filter_upwards [(eventually_ball_subset_of_mem_ball hxq)] with r hr
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 hr]
  filter_upwards [(ae_ball_iff htc).2 key] with x hx hxΓ hxU
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hcov hxU)
  exact hx q hq hxΓ hxq

/-- **Lebesgue points on a Lipschitz graph, local form**: in an open set `U`, for `f` integrable
on `Γ ∩ K` for every compact `K ⊆ U`, `r^{-m} ∫_{Γ ∩ B_r(x)} |f - f(x)| dℋ^m → 0` at `ℋ^m`-a.e.
`x ∈ Γ ∩ U`. -/
theorem ae_tendsto_lintegral_lipGraph_of_isOpen (hm : m + 1 = finrank ℝ E) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) {U : Set E} (hU : IsOpen U) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F}
    (hf : ∀ K ⊆ U, IsCompact K → IntegrableOn f (lipGraph e g ∩ K) μH[(m : ℝ)]) :
    ∀ᵐ x ∂μH[(m : ℝ)], x ∈ lipGraph e g → x ∈ U →
      Tendsto (fun r ↦ (∫⁻ y in lipGraph e g ∩ ball x r, ‖f y - f x‖ₑ ∂μH[(m : ℝ)]) /
        ENNReal.ofReal (r ^ m)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨t, s, htc, hts, hcov⟩ := exists_countable_balls_subset hU
  have hΓ : MeasurableSet (lipGraph e g) := (isClosed_lipGraph e hg.continuous).measurableSet
  have key : ∀ q ∈ t, ∀ᵐ x ∂μH[(m : ℝ)], x ∈ lipGraph e g → x ∈ ball q (s q) →
      Tendsto (fun r ↦ (∫⁻ y in lipGraph e g ∩ ball x r, ‖f y - f x‖ₑ ∂μH[(m : ℝ)]) /
        ENNReal.ofReal (r ^ m)) (𝓝[>] 0) (𝓝 0) := by
    intro q hq
    set fq := (ball q (s q)).indicator f
    have hfq : LocallyIntegrable fq (μH[(m : ℝ)].restrict (lipGraph e g)) := by
      refine Integrable.locallyIntegrable ?_
      rw [integrable_indicator_iff measurableSet_ball, IntegrableOn,
        Measure.restrict_restrict measurableSet_ball]
      exact (hf _ (hts q hq).2 (isCompact_closedBall q (s q))).mono_set
        (fun y hy ↦ ⟨hy.2, ball_subset_closedBall hy.1⟩)
    filter_upwards [ae_tendsto_lintegral_lipGraph hm he hg hfq] with x hx hxΓ hxq
    refine (hx hxΓ).congr' ?_
    filter_upwards [(eventually_ball_subset_of_mem_ball hxq)] with r hr
    congr 1
    refine setLIntegral_congr_fun (hΓ.inter measurableSet_ball) fun y hy ↦ ?_
    simp only [fq, indicator_of_mem (hr hy.2), indicator_of_mem hxq]
  filter_upwards [(ae_ball_iff htc).2 key] with x hx hxΓ hxU
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hcov hxU)
  exact hx q hq hxΓ hxq

end BV
