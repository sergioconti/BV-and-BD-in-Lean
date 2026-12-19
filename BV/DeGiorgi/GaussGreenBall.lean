/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.BallCutoff
import BV.DeGiorgi.ReducedBoundary
import BV.Perimeter.Coarea.LayerCake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gauss–Green on balls: `|Df(B_r)| ≤ (d/dr) |A ∩ B_r|`

For a measurable set `A` write `g_A(r)` for the density of the radial pushforward of
`volume⌞A` under `y ↦ ‖y - x‖` (it exists since this pushforward is dominated by the one of
`volume`, whose density is `n ω_n r^{n-1}`); `|A ∩ B_r| = ∫_0^r g_A`. For `f = 1_A ∈ BV(Ω)`
and almost every `r` we show `‖Df(B_r)‖ ≤ g_A(r)` and also `‖Df(B_r)‖ ≤ g_{Aᶜ}(r)`.
Proof: `Df(B_r)(v) = lim_ε ∫ ballCutoff dD_vf = -lim ∫_A ∂_v ballCutoff`, bounded by
`‖v‖ ∫ g_A(s) (ramp 1)'((r-s)/ε)/ε ds → ‖v‖ g_A(r)` at Lebesgue points of `g_A`; for the
complement use `∫ ∂_v φ = 0`.

## Main declarations

* `radialMeasure`, `radialDensity`: the radial pushforward of `volume⌞A` and its density `g_A`.
* `volume_inter_closedBall_eq`: `|A ∩ B_r(x)| = ∫_0^r g_A`.
* `MemBV.norm_derivOn_ball_le`: Gauss–Green on balls, `‖Df(B_r)‖ ≤ g_A(r)` for a.e. `r`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology LineDeriv
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- Pushforward of `volume⌞A` under `y ↦ ‖y - x‖`. -/
def radialMeasure (A : Set E) (x : E) : Measure ℝ :=
  (volume.restrict A).map fun y ↦ ‖y - x‖

/-- Its density with respect to Lebesgue measure. -/
def radialDensity (A : Set E) (x : E) : ℝ → ℝ≥0∞ := (radialMeasure A x).rnDeriv volume

theorem measurable_norm_sub (x : E) : Measurable fun y : E ↦ ‖y - x‖ :=
  (continuous_norm.comp (continuous_id.sub continuous_const)).measurable

theorem radialMeasure_apply {A : Set E} (_hA : MeasurableSet A) (x : E) {S : Set ℝ}
    (hS : MeasurableSet S) :
    radialMeasure A x S = volume (A ∩ (fun y : E ↦ ‖y - x‖) ⁻¹' S) := by
  rw [radialMeasure, Measure.map_apply (measurable_norm_sub x) hS,
    Measure.restrict_apply (measurable_norm_sub x hS), inter_comm]

theorem radialMeasure_Ioc {A : Set E} (_hA : MeasurableSet A) (x : E) {a b : ℝ} :
    radialMeasure A x (Ioc a b) = volume (A ∩ (closedBall x b \ closedBall x a)) := by
  rw [radialMeasure_apply _hA x measurableSet_Ioc]
  congr 2
  ext y
  simp [dist_eq_norm, not_le, and_comm]

theorem radialMeasure_le_univ (A : Set E) (x : E) : radialMeasure A x ≤ radialMeasure univ x :=
  Measure.map_mono (Measure.restrict_mono (subset_univ A) le_rfl) (measurable_norm_sub x)

theorem radialMeasure_lt_top (A : Set E) (x : E) {S : Set ℝ} {R : ℝ} (hS : S ⊆ Iic R) :
    radialMeasure A x S < ∞ := by
  refine lt_of_le_of_lt (measure_mono hS) ?_
  rw [radialMeasure, Measure.map_apply (measurable_norm_sub x) measurableSet_Iic]
  refine lt_of_le_of_lt (Measure.restrict_le_self _) ?_
  refine lt_of_le_of_lt (measure_mono ?_) (measure_closedBall_lt_top (x := x) (r := R))
  intro y hy
  simpa [dist_eq_norm] using hy

instance (A : Set E) (x : E) : IsFiniteMeasureOnCompacts (radialMeasure A x) :=
  ⟨fun K hK ↦ by
    obtain ⟨R, hR⟩ := hK.bddAbove
    exact (radialMeasure_lt_top A x (R := R) fun t ht ↦ hR ht)⟩

theorem volume_closedBall_eq_max [Nontrivial E] (x : E) (t : ℝ) :
    volume (closedBall x t) =
      ENNReal.ofReal ((max t 0) ^ Module.finrank ℝ E) * volume (ball (0 : E) 1) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [max_eq_left ht, Measure.addHaar_closedBall _ x ht]
  · rw [max_eq_right ht.le, closedBall_eq_empty.2 ht, measure_empty,
      zero_pow Module.finrank_pos.ne']
    simp

theorem radialMeasure_univ_Ioc [Nontrivial E] (x : E) {a b : ℝ} (hab : a < b) :
    radialMeasure univ x (Ioc a b) =
      ENNReal.ofReal (((max b 0) ^ Module.finrank ℝ E - (max a 0) ^ Module.finrank ℝ E) *
        (volume (ball (0 : E) 1)).toReal) := by
  rw [radialMeasure_Ioc MeasurableSet.univ x, univ_inter,
    measure_sdiff (closedBall_subset_closedBall hab.le) measurableSet_closedBall.nullMeasurableSet
      (measure_closedBall_lt_top).ne,
    volume_closedBall_eq_max, volume_closedBall_eq_max]
  have hV : volume (ball (0 : E) 1) = ENNReal.ofReal (volume (ball (0 : E) 1)).toReal :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hle : (max a 0) ^ Module.finrank ℝ E ≤ (max b 0) ^ Module.finrank ℝ E :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab.le le_rfl) _
  rw [ENNReal.ofReal_mul (sub_nonneg.2 hle), ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
    ← ENNReal.ofReal_sub _ (pow_nonneg (le_max_right _ _) _), ← hV]

/-- The density of the radial pushforward of Lebesgue measure: `n ω_n s^{n-1}` on `(0,∞)`. -/
def shellDensity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] (s : ℝ) : ℝ≥0∞ :=
  (Ioi (0 : ℝ)).indicator
    (fun s ↦ ENNReal.ofReal (Module.finrank ℝ E * (volume (ball (0 : E) 1)).toReal *
      s ^ (Module.finrank ℝ E - 1))) s

theorem measurable_shellDensity : Measurable (shellDensity E) :=
  (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioi

theorem withDensity_shellDensity_Ioc [Nontrivial E] {a b : ℝ} (hab : a < b) :
    (volume.withDensity (shellDensity E)) (Ioc a b) =
      ENNReal.ofReal (((max b 0) ^ Module.finrank ℝ E - (max a 0) ^ Module.finrank ℝ E) *
        (volume (ball (0 : E) 1)).toReal) := by
  set n := Module.finrank ℝ E with hn
  set c := (volume (ball (0 : E) 1)).toReal with hc
  have hn0 : 0 < n := Module.finrank_pos
  rw [withDensity_apply _ measurableSet_Ioc]
  simp only [shellDensity]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hset : Ioi (0 : ℝ) ∩ Ioc a b = Ioc (max a 0) (max b 0) := by
    ext s
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff, le_max_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h1, h0⟩, Or.inl h2⟩
    · rintro ⟨⟨h1, h0⟩, h2 | h2⟩
      · exact ⟨h0, h1, h2⟩
      · exact absurd h2 (not_le.2 h0)
  rw [hset]
  have hle : max a 0 ≤ max b 0 := max_le_max hab.le le_rfl
  have hint :
      IntegrableOn (fun s : ℝ ↦ (n : ℝ) * c * s ^ (n - 1)) (Ioc (max a 0) (max b 0)) volume :=
    (continuous_const.mul (continuous_id.pow _)).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint ?_, ← intervalIntegral.integral_of_le hle]
  · congr 1
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hn0]
    have : (n : ℝ) ≠ 0 := by positivity
    have h1 : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub hn0]; ring
    field_simp
    rw [h1]; ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have : 0 < s := lt_of_le_of_lt (le_max_right _ _) hs.1
    positivity

theorem radialMeasure_univ [Nontrivial E] (x : E) :
    radialMeasure univ x = volume.withDensity (shellDensity E) := by
  refine Measure.ext_of_Ioc' _ _ (fun a b hab ↦ ?_) (fun a b hab ↦ ?_)
  · exact (radialMeasure_lt_top univ x (R := b) Ioc_subset_Iic_self).ne
  · rw [radialMeasure_univ_Ioc x hab, withDensity_shellDensity_Ioc hab]

theorem radialMeasure_absolutelyContinuous [Nontrivial E] {A : Set E} (_hA : MeasurableSet A)
    (x : E) : radialMeasure A x ≪ (volume : Measure ℝ) :=
  ((Measure.absolutelyContinuous_of_le (radialMeasure_le_univ A x)).trans
    (radialMeasure_univ x ▸ withDensity_absolutelyContinuous _ _))

/-- `|A ∩ B_r(x)| = ∫_0^r g_A`. -/
theorem volume_inter_closedBall_eq [Nontrivial E] {A : Set E} (hA : MeasurableSet A) (x : E)
    {r : ℝ} (_hr : 0 ≤ r) :
    volume (A ∩ closedBall x r) = ∫⁻ s in Ioc 0 r, radialDensity A x s := by
  rw [radialDensity, Measure.setLIntegral_rnDeriv (radialMeasure_absolutelyContinuous hA x),
    radialMeasure_Ioc hA, closedBall_zero]
  have : A ∩ (closedBall x r \ {x}) =ᵐ[volume] A ∩ closedBall x r := by
    refine (ae_eq_set_inter .rfl ?_)
    simpa using (sdiff_null_ae_eq_self (measure_singleton x) (s := closedBall x r))
  exact measure_congr this.symm

theorem radialMeasure_add_compl {A : Set E} (hA : MeasurableSet A) (x : E) :
    radialMeasure A x + radialMeasure Aᶜ x = radialMeasure univ x := by
  rw [radialMeasure, radialMeasure, radialMeasure, ← Measure.map_add _ _ (measurable_norm_sub x),
    Measure.restrict_add_restrict_compl hA, Measure.restrict_univ]

/-- `g_A + g_{Aᶜ} = n ω_n s^{n-1}` a.e. on `(0, ∞)`. -/
theorem radialDensity_add_compl [Nontrivial E] {A : Set E} (hA : MeasurableSet A) (x : E) :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), radialDensity A x s + radialDensity Aᶜ x s =
      ENNReal.ofReal (Module.finrank ℝ E * (volume (ball (0 : E) 1)).toReal *
        s ^ (Module.finrank ℝ E - 1)) := by
  have h1 := Measure.rnDeriv_add' (radialMeasure A x) (radialMeasure Aᶜ x) volume
  have h2 := Measure.rnDeriv_withDensity (volume : Measure ℝ) (measurable_shellDensity (E := E))
  rw [radialMeasure_add_compl hA x, radialMeasure_univ] at h1
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_mem measurableSet_Ioi]
    with s h1s h2s hs
  have := h1s.symm.trans h2s
  simpa [shellDensity, hs, radialDensity] using this

section Kernel

theorem deriv_ramp_eq_div {ε : ℝ} (_hε : 0 < ε) (s : ℝ) :
    deriv (ramp ε) s = deriv (ramp 1) (s / ε) / ε := by
  have h := (hasDerivAt_ramp one_pos (s / ε)).comp s ((hasDerivAt_id s).div_const ε)
  have : ramp ε = ramp 1 ∘ fun s ↦ id s / ε := by
    ext t; simp [ramp, div_one]
  rw [this, h.deriv]; simp [div_eq_mul_inv, mul_comm]

/-- The approximate identity `κ_ε(s) = (ramp ε)'(r - s)`. -/
theorem integral_kernel_mul_tendsto {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) {r : ℝ}
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hlp : Tendsto (fun k ↦ ⨍ y in closedBall (r - ε k / 2) (ε k / 2), ‖g y - g r‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ s, deriv (ramp (ε k)) (r - s) * g s) atTop (𝓝 (g r)) := by
  obtain ⟨M, hM⟩ := (HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 1))
    (fun s hs ↦ deriv_ramp_eq_zero_of_not_mem one_pos hs)).exists_bound_of_continuous
    (continuous_deriv_ramp one_pos)
  have hκc (k) : Continuous fun s ↦ deriv (ramp (ε k)) (r - s) :=
    (continuous_deriv_ramp (hε k)).comp (continuous_const.sub continuous_id)
  have hκs (k) : HasCompactSupport fun s ↦ deriv (ramp (ε k)) (r - s) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := r - ε k) (b := r)) fun s hs ↦ ?_
    refine deriv_ramp_eq_zero_of_not_mem (hε k) fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
  have hκ1 (k) : ∫ s, deriv (ramp (ε k)) (r - s) = 1 := by
    rw [integral_sub_left_eq_self (fun s ↦ deriv (ramp (ε k)) s) volume r,
      integral_deriv_ramp (hε k)]
  have hκM (k) (s : ℝ) : deriv (ramp (ε k)) (r - s) ≤ M / ε k := by
    rw [deriv_ramp_eq_div (hε k)]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (by simpa using hM ((r - s) / ε k)))
      (hε k).le
  have hint (k) : Integrable (fun s ↦ deriv (ramp (ε k)) (r - s) * g s) := by
    simpa only [smul_eq_mul] using hg.integrable_smul_left_of_hasCompactSupport (hκc k) (hκs k)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hlp.const_mul M)
  have hεk := hε k
  set S : Set ℝ := closedBall (r - ε k / 2) (ε k / 2) with hSdef
  have hS : S = Icc (r - ε k) r := by
    rw [hSdef, Real.closedBall_eq_Icc]; congr 1 <;> ring
  have hSr : volume.real S = ε k := by
    rw [hSdef, Real.volume_real_closedBall (by linarith)]; ring
  have hhl : LocallyIntegrable (fun s ↦ g s - g r) volume := hg.sub (locallyIntegrable_const _)
  have hSint : IntegrableOn (fun s ↦ ‖g s - g r‖) S :=
    (hhl.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  have hkh : Integrable (fun s ↦ deriv (ramp (ε k)) (r - s) * (g s - g r)) := by
    simpa only [smul_eq_mul] using hhl.integrable_smul_left_of_hasCompactSupport (hκc k) (hκs k)
  have hkey : (∫ s, deriv (ramp (ε k)) (r - s) * g s) - g r =
      ∫ s, deriv (ramp (ε k)) (r - s) * (g s - g r) := by
    simp_rw [mul_sub]
    rw [integral_sub (hint k) ((hκc k).integrable_of_hasCompactSupport (hκs k) |>.mul_const _),
      integral_mul_const, hκ1 k, one_mul]
  rw [hkey]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h0 : ∀ s ∈ Sᶜ, deriv (ramp (ε k)) (r - s) * ‖g s - g r‖ = 0 := by
    intro s hs
    rw [hS] at hs
    rw [deriv_ramp_eq_zero_of_not_mem hεk (fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩),
      zero_mul]
  calc ∫ s, ‖deriv (ramp (ε k)) (r - s) * (g s - g r)‖
      = ∫ s, deriv (ramp (ε k)) (r - s) * ‖g s - g r‖ := by
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        simp only [norm_mul, Real.norm_of_nonneg (deriv_ramp_nonneg hεk _)]
    _ = ∫ s in S, deriv (ramp (ε k)) (r - s) * ‖g s - g r‖ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
    _ ≤ ∫ s in S, M / ε k * ‖g s - g r‖ := by
        refine setIntegral_mono_on ?_ (hSint.const_mul _) measurableSet_closedBall fun s _ ↦ ?_
        · exact (hkh.norm.congr (ae_of_all _ fun s ↦ by
            simp only [norm_mul, Real.norm_of_nonneg (deriv_ramp_nonneg hεk _)])).integrableOn
        · exact mul_le_mul_of_nonneg_right (hκM k s) (norm_nonneg _)
    _ = M * ⨍ y in S, ‖g y - g r‖ := by
        rw [integral_const_mul, setAverage_eq, hSr, smul_eq_mul]
        field_simp
end Kernel

section GaussGreen

theorem ballCutoff_pos_aux (r : ℝ) (hr : 0 < r) (k : ℕ) : 0 < r / ((k : ℝ) + 2) := by positivity

theorem ballCutoff_lt_aux (r : ℝ) (hr : 0 < r) (k : ℕ) : r / ((k : ℝ) + 2) < r :=
  div_lt_self hr (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])

/-- Approximating `D_v f (B_r)` by testing against the radial cutoffs. -/
theorem tendsto_lineDerivOp_ballCutoff {f : E → ℝ} (hf : MemBV Ω f) (v : E) {x : E} {r : ℝ}
    (hr : 0 < r) (hΩ : closedBall x r ⊆ (Ω : Set E)) :
    Tendsto (fun k : ℕ ↦ ∂_{v} (ofFun Ω f volume ⊤)
        (ballCutoffTest (ballCutoff_pos_aux r hr k) (ballCutoff_lt_aux r hr k) hΩ))
      atTop (𝓝 (lineDerivMeasure Ω f v (Subtype.val ⁻¹' ball x r))) := by
  set s := lineDerivMeasure Ω f v with hs
  have hopen : MeasurableSet (Subtype.val ⁻¹' ball x r : Set Ω) :=
    (isOpen_ball.preimage continuous_subtype_val).measurableSet
  have hlim (m : Measure Ω) [IsFiniteMeasure m] :
      Tendsto (fun k : ℕ ↦ ∫ y : Ω, ballCutoff x r (r / ((k : ℝ) + 2)) (y : E) ∂m) atTop
        (𝓝 (m.real (Subtype.val ⁻¹' ball x r))) := by
    rw [← integral_indicator_one hopen]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun k ↦ ?_) (integrable_const _)
      (fun k ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · exact (((contDiff_ballCutoff (ballCutoff_pos_aux r hr k)
        (ballCutoff_lt_aux r hr k)).continuous.comp continuous_subtype_val)).aestronglyMeasurable
    · refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_of_nonneg (ballCutoff_nonneg _ _ _ _)]
      exact ballCutoff_le_one _ _ _ _
    · have := tendsto_ballCutoff x hr (y : E)
      convert this using 2
      by_cases hy : (y : E) ∈ ball x r <;> simp [indicator, hy]
  have h1 := (hlim s.toJordanDecomposition.posPart).sub (hlim s.toJordanDecomposition.negPart)
  have h2 : s (Subtype.val ⁻¹' ball x r) =
      s.toJordanDecomposition.posPart.real (Subtype.val ⁻¹' ball x r) -
        s.toJordanDecomposition.negPart.real (Subtype.val ⁻¹' ball x r) := by
    have := congrArg (fun t : SignedMeasure Ω ↦ t (Subtype.val ⁻¹' ball x r))
      s.toSignedMeasure_toJordanDecomposition
    rw [JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.toSignedMeasure_apply_measurable hopen,
      Measure.toSignedMeasure_apply_measurable hopen] at this
    exact this.symm
  rw [h2]
  refine h1.congr fun k ↦ ?_
  rw [hf.lineDerivOp_ofFun_apply v]
  rfl

theorem integral_lineDerivOp_testFunction (φ : 𝓓(Ω, ℝ)) (v : E) : ∫ y, (∂_{v} φ) y = 0 := by
  have := integral_divCLM_eq_zero (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)
  simpa only [divCLM_postcompCLM_toSpanSingleton] using this

theorem integrable_lineDerivOp_testFunction (φ : 𝓓(Ω, ℝ)) (v : E) :
    Integrable (fun y ↦ (∂_{v} φ) y) :=
  (∂_{v} φ).continuous.integrable_of_hasCompactSupport (∂_{v} φ).hasCompactSupport

theorem lineDerivOp_ofFun_indicator {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) (v : E) (φ : 𝓓(Ω, ℝ)) :
    ∂_{v} (ofFun Ω (A.indicator fun _ ↦ (1 : ℝ)) volume ⊤) φ = -∫ y in A, (∂_{v} φ) y := by
  rw [lineDerivOp_apply_apply, map_neg, ofFun_apply hf.1.locallyIntegrableOn]
  congr 1
  rw [← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ A <;> simp [hy]

theorem abs_integral_set_lineDerivOp {A : Set E} (hA : MeasurableSet A) (φ : 𝓓(Ω, ℝ)) (v : E) :
    |∫ y in A, (∂_{v} φ) y| = |∫ y in Aᶜ, (∂_{v} φ) y| := by
  have := integral_add_compl hA (integrable_lineDerivOp_testFunction φ v)
  rw [integral_lineDerivOp_testFunction] at this
  rw [eq_neg_of_add_eq_zero_left this, abs_neg]

theorem abs_lineDerivOp_ballCutoffTest_le {x : E} {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (hΩ : closedBall x r ⊆ (Ω : Set E)) (v y : E) :
    |(∂_{v} (ballCutoffTest hε hεr hΩ)) y| ≤ ‖v‖ * deriv (ramp ε) (r - ‖y - x‖) := by
  have hd : DifferentiableAt ℝ (ballCutoff x r ε) y :=
    ((contDiff_ballCutoff hε hεr).differentiable (by simp)) y
  have h1 : (∂_{v} (ballCutoffTest hε hεr hΩ)) y = lineDeriv ℝ (ballCutoff x r ε) y v := by
    rw [TestFunction.lineDerivOp_apply']
    exact ((hd.hasFDerivAt.hasLineDerivAt v).lineDeriv).symm
  rw [h1, deriv_ramp_eq_div hε]
  exact abs_lineDeriv_ballCutoff_le hε hεr v y

theorem integral_set_kernel_eq [Nontrivial E] {B : Set E} (hB : MeasurableSet B) (x : E) {r ε : ℝ}
    (hε : 0 < ε) :
    ∫ y in B, deriv (ramp ε) (r - ‖y - x‖) =
      ∫ s, deriv (ramp ε) (r - s) * (radialDensity B x s).toReal := by
  have hF : Continuous fun s : ℝ ↦ deriv (ramp ε) (r - s) :=
    (continuous_deriv_ramp hε).comp (continuous_const.sub continuous_id)
  have h1 := integral_map (μ := volume.restrict B) (measurable_norm_sub x).aemeasurable
    (f := fun s : ℝ ↦ deriv (ramp ε) (r - s)) hF.aestronglyMeasurable
  have h2 := integral_toReal_rnDeriv_mul (radialMeasure_absolutelyContinuous hB x)
    (f := fun s : ℝ ↦ deriv (ramp ε) (r - s))
  calc ∫ y in B, deriv (ramp ε) (r - ‖y - x‖)
      = ∫ s, deriv (ramp ε) (r - s) ∂(radialMeasure B x) := h1.symm
    _ = ∫ s, (radialDensity B x s).toReal * deriv (ramp ε) (r - s) := h2.symm
    _ = _ := by simp_rw [mul_comm ((radialDensity B x _).toReal)]

theorem abs_lineDerivOp_ballCutoffTest_le_integral [Nontrivial E] {A : Set E}
    (hA : MeasurableSet A) (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) (v : E) {x : E}
    {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r) (hΩ : closedBall x r ⊆ (Ω : Set E)) {B : Set E}
    (hB : B = A ∨ B = Aᶜ) :
    |∂_{v} (ofFun Ω (A.indicator fun _ ↦ (1 : ℝ)) volume ⊤) (ballCutoffTest hε hεr hΩ)| ≤
      ‖v‖ * ∫ s, deriv (ramp ε) (r - s) * (radialDensity B x s).toReal := by
  have hBm : MeasurableSet B := by rcases hB with rfl | rfl; exacts [hA, hA.compl]
  set φ := ballCutoffTest hε hεr hΩ
  have hΨc : Continuous fun y : E ↦ deriv (ramp ε) (r - ‖y - x‖) :=
    (continuous_deriv_ramp hε).comp (continuous_const.sub (continuous_norm.comp
      (continuous_id.sub continuous_const)))
  have hΨs : HasCompactSupport fun y : E ↦ deriv (ramp ε) (r - ‖y - x‖) := by
    refine HasCompactSupport.intro (isCompact_closedBall x r) fun y hy ↦ ?_
    refine deriv_ramp_eq_zero_of_not_mem hε fun h ↦ hy ?_
    rw [mem_closedBall, dist_eq_norm]
    linarith [h.1]
  rw [lineDerivOp_ofFun_indicator hA hf, abs_neg, ← integral_set_kernel_eq hBm x hε]
  have hAB : |∫ y in A, (∂_{v} φ) y| = |∫ y in B, (∂_{v} φ) y| := by
    rcases hB with rfl | rfl
    · rfl
    · exact abs_integral_set_lineDerivOp hA φ v
  rw [hAB, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ ?_ hBm fun y _ ↦ ?_)
  · exact (integrable_lineDerivOp_testFunction φ v).norm.integrableOn
  · exact ((hΨc.integrable_of_hasCompactSupport hΨs).const_mul _).integrableOn
  · rw [Real.norm_eq_abs]
    exact abs_lineDerivOp_ballCutoffTest_le hε hεr hΩ v y

theorem locallyIntegrable_radialDensity [Nontrivial E] (B : Set E) (x : E) :
    LocallyIntegrable (fun s ↦ (radialDensity B x s).toReal) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne

/-- A.e. radius is a Lebesgue point, along any sequence of shrinking intervals ending at `r`. -/
theorem ae_lebesgue_radius {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ r : ℝ, ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun k ↦ ⨍ y in closedBall (r - ε k / 2) (ε k / 2), ‖g y - g r‖) atTop (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (volume : Measure ℝ) hg 1]
    with r hr ε hε hε0
  refine hr (fun k ↦ r - ε k / 2) (fun k ↦ ε k / 2) ?_ (Eventually.of_forall fun k ↦ ?_)
  · refine tendsto_nhdsWithin_iff.2
      ⟨by simpa using hε0.div_const 2, Eventually.of_forall fun k ↦ ?_⟩
    simpa using hε k
  · have := hε k
    rw [mem_closedBall, Real.dist_eq, one_mul, abs_of_nonneg (by linarith)]
    linarith

theorem abs_lineDerivMeasure_ball_le [Nontrivial E] {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) (v : E) {x : E} {R : ℝ}
    (hR : closedBall x R ⊆ (Ω : Set E)) {B : Set E} (hB : B = A ∨ B = Aᶜ) {r : ℝ} (hr : 0 < r)
    (hrR : r < R)
    (hgood : ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun k ↦ ⨍ y in closedBall (r - ε k / 2) (ε k / 2),
        ‖(radialDensity B x y).toReal - (radialDensity B x r).toReal‖) atTop (𝓝 0)) :
    |lineDerivMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) v (Subtype.val ⁻¹' ball x r)| ≤
      ‖v‖ * (radialDensity B x r).toReal := by
  have hΩ : closedBall x r ⊆ (Ω : Set E) := (closedBall_subset_closedBall hrR.le).trans hR
  have hε0 : Tendsto (fun k : ℕ ↦ r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have h1 := (tendsto_lineDerivOp_ballCutoff hf v hr hΩ).abs
  have h2 := (integral_kernel_mul_tendsto (locallyIntegrable_radialDensity B x)
    (ballCutoff_pos_aux r hr) (hgood _ (ballCutoff_pos_aux r hr) hε0)).const_mul ‖v‖
  exact le_of_tendsto_of_tendsto' h1 h2 fun k ↦
    abs_lineDerivOp_ballCutoffTest_le_integral hA hf v (ballCutoff_pos_aux r hr k)
      (ballCutoff_lt_aux r hr k) hΩ hB

end GaussGreen

/-- **Gauss–Green on balls.** -/
theorem MemBV.norm_derivOn_ball_le {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) (x : E) {R : ℝ}
    (hR : closedBall x R ⊆ (Ω : Set E)) :
    ∀ᵐ r ∂(volume.restrict (Ioo 0 R)),
      ENNReal.ofReal ‖derivOn Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)‖ ≤
          radialDensity A x r ∧
        ENNReal.ofReal ‖derivOn Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)‖ ≤
          radialDensity Aᶜ x r := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine Eventually.of_forall fun r ↦ ?_
    have : derivOn Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r) = 0 := by
      ext v; rw [Subsingleton.elim v 0]; simp
    simp [this]
  have key : ∀ {B : Set E}, (B = A ∨ B = Aᶜ) → ∀ᵐ r ∂(volume.restrict (Ioo 0 R)),
      ENNReal.ofReal ‖derivOn Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)‖ ≤
        radialDensity B x r := by
    intro B hB
    filter_upwards [ae_restrict_of_ae (ae_lebesgue_radius (locallyIntegrable_radialDensity B x)),
      ae_restrict_of_ae (Measure.rnDeriv_lt_top (radialMeasure B x) volume),
      ae_restrict_mem measurableSet_Ioo] with r hgood hfin hr
    have hnn : 0 ≤ (radialDensity B x r).toReal := ENNReal.toReal_nonneg
    have hnorm : ‖derivOn Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)‖ ≤
        (radialDensity B x r).toReal := by
      refine ContinuousLinearMap.opNorm_le_bound _ hnn fun v ↦ ?_
      rw [Real.norm_eq_abs, mul_comm]
      exact abs_lineDerivMeasure_ball_le hA hf v hR hB hr.1 hr.2 hgood
    calc ENNReal.ofReal ‖derivOn Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)‖
        ≤ ENNReal.ofReal (radialDensity B x r).toReal := ENNReal.ofReal_le_ofReal hnorm
      _ = radialDensity B x r := ENNReal.ofReal_toReal hfin.ne
  filter_upwards [key (Or.inl rfl), key (Or.inr rfl)] with r h1 h2 using ⟨h1, h2⟩

end BV
