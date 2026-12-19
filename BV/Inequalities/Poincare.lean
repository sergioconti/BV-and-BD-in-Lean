/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Space.DualNorm
import BV.Approx.MollifyEstimate

/-!
# The Poincaré inequality in `BV`

For a bounded convex open set `Ω` and `f ∈ BV(Ω)`,
`∫_Ω |f - f_Ω| ≤ (|B_d| / |Ω|) · d · V(f, Ω)`, where `d` bounds the distances between points of
`Ω` and `B_d` is the closed ball of radius `d`. For a ball of radius `r` this reads
`∫_{B_r} |f - f_{B_r}| ≤ 2^{n+1} r V(f, B_r)`.

The proof does not use polar coordinates: it uses the `L¹` translation estimate
`∫_{Ω ∩ (Ω - t)} |f(x + t) - f(x)| dx ≤ ‖t‖ V(f, Ω)` (valid for convex `Ω`, since the segment
`[x, x + t]` stays in `Ω`), obtained by duality from the dual translation estimate, and Fubini.

## Main declarations

* `lintegral_enorm_translate_sub_le`: the translation estimate on convex sets.
* `volume_mul_lintegral_enorm_sub_setAverage_le`: the Poincaré inequality on convex sets.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal
open TestFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- **`L¹` translation estimate on convex sets**: for convex `Ω`,
`∫_{Ω ∩ (Ω - t)} |f(x + t) - f(x)| dx ≤ ‖t‖ V(f, Ω)`. -/
theorem lintegral_enorm_translate_sub_le (hΩ : Convex ℝ (Ω : Set E)) {f : E → ℝ}
    (hf : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) (t : E) :
    ∫⁻ x in (Ω : Set E) ∩ (fun x ↦ x + t) ⁻¹' Ω, ‖f (x + t) - f x‖ₑ ≤
      ENNReal.ofReal (‖t‖ * (variation Ω f).toReal) := by
  let U : Opens E := ⟨(Ω : Set E) ∩ (fun x ↦ x + t) ⁻¹' Ω,
    Ω.isOpen.inter (Ω.isOpen.preimage (continuous_id.add continuous_const))⟩
  have hU : (U : Set E) = (Ω : Set E) ∩ (fun x ↦ x + t) ⁻¹' Ω := rfl
  set f₀ := (Ω : Set E).indicator f with hf₀
  have hf1 : Integrable f₀ := (integrable_indicator_iff Ω.isOpen.measurableSet).2 hf
  set g : E → ℝ := fun x ↦ f₀ (x + t) - f₀ x with hg
  have hgi : Integrable g := (hf1.comp_add_right t).sub hf1
  have key : ∫ x in U, |g x| ≤ ‖t‖ * (variation Ω f).toReal := by
    refine TestFunction.integral_norm_le_of_forall_integral_mul_le (U := U) hgi.integrableOn
      fun ψ hψ ↦ ?_
    obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    have hψi : Integrable (fun x ↦ f₀ x * ψ x) :=
      hf1.mul_bdd ψ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    have hψti : Integrable (fun x ↦ f₀ x * ψ (x - t)) :=
      hf1.mul_bdd (ψ.continuous.comp (continuous_sub_right t)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hC _)
    have hA : Integrable (fun x ↦ f₀ (x + t) * ψ x) :=
      (hf1.comp_add_right t).mul_bdd ψ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    have h1 : ∫ x, f₀ (x + t) * ψ x = ∫ x, f₀ x * ψ (x - t) := by
      have := integral_add_right_eq_self (μ := (volume : Measure E))
        (fun x ↦ f₀ x * ψ (x - t)) t
      simpa using this
    have e : ∫ x, g x * ψ x = ∫ x, f₀ x * (ψ (x - t) - ψ x) := by
      calc ∫ x, g x * ψ x = ∫ x, (f₀ (x + t) * ψ x - f₀ x * ψ x) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            simp only [hg]; ring
        _ = (∫ x, f₀ (x + t) * ψ x) - ∫ x, f₀ x * ψ x := integral_sub hA hψi
        _ = (∫ x, f₀ x * ψ (x - t)) - ∫ x, f₀ x * ψ x := by rw [h1]
        _ = ∫ x, (f₀ x * ψ (x - t) - f₀ x * ψ x) := (integral_sub hψti hψi).symm
        _ = _ := integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [e]
    refine (le_abs_self _).trans (abs_integral_mul_sub_translate_le_of_segment hf hV ψ hψ t ?_)
    intro x hx s hs
    have hxU : x ∈ (U : Set E) := ψ.tsupport_subset hx
    rw [hU] at hxU
    have := hΩ.add_smul_sub_mem hxU.1 hxU.2 hs
    simpa using this
  rw [← hU]
  calc ∫⁻ x in (U : Set E), ‖f (x + t) - f x‖ₑ = ∫⁻ x in (U : Set E), ‖g x‖ₑ := by
        refine setLIntegral_congr_fun U.isOpen.measurableSet fun x hx ↦ ?_
        rw [hU] at hx
        simp [hg, hf₀, indicator_of_mem hx.1, indicator_of_mem (show x + t ∈ (Ω : Set E) from hx.2)]
    _ = ENNReal.ofReal (∫ x in (U : Set E), ‖g x‖) :=
        (ofReal_integral_norm_eq_lintegral_eNorm hgi.integrableOn).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using key)

/-- The double integral of `|f x - f y|` over a convex set is controlled by the variation. -/
theorem lintegral_lintegral_enorm_sub_le (hΩ : Convex ℝ (Ω : Set E)) {d : ℝ}
    (hd : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ d) {f : E → ℝ} (hfm : Measurable f)
    (hf : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) :
    ∫⁻ x in (Ω : Set E), ∫⁻ y in (Ω : Set E), ‖f x - f y‖ₑ ≤
      volume (closedBall (0 : E) d) * ENNReal.ofReal (d * (variation Ω f).toReal) := by
  set A : Set E := (Ω : Set E) with hA
  have hAm : MeasurableSet A := Ω.isOpen.measurableSet
  -- translate the inner integral
  have h1 : ∀ x, ∫⁻ y in A, ‖f x - f y‖ₑ =
      ∫⁻ t, A.indicator (fun y ↦ ‖f x - f y‖ₑ) (x + t) := fun x ↦ by
    rw [lintegral_add_left_eq_self (μ := (volume : Measure E))
      (fun y ↦ A.indicator (fun y ↦ ‖f x - f y‖ₑ) y) x, lintegral_indicator hAm]
  simp_rw [h1]
  have hmeas : Measurable (Function.uncurry fun x t : E ↦
      A.indicator (fun y ↦ ‖f x - f y‖ₑ) (x + t)) := by
    have e : Function.uncurry (fun x t : E ↦ A.indicator (fun y ↦ ‖f x - f y‖ₑ) (x + t)) =
        ((fun p : E × E ↦ p.1 + p.2) ⁻¹' A).indicator
          (fun p : E × E ↦ ‖f p.1 - f (p.1 + p.2)‖ₑ) := by
      ext ⟨x, t⟩
      by_cases h : x + t ∈ A <;> simp [Set.indicator, Function.uncurry, h]
    rw [e]
    exact (by fun_prop : Measurable fun p : E × E ↦ ‖f p.1 - f (p.1 + p.2)‖ₑ).indicator
      (hAm.preimage (by fun_prop))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ t : E, ∫⁻ x in A, A.indicator (fun y ↦ ‖f x - f y‖ₑ) (x + t) ≤
      (closedBall (0 : E) d).indicator (fun _ ↦ ENNReal.ofReal (d * (variation Ω f).toReal)) t := by
    intro t
    have e0 : ∀ x, A.indicator (fun y ↦ ‖f x - f y‖ₑ) (x + t) =
        ((fun x ↦ x + t) ⁻¹' A).indicator (fun x ↦ ‖f (x + t) - f x‖ₑ) x := fun x ↦ by
      by_cases h : x + t ∈ A <;> simp [Set.indicator, eNorm_sub_rev, h]
    simp_rw [e0]
    rw [setLIntegral_indicator (hAm.preimage (by fun_prop)), Set.inter_comm]
    by_cases ht : ‖t‖ ≤ d
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 ht)]
      exact (lintegral_enorm_translate_sub_le hΩ hf hV t).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ht ENNReal.toReal_nonneg))
    · have hempty : A ∩ (fun x ↦ x + t) ⁻¹' A = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
        intro hx hxt
        exact ht (by simpa using hd (x + t) hxt x hx)
      rw [hempty]
      simp
  calc ∫⁻ t, ∫⁻ x in A, A.indicator (fun y ↦ ‖f x - f y‖ₑ) (x + t)
      ≤ ∫⁻ t, (closedBall (0 : E) d).indicator
          (fun _ ↦ ENNReal.ofReal (d * (variation Ω f).toReal)) t := lintegral_mono hinner
    _ = _ := by
        rw [lintegral_indicator_const measurableSet_closedBall, mul_comm]

/-- **Poincaré inequality on convex sets**, in the form
`|Ω| ∫_Ω |f - f_Ω| ≤ |B_d| · d · V(f, Ω)`, where `d` bounds the distances between points of `Ω`. -/
theorem volume_mul_lintegral_enorm_sub_setAverage_le (hΩ : Convex ℝ (Ω : Set E)) {d : ℝ}
    (hd : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ d)
    (hΩtop : volume (Ω : Set E) ≠ ∞) {f : E → ℝ} (hfm : Measurable f) (hf : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) :
    volume (Ω : Set E) * ∫⁻ x in (Ω : Set E), ‖f x - ⨍ y in (Ω : Set E), f y‖ₑ ≤
      volume (closedBall (0 : E) d) * ENNReal.ofReal (d * (variation Ω f).toReal) := by
  set A : Set E := (Ω : Set E) with hA
  have hAm : MeasurableSet A := Ω.isOpen.measurableSet
  refine le_trans ?_ (lintegral_lintegral_enorm_sub_le hΩ hd hfm hf hV)
  set m := ⨍ y in A, f y with hm
  by_cases h0 : volume A = 0
  · simp [h0]
  have hpos : 0 < (volume A).toReal := ENNReal.toReal_pos h0 hΩtop
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩtop.lt_top⟩
  have hpt : ∀ x, volume A * ‖f x - m‖ₑ ≤ ∫⁻ y in A, ‖f x - f y‖ₑ := fun x ↦ by
    have e : (volume A).toReal * (f x - m) = ∫ y in A, (f x - f y) := by
      rw [integral_sub (integrable_const (f x)) hf, setIntegral_const, hm, setAverage_eq]
      simp only [Measure.real, smul_eq_mul]
      field_simp
    have := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict A) (fun y ↦ f x - f y)
    rw [← e, eNorm_mul, Real.eNorm_eq_ofReal hpos.le, ENNReal.ofReal_toReal hΩtop] at this
    exact this
  calc volume A * ∫⁻ x in A, ‖f x - m‖ₑ = ∫⁻ x in A, volume A * ‖f x - m‖ₑ :=
        (lintegral_const_mul' _ _ hΩtop).symm
    _ ≤ _ := lintegral_mono hpt

/-- **Poincaré inequality on convex sets** (no measurability assumption). -/
theorem volume_mul_lintegral_enorm_sub_setAverage_le' (hΩ : Convex ℝ (Ω : Set E)) {d : ℝ}
    (hd : ∀ x ∈ (Ω : Set E), ∀ y ∈ (Ω : Set E), ‖x - y‖ ≤ d)
    (hΩtop : volume (Ω : Set E) ≠ ∞) {f : E → ℝ} (hf : IntegrableOn f Ω)
    (hV : variation Ω f ≠ ∞) :
    volume (Ω : Set E) * ∫⁻ x in (Ω : Set E), ‖f x - ⨍ y in (Ω : Set E), f y‖ₑ ≤
      volume (closedBall (0 : E) d) * ENNReal.ofReal (d * (variation Ω f).toReal) := by
  set f' := hf.1.mk f with hf'
  have hae : f =ᵐ[volume.restrict (Ω : Set E)] f' := hf.1.ae_eq_mk
  have hmeas : Measurable f' := hf.1.stronglyMeasurable_mk.measurable
  have hint : IntegrableOn f' Ω := hf.congr_fun_ae hae
  have hvar : variation Ω f' = variation Ω f := (variation_congr_ae hae).symm
  have := volume_mul_lintegral_enorm_sub_setAverage_le hΩ hd hΩtop hmeas hint (hvar ▸ hV)
  rw [hvar] at this
  have havg : ⨍ y in (Ω : Set E), f y = ⨍ y in (Ω : Set E), f' y := average_congr hae
  have e : ∫⁻ x in (Ω : Set E), ‖f x - ⨍ y in (Ω : Set E), f y‖ₑ =
      ∫⁻ x in (Ω : Set E), ‖f' x - ⨍ y in (Ω : Set E), f' y‖ₑ :=
    lintegral_congr_ae (hae.mono fun x hx ↦ by simp only [hx, havg])
  rw [e]
  exact this

/-- **Poincaré inequality on balls**: `∫_{B_r(x)} |f - f_{B_r(x)}| ≤ 2^{n+1} r V(f, B_r(x))`,
where `n` is the dimension of `E`. -/
theorem lintegral_enorm_sub_setAverage_ball_le (x : E) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : IntegrableOn f (ball x r)) (hV : variation ⟨ball x r, isOpen_ball⟩ f ≠ ∞) :
    ∫⁻ y in ball x r, ‖f y - ⨍ z in ball x r, f z‖ₑ ≤
      2 ^ (Module.finrank ℝ E + 1) *
        ENNReal.ofReal (r * (variation ⟨ball x r, isOpen_ball⟩ f).toReal) := by
  set B : Opens E := ⟨ball x r, isOpen_ball⟩
  have hBtop : volume (B : Set E) ≠ ∞ := measure_ball_lt_top.ne
  have hB0 : volume (B : Set E) ≠ 0 := (measure_ball_pos volume x hr).ne'
  have h := volume_mul_lintegral_enorm_sub_setAverage_le' (Ω := B) (convex_ball x r)
    (d := 2 * r) (fun a ha b hb ↦ by
      have := dist_triangle_right a b x
      rw [← dist_eq_norm]
      have h1 : dist a x < r := ha
      have h2 : dist b x < r := hb
      linarith) hBtop hf hV
  have hvol1 : volume (B : Set E) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) * volume (ball (0 : E) 1) :=
    Measure.addHaar_ball_of_pos volume x hr
  have hcb : volume (closedBall (0 : E) 1) = volume (ball (0 : E) 1) := by
    refine le_antisymm ?_ (measure_mono ball_subset_closedBall)
    calc volume (closedBall (0 : E) 1) = volume (ball (0 : E) 1 ∪ sphere (0 : E) 1) := by
          rw [ball_union_sphere]
      _ ≤ volume (ball (0 : E) 1) + volume (sphere (0 : E) 1) := measure_union_le _ _
      _ = _ := by rw [Measure.addHaar_sphere_of_ne_zero volume 0 one_ne_zero, add_zero]
  have hvol2 : volume (closedBall (0 : E) (2 * r)) =
      ENNReal.ofReal ((2 * r) ^ Module.finrank ℝ E) * volume (ball (0 : E) 1) := by
    rw [Measure.addHaar_closedBall' volume 0 (by positivity), hcb]
  have hratio : volume (closedBall (0 : E) (2 * r)) =
      2 ^ Module.finrank ℝ E * volume (B : Set E) := by
    rw [hvol2, hvol1, mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
    simp [ENNReal.ofReal_pow]
  rw [hratio, mul_assoc, mul_left_comm] at h
  have h2 := (ENNReal.mul_le_mul_iff_right hB0 hBtop).1 h
  refine h2.trans (le_of_eq ?_)
  rw [show 2 * r * (variation B f).toReal = 2 * (r * (variation B f).toReal) by ring,
    ENNReal.ofReal_mul (by norm_num), pow_succ]
  simp only [ENNReal.ofReal_ofNat]
  ring

/-- Real-valued Poincaré inequality on balls. -/
theorem integral_abs_sub_setAverage_ball_le (x : E) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : IntegrableOn f (ball x r)) (hV : variation ⟨ball x r, isOpen_ball⟩ f ≠ ∞) :
    ∫ y in ball x r, |f y - ⨍ z in ball x r, f z| ≤
      2 ^ (Module.finrank ℝ E + 1) * r * (variation ⟨ball x r, isOpen_ball⟩ f).toReal := by
  have h := lintegral_enorm_sub_setAverage_ball_le x hr hf hV
  have hfin : IntegrableOn (fun y ↦ f y - ⨍ z in ball x r, f z) (ball x r) :=
    hf.sub (integrableOn_const measure_ball_lt_top.ne)
  have h1 : ∫ y in ball x r, |f y - ⨍ z in ball x r, f z| =
      (∫⁻ y in ball x r, ‖f y - ⨍ z in ball x r, f z‖ₑ).toReal := by
    rw [← integral_norm_eq_lintegral_eNorm hfin.1]
    simp [Real.norm_eq_abs]
  rw [h1]
  have hV0 : 0 ≤ (variation ⟨ball x r, isOpen_ball⟩ f).toReal := ENNReal.toReal_nonneg
  calc _ ≤ (2 ^ (Module.finrank ℝ E + 1) *
        ENNReal.ofReal (r * (variation ⟨ball x r, isOpen_ball⟩ f).toReal)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h
    _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        simp [mul_assoc]

/-- **Poincaré inequality for `BV` functions on balls inside `Ω`**, in terms of the total
variation measure: `∫_{B_r(x)} |f - f_{B_r(x)}| ≤ 2^{n+1} r |Df|(B_r(x))`. -/
theorem MemBV.integral_abs_sub_setAverage_ball_le {f : E → ℝ} (hf : MemBV Ω f) (x : E) {r : ℝ}
    (hr : 0 < r) (hball : ball x r ⊆ Ω) :
    ∫ y in ball x r, |f y - ⨍ z in ball x r, f z| ≤
      2 ^ (Module.finrank ℝ E + 1) * r *
        (totalVariation Ω f (Subtype.val ⁻¹' ball x r)).toReal := by
  have hle : (⟨ball x r, isOpen_ball⟩ : Opens E) ≤ Ω := hball
  have hmono := hf.mono hle
  have h := BV.integral_abs_sub_setAverage_ball_le x hr (hf.1.mono_set hball) hmono.2.ne
  rwa [← hf.totalVariation_eq_variation_of_le hle] at h

end BV
