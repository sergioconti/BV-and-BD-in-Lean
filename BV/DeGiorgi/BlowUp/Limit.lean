/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Dilation
import BV.Decomposition.PolarPairing
import BV.DeGiorgi.LebesguePoint
import BV.DeGiorgi.DensityBounds

/-!
# Blow-up: the pairing with test functions

For `x` in the reduced boundary of `f = 1_A`, `A_r = (A - x)/r`, `ν = ν_x`, `ψ` smooth with
support in `B_R(0)` and `v ∈ E`:
`∫ 1_{A_r} ∂_vψ + ν(v) r^{1-n} ∫ ψ((z-x)/r) d|Df|(z) → 0`   as `r → 0`,
by the integration by parts formula and the Lebesgue point property of `ν`.

## Main declarations

* `blowupSet A x r`: the blow-up `(A - x)/r`.
* `blowupPairing`: the rescaled pairing `r^{1-n} ∫ ψ((z-x)/r) d|Df|(z)`.
* `blowup_pairing_tendsto`: the limit above.
* `blowupPairing_lower`, `blowupPairing_upper`: bounds from the perimeter density bounds.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- The blow-up `(A - x)/r`. -/
def blowupSet (A : Set E) (x : E) (r : ℝ) : Set E := {y | x + r • y ∈ A}

/-- The blow-up measure pairing `r^{1-n} ∫ ψ((z-x)/r) d|Df|(z)`. -/
def blowupPairing (Ω : Opens E) (f : E → ℝ) (x : E) (ψ : E → ℝ) (r : ℝ) : ℝ :=
  (r ^ (Module.finrank ℝ E - 1))⁻¹ * ∫ z : Ω, ψ ((r⁻¹) • ((z : E) - x)) ∂(totalVariation Ω f)

/-- The test function `z ↦ ψ((z - x)/r)` on `Ω`. -/
def dilateScalar (x : E) {r R : ℝ} (hr : 0 < r) (ψ : E → ℝ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ ball 0 R) (hball : ball x (r * R) ⊆ (Ω : Set E)) : 𝓓(Ω, ℝ) :=
  ⟨fun z ↦ ψ (r⁻¹ • (z - x)),
    hψ.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)),
    hc.comp_homeomorph (dilHomeo x hr), by
    have h := tsupport_comp_eq_preimage ψ (dilHomeo x hr)
    change tsupport (ψ ∘ ⇑(dilHomeo x hr)) ⊆ _
    rw [h]
    intro z hz
    apply hball
    have := hs hz
    simp only [mem_ball_zero_iff] at this
    simp only [mem_ball, dist_eq_norm]
    exact (norm_dilHomeo_lt_iff x hr z).1 this⟩

theorem dilateScalar_apply (x : E) {r R : ℝ} (hr : 0 < r) (ψ : E → ℝ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ ball 0 R) (hball : ball x (r * R) ⊆ (Ω : Set E)) (z : E) :
    dilateScalar (Ω := Ω) x hr ψ hψ hc hs hball z = ψ (r⁻¹ • (z - x)) := rfl

theorem lineDeriv_dilate (x : E) {r : ℝ} (_hr : 0 < r) (ψ : E → ℝ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (z v : E) :
    lineDeriv ℝ (fun z ↦ ψ (r⁻¹ • (z - x))) z v = r⁻¹ * lineDeriv ℝ ψ (r⁻¹ • (z - x)) v := by
  have hd : HasFDerivAt (fun z : E ↦ r⁻¹ • (z - x)) (r⁻¹ • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).sub_const x).const_smul r⁻¹
  have hΦ : DifferentiableAt ℝ ψ (r⁻¹ • (z - x)) := (hψ.differentiable (by simp)) _
  have h := hΦ.hasFDerivAt.comp z hd
  have e : (fun z : E ↦ ψ (r⁻¹ • (z - x))) = ψ ∘ fun z : E ↦ r⁻¹ • (z - x) := rfl
  rw [e, h.differentiableAt.lineDeriv_eq_fderiv, hΦ.lineDeriv_eq_fderiv, h.fderiv]
  simp

theorem blowup_pairing_tendsto {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) [Nontrivial E] {R : ℝ}
    (ψ : E → ℝ) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψs : tsupport ψ ⊆ ball 0 R) (v : E) :
    Tendsto (fun r : ℝ ↦ (∫ y, (blowupSet A x r).indicator (fun _ ↦ (1 : ℝ)) y *
        lineDeriv ℝ ψ y v) +
      reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x v *
        blowupPairing Ω (A.indicator fun _ ↦ (1 : ℝ)) x ψ r) (𝓝[>] 0) (𝓝 0) := by
  set f := A.indicator fun _ ↦ (1 : ℝ) with hfdef
  set n := Module.finrank ℝ E with hn
  have hnpos : 1 ≤ n := Module.finrank_pos
  obtain ⟨R, hRpos, hψs⟩ : ∃ R' > 0, tsupport ψ ⊆ ball 0 R' :=
    ⟨max R 1, by positivity, hψs.trans (ball_subset_ball (le_max_left _ _))⟩
  have hcs : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 R) (isClosed_tsupport ψ)
      (hψs.trans ball_subset_closedBall)
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hψ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨C, r₀, hr₀, hC⟩ := reducedBoundary_perimeter_upper hA hf hx
  obtain ⟨ρ₀, hρ₀, hρΩ⟩ := exists_closedBall_subset_opens hx.1
  set νx := reducedNormal Ω f x with hνx
  set ν := polarDensity Ω f with hν
  set lam := totalVariation Ω f with hlam
  set K : ℝ := M * ‖v‖ * ((C : ℝ) * R ^ (n - 1)) with hK
  set T : ℝ → ℝ := fun ρ ↦ (varMeasure Ω f (ball x ρ)).toReal⁻¹ *
      ∫ z in Subtype.val ⁻¹' ball x ρ, ‖ν z - νx‖ ∂lam with hT
  have hTlim : Tendsto (fun r : ℝ ↦ T (r * R)) (𝓝[>] 0) (𝓝 0) := by
    refine (hf.tendsto_average_norm_polarDensity_sub hx).comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun r : ℝ ↦ r * R := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hRpos
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖(∫ y, (blowupSet A x r).indicator (fun _ ↦ (1 : ℝ)) y *
        lineDeriv ℝ ψ y v) + νx v * blowupPairing Ω f x ψ r‖ ≤ K * T (r * R) := by
    obtain ⟨hmeas, hunit, hrep⟩ := hf.polarDensity_spec
    have hn1 : ‖νx‖ = 1 := norm_reducedNormal hx
    filter_upwards [Ioo_mem_nhdsGT (show 0 < min (r₀ / R) (ρ₀ / R) by positivity)] with r hr
    obtain ⟨hr0, hr1⟩ := hr
    have hrr₀ : r * R < r₀ := by
      have := hr1.trans_le (min_le_left _ _); rwa [lt_div_iff₀ hRpos] at this
    have hrρ : r * R < ρ₀ := by
      have := hr1.trans_le (min_le_right _ _); rwa [lt_div_iff₀ hRpos] at this
    have hball : ball x (r * R) ⊆ (Ω : Set E) :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall hrρ.le).trans hρΩ)
    set ψt := dilateScalar (Ω := Ω) x hr0 ψ hψ hcs hψs hball with hψt
    have key := hf.integral_mul_lineDeriv_eq_polar ψt v
    -- step a
    set I := ∫ y, (blowupSet A x r).indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y v with hI
    have hstepa : ∫ y, f y * lineDeriv ℝ ψt y v = r ^ (n - 1) * I := by
      have hfun : (⇑ψt : E → ℝ) = fun z ↦ ψ (r⁻¹ • (z - x)) := rfl
      have h1 : ∀ y, f y * lineDeriv ℝ ψt y v =
          f y * (r⁻¹ * lineDeriv ℝ ψ (r⁻¹ • (y - x)) v) := fun y ↦ by
        rw [hfun, lineDeriv_dilate x hr0 ψ hψ]
      simp_rw [h1]
      have h2 := integral_dilate (fun z ↦ f z * (r⁻¹ * lineDeriv ℝ ψ (r⁻¹ • (z - x)) v)) x hr0
      have h3 : ∀ y : E, f (x + r • y) * (r⁻¹ * lineDeriv ℝ ψ (r⁻¹ • (x + r • y - x)) v) =
          r⁻¹ * ((blowupSet A x r).indicator (fun _ ↦ (1 : ℝ)) y * lineDeriv ℝ ψ y v) := by
        intro y
        have : r⁻¹ • (x + r • y - x) = y := by
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
        rw [this]
        have : f (x + r • y) = (blowupSet A x r).indicator (fun _ ↦ (1 : ℝ)) y := by
          rfl
        rw [this]; ring
      simp_rw [h3, integral_const_mul] at h2
      have hpow : r ^ n = r ^ (n - 1) * r := by rw [← pow_succ]; congr 1; omega
      have hrn : (0 : ℝ) < r ^ n := by positivity
      rw [← hI] at h2
      have h5 : ∀ G : ℝ, (r ^ n)⁻¹ * G = r⁻¹ * I → G = r ^ (n - 1) * I := by
        intro G hG
        have : G = r ^ n * (r⁻¹ * I) := by rw [← hG]; field_simp
        rw [this, hpow]; field_simp
      exact h5 _ h2.symm
    set ψ' : Ω → ℝ := fun z ↦ ψ (r⁻¹ • ((z : E) - x)) with hψ'
    have hcont : Continuous ψ' :=
      hψ.continuous.comp (continuous_const.smul (continuous_subtype_val.sub continuous_const))
    have hint1 : Integrable ψ' lam :=
      Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable
        (ae_of_all _ fun z ↦ hM _)
    have hGm : Measurable fun z ↦ ν z v :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp hmeas
    have hint2 : Integrable (fun z ↦ ψ' z * ν z v) lam := by
      refine Integrable.mono' (integrable_const (M * ‖v‖))
        (hcont.aestronglyMeasurable.mul hGm.aestronglyMeasurable) ?_
      filter_upwards [hunit] with z hz
      rw [norm_mul]
      have h1 : ‖ν z v‖ ≤ ‖v‖ := by
        calc ‖ν z v‖ ≤ ‖ν z‖ * ‖v‖ := (ν z).le_opNorm v
          _ = ‖v‖ := by rw [hz, one_mul]
      exact mul_le_mul (hM _) h1 (norm_nonneg _) hM0
    have hexpr : I + νx v * blowupPairing Ω f x ψ r =
        (r ^ (n - 1))⁻¹ * ∫ z, ψ' z * (νx v - ν z v) ∂lam := by
      have hk : r ^ (n - 1) * I = -∫ z, ψ' z * ν z v ∂lam := by
        rw [← hstepa]; exact key
      have hrpos : (0 : ℝ) < r ^ (n - 1) := by positivity
      have hI' : I = -(r ^ (n - 1))⁻¹ * ∫ z, ψ' z * ν z v ∂lam := by
        field_simp; linarith
      have e : ∀ z, ψ' z * (νx v - ν z v) = νx v * ψ' z - ψ' z * ν z v := fun z ↦ by ring
      simp_rw [e]
      rw [integral_sub (hint1.const_mul _) hint2, integral_const_mul, hI']
      unfold blowupPairing
      ring
    -- bound
    set S : Set Ω := Subtype.val ⁻¹' ball x (r * R) with hS
    have hSm : MeasurableSet S := (isOpen_ball.preimage continuous_subtype_val).measurableSet
    have hgm : Measurable fun z ↦ ‖ν z - νx‖ := (hmeas.sub_const _).norm
    have hgi : Integrable (fun z ↦ ‖ν z - νx‖) lam := by
      refine Integrable.mono' (integrable_const (2 : ℝ)) hgm.aestronglyMeasurable ?_
      filter_upwards [hunit] with z hz
      rw [norm_norm]
      calc ‖ν z - νx‖ ≤ ‖ν z‖ + ‖νx‖ := norm_sub_le _ _
        _ = 2 := by rw [hz, hn1]; norm_num
    have hJ : ‖∫ z, ψ' z * (νx v - ν z v) ∂lam‖ ≤
        M * ‖v‖ * ∫ z in S, ‖ν z - νx‖ ∂lam := by
      have := norm_integral_le_of_norm_le (μ := lam)
        (f := fun z ↦ ψ' z * (νx v - ν z v))
        (g := S.indicator fun z ↦ M * ‖v‖ * ‖ν z - νx‖)
        ((hgi.const_mul (M * ‖v‖)).indicator hSm) (ae_of_all _ fun z ↦ ?_)
      · rwa [integral_indicator hSm, integral_const_mul] at this
      · by_cases hz : z ∈ S
        · rw [indicator_of_mem hz, norm_mul]
          have h1 : ‖νx v - ν z v‖ ≤ ‖ν z - νx‖ * ‖v‖ := by
            have := (νx - ν z).le_opNorm v
            rw [show ‖ν z - νx‖ = ‖νx - ν z‖ from norm_sub_rev _ _]
            simpa using this
          calc ‖ψ' z‖ * ‖νx v - ν z v‖ ≤ M * (‖ν z - νx‖ * ‖v‖) :=
                mul_le_mul (hM _) h1 (norm_nonneg _) hM0
            _ = _ := by ring
        · rw [indicator_of_notMem hz]
          have : ψ' z = 0 := by
            change ψ (r⁻¹ • ((z : E) - x)) = 0
            apply image_eq_zero_of_notMem_tsupport
            intro hmem
            apply hz
            have := hψs hmem
            simp only [hS, mem_preimage, mem_ball, dist_eq_norm] at this ⊢
            rw [sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
              inv_mul_lt_iff₀ hr0] at this
            exact this
          rw [this]; simp
    have hm := hC (r * R) (by positivity) hrr₀
    have hmpos : 0 < (varMeasure Ω f (ball x (r * R))).toReal :=
      ENNReal.toReal_pos (hx.2.1 _ (by positivity)).ne' (measure_ne_top _ _)
    have hmle : (varMeasure Ω f (ball x (r * R))).toReal ≤ C * (r * R) ^ (n - 1) := by
      have := ENNReal.toReal_mono (by finiteness) hm
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ r * R)] using this
    have hTnn : 0 ≤ T (r * R) :=
      mul_nonneg (inv_nonneg.2 hmpos.le) (integral_nonneg fun z ↦ norm_nonneg _)
    have hJT :
        ∫ z in S, ‖ν z - νx‖ ∂lam = (varMeasure Ω f (ball x (r * R))).toReal * T (r * R) := by
      simp only [hT]; rw [← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul]
    rw [hexpr, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ (n - 1))]
    calc (r ^ (n - 1))⁻¹ * ‖∫ z, ψ' z * (νx v - ν z v) ∂lam‖
        ≤ (r ^ (n - 1))⁻¹ * (M * ‖v‖ * ((varMeasure Ω f (ball x (r * R))).toReal * T (r * R))) := by
          exact mul_le_mul_of_nonneg_left (by rw [← hJT]; exact hJ) (by positivity)
      _ ≤ (r ^ (n - 1))⁻¹ * (M * ‖v‖ * ((C * (r * R) ^ (n - 1)) * T (r * R))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmle hTnn) (by positivity)) (by positivity)
      _ = K * T (r * R) := by
          rw [hK, mul_pow]; field_simp
  refine squeeze_zero_norm' hbound ?_
  simpa using hTlim.const_mul K

/-- Lower bound for the pairing from the perimeter density bound. -/
theorem blowupPairing_lower {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ∀ ψ : E → ℝ, (∀ y, 0 ≤ ψ y) →
      (∀ y ∈ ball (0 : E) ρ, 1 ≤ ψ y) → Continuous ψ → HasCompactSupport ψ →
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        c * ρ ^ (Module.finrank ℝ E - 1) ≤
          blowupPairing Ω (A.indicator fun _ ↦ (1 : ℝ)) x ψ r := by
  obtain ⟨c, hc, r₀, hr₀, h⟩ := reducedBoundary_perimeter_lower hA hf hx hp
  refine ⟨c, by exact_mod_cast hc, fun ρ hρ ψ hψ0 hψ1 hψc hψs ↦ ?_⟩
  have hev : Ioo (0 : ℝ) (r₀ / ρ) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hev] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  set f := A.indicator fun _ ↦ (1 : ℝ)
  set n := Module.finrank ℝ E
  have hrρ : r * ρ < r₀ := by rw [lt_div_iff₀ hρ] at hr1; linarith [mul_comm r ρ]
  have hlow := h (r * ρ) (by positivity) hrρ
  obtain ⟨M, hM⟩ := hψs.exists_bound_of_continuous hψc
  have hint : Integrable (fun z : Ω ↦ ψ (r⁻¹ • ((z : E) - x))) (totalVariation Ω f) := by
    refine Integrable.of_bound (C := M) ?_ ?_
    · exact (hψc.comp (by fun_prop)).aestronglyMeasurable
    · exact ae_of_all _ fun z ↦ by simpa using hM _
  set S : Set Ω := Subtype.val ⁻¹' ball x (r * ρ) with hS
  have hSm : MeasurableSet S := (isOpen_ball.preimage continuous_subtype_val).measurableSet
  have hge : (totalVariation Ω f).real S ≤ ∫ z, ψ (r⁻¹ • ((z : E) - x)) ∂(totalVariation Ω f) := by
    calc (totalVariation Ω f).real S = ∫ z in S, (1 : ℝ) ∂(totalVariation Ω f) := by simp
      _ ≤ ∫ z in S, ψ (r⁻¹ • ((z : E) - x)) ∂(totalVariation Ω f) := by
        refine setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn hSm
          fun z hz ↦ hψ1 _ ?_
        have hz' : (z : E) ∈ ball x (r * ρ) := hz
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
          inv_mul_lt_iff₀ hr0]
        simpa [dist_eq_norm] using hz'
      _ ≤ _ := setIntegral_le_integral hint (ae_of_all _ fun z ↦ hψ0 _)
  have hvm : (c : ℝ) * (r * ρ) ^ (n - 1) ≤ (totalVariation Ω f).real S := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) hlow
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_pos hr0 hρ).le,
      Measure.real, varMeasure, hS] using this
  unfold blowupPairing
  have hrp : 0 < r ^ (n - 1) := by positivity
  rw [← div_eq_inv_mul, le_div_iff₀ hrp]
  calc (c : ℝ) * ρ ^ (n - 1) * r ^ (n - 1) = c * (r * ρ) ^ (n - 1) := by
        rw [mul_pow]; ring
    _ ≤ _ := hvm.trans hge

/-- Upper bound for the pairing from the perimeter density bound. -/
theorem blowupPairing_upper [Nontrivial E] {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (ψ : E → ℝ) (M : ℝ), Measurable ψ → (∀ y, |ψ y| ≤ M) →
      (∀ y, y ∉ ball (0 : E) R → ψ y = 0) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
        |blowupPairing Ω (A.indicator fun _ ↦ (1 : ℝ)) x ψ r| ≤
          C * M * R ^ (Module.finrank ℝ E - 1) := by
  obtain ⟨C, r₀, hr₀, h⟩ := reducedBoundary_perimeter_upper hA hf hx
  refine ⟨(C : ℝ) + 1, by positivity, fun R hR ψ M _ hM hψ0 ↦ ?_⟩
  have hev : Ioo (0 : ℝ) (r₀ / R) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hev] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  have hrR : r * R < r₀ := by rwa [lt_div_iff₀ hR, ] at hr1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set f := A.indicator fun _ ↦ (1 : ℝ)
  set S : Set Ω := Subtype.val ⁻¹' ball x (r * R) with hS
  have hSm : MeasurableSet S := (isOpen_ball.preimage continuous_subtype_val).measurableSet
  have hint : |∫ z : Ω, ψ (r⁻¹ • ((z : E) - x)) ∂(totalVariation Ω f)| ≤
      M * (totalVariation Ω f).real S := by
    have := norm_integral_le_of_norm_le (μ := totalVariation Ω f)
      (f := fun z : Ω ↦ ψ (r⁻¹ • ((z : E) - x))) (g := S.indicator fun _ ↦ M)
      ((integrable_const M).indicator hSm) (ae_of_all _ fun z ↦ ?_)
    · rw [integral_indicator_const _ hSm, smul_eq_mul, mul_comm] at this
      simpa using this
    · by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]
        exact hM _
      · rw [indicator_of_notMem hz, norm_eq_zero.2]
        apply hψ0
        intro hb
        apply hz
        simp only [hS, mem_preimage, mem_ball, dist_eq_norm] at hb ⊢
        rw [sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0] at hb
        exact hb
  have hm := h (r * R) (by positivity) hrR
  have hreal : (totalVariation Ω f).real S ≤ C * (r * R) ^ (Module.finrank ℝ E - 1) := by
    have h1 : (totalVariation Ω f).real S = (varMeasure Ω f (ball x (r * R))).toReal := rfl
    rw [h1]
    have := ENNReal.toReal_mono (by finiteness) hm
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ r * R)] using this
  unfold blowupPairing
  rw [abs_mul, abs_inv, abs_of_pos (by positivity : 0 < r ^ (Module.finrank ℝ E - 1))]
  calc (r ^ (Module.finrank ℝ E - 1))⁻¹ * |∫ z : Ω, ψ (r⁻¹ • ((z : E) - x)) ∂(totalVariation Ω f)|
      ≤ (r ^ (Module.finrank ℝ E - 1))⁻¹ * (M * (C * (r * R) ^ (Module.finrank ℝ E - 1))) := by
        gcongr
        exact hint.trans (by gcongr)
    _ = C * M * R ^ (Module.finrank ℝ E - 1) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := by gcongr; linarith

theorem blowupPairing_nonneg {f : E → ℝ} (x : E) {ψ : E → ℝ} (hψ : ∀ y, 0 ≤ ψ y) {r : ℝ}
    (hr : 0 < r) : 0 ≤ blowupPairing Ω f x ψ r :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hr.le _)) (integral_nonneg fun _ ↦ hψ _)

end BV
