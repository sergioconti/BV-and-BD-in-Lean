/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.GaussGreenBall

/-!
# Density bounds at points of the reduced boundary

Let `A` be measurable with `1_A ∈ BV(Ω)`, `n = dim E ≥ 2`, and `x` in the reduced boundary of
`1_A`. Then for small `r`:
* `|D1_A|(B_r(x)) ≤ C r^{n-1}`: by Gauss–Green (`MemBV.norm_derivOn_ball_le`) and
  `‖Df(B_r)‖ ≥ (1-ε)|Df|(B_r)`, together with `g_A ≤ n ω_n r^{n-1}` (monotonicity of
  `r ↦ |Df|(B_r)` is used to pass from a.e. radii to all radii);
* `m(r) := min (|A ∩ B_r|, |B_r \ A|) ≥ c r^n`: with `m' ≥ ‖Df(B_r)‖ ≥ (1-ε)|Df|(B_r)` and the
  relative isoperimetric inequality `|Df|(B_r) ≥ c m^{(n-1)/n}`, the function `m^{1/n}` has
  derivative `≥ c'` a.e.; `m` is Lipschitz so one can integrate;
* `|D1_A|(B_r(x)) ≥ c r^{n-1}`: from the previous and the isoperimetric inequality.

## Main declarations

* `reducedBoundary_perimeter_upper`: `|D1_A|(B_r(x)) ≤ C r^{n-1}`.
* `reducedBoundary_volume_lower`: `|A ∩ B_r(x)| ≥ c rⁿ` and `|B_r(x) \ A| ≥ c rⁿ`.
* `reducedBoundary_perimeter_lower`: `|D1_A|(B_r(x)) ≥ c r^{n-1}`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem exists_closedBall_subset_opens {x : E} (hx : x ∈ (Ω : Set E)) :
    ∃ R > 0, closedBall x R ⊆ (Ω : Set E) := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans h⟩

theorem exists_mem_Ioo_of_ae_restrict {P : ℝ → Prop} {S : Set ℝ}
    (h : ∀ᵐ r ∂(volume.restrict S), P r) {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ S) :
    ∃ r ∈ Ioo a b, P r := by
  have h' : ∀ᵐ r ∂(volume.restrict (Ioo a b)), P r := ae_restrict_of_ae_restrict_of_subset hsub h
  have : NeBot (ae (volume.restrict (Ioo a b))) := by
    rw [ae_neBot]
    simp [hab]
  exact (h'.and (ae_restrict_mem measurableSet_Ioo)).exists.imp fun r hr ↦ ⟨hr.2, hr.1⟩

/-- Consequence of `x ∈ ∂*f`. -/
theorem reducedBoundary_norm_derivOn_ge {f : E → ℝ} {x : E} (hx : x ∈ reducedBoundary Ω f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₁ > 0, ∀ r ∈ Ioo 0 r₁, 0 < varMeasure Ω f (ball x r) ∧
      (1 - ε) * (varMeasure Ω f (ball x r)).toReal ≤ ‖derivOn Ω f (ball x r)‖ := by
  obtain ⟨-, hpos, ν, hν, hlim⟩ := hx
  have h1 : Tendsto (fun r : ℝ ↦ ‖(varMeasure Ω f (ball x r)).toReal⁻¹ • derivOn Ω f (ball x r)‖)
      (𝓝[>] 0) (𝓝 1) := by
    rw [← hν]; exact hlim.norm
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 - ε < ‖(varMeasure Ω f (ball x r)).toReal⁻¹ •
      derivOn Ω f (ball x r)‖ := h1.eventually (lt_mem_nhds (by linarith))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨u, hu, fun r hr ↦ ⟨hpos r hr.1, ?_⟩⟩
  have hfin : varMeasure Ω f (ball x r) ≠ ∞ := measure_ne_top _ _
  have hρ : 0 < (varMeasure Ω f (ball x r)).toReal := ENNReal.toReal_pos (hpos r hr.1).ne' hfin
  have this : 1 - ε < ‖(varMeasure Ω f (ball x r)).toReal⁻¹ • derivOn Ω f (ball x r)‖ := hsub hr
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le] at this
  rw [← div_eq_inv_mul, lt_div_iff₀ hρ] at this
  linarith

/-- The variation measure of a ball is the perimeter in the ball. -/
theorem varMeasure_ball_eq_perimeter {A : Set E} (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {x : E} {r : ℝ} (hball : ball x r ⊆ (Ω : Set E)) :
    varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r) =
      perimeter (⟨ball x r, isOpen_ball⟩ : Opens E) A :=
  hf.totalVariation_eq_variation_of_le (Ω' := ⟨ball x r, isOpen_ball⟩) hball

/-- The spherical area constant `n ω_n`. -/
def sphereConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] : ℝ :=
  Module.finrank ℝ E * (volume (ball (0 : E) 1)).toReal

theorem sphereConst_nonneg : 0 ≤ sphereConst E := by
  unfold sphereConst; positivity

theorem ae_gaussGreen [Nontrivial E] {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) (x : E) {R : ℝ}
    (hR : closedBall x R ⊆ (Ω : Set E)) :
    ∀ᵐ r ∂(volume.restrict (Ioo 0 R)),
      ENNReal.ofReal ‖derivOn Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)‖ ≤ radialDensity A x r ∧
      ENNReal.ofReal ‖derivOn Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)‖ ≤ radialDensity Aᶜ x r ∧
      radialDensity A x r + radialDensity Aᶜ x r =
        ENNReal.ofReal (sphereConst E * r ^ (Module.finrank ℝ E - 1)) := by
  have h1 := MemBV.norm_derivOn_ball_le hA hf x hR
  have h2 : ∀ᵐ r ∂(volume.restrict (Ioo 0 R)), radialDensity A x r + radialDensity Aᶜ x r =
      ENNReal.ofReal (sphereConst E * r ^ (Module.finrank ℝ E - 1)) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (radialDensity_add_compl hA x)
  filter_upwards [h1, h2] with r hr1 hr2 using ⟨hr1.1, hr1.2, hr2⟩

theorem reducedBoundary_perimeter_upper [Nontrivial E] {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) :
    ∃ C : ℝ≥0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r) ≤
        C * ENNReal.ofReal r ^ (Module.finrank ℝ E - 1) := by
  obtain ⟨R, hRpos, hR⟩ := exists_closedBall_subset_opens hx.1
  obtain ⟨r₁, hr₁, hD⟩ := reducedBoundary_norm_derivOn_ge hx (ε := 1 / 2) (by norm_num)
  set R' := min R r₁ with hR'
  have hR'pos : 0 < R' := lt_min hRpos hr₁
  set K := sphereConst E with hK
  have hae : ∀ᵐ r ∂(volume.restrict (Ioo 0 R')),
      (1 / 2) * (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal ≤
        K * r ^ (Module.finrank ℝ E - 1) := by
    have hGG := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (min_le_left R r₁)) (ae_gaussGreen hA hf x hR)
    filter_upwards [hGG, ae_restrict_mem measurableSet_Ioo] with r hr hrm
    have hrr : r ∈ Ioo 0 r₁ := ⟨hrm.1, hrm.2.trans_le (min_le_right _ _)⟩
    have h1 : ENNReal.ofReal ‖derivOn Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)‖ ≤
        ENNReal.ofReal (K * r ^ (Module.finrank ℝ E - 1)) :=
      hr.1.trans (le_of_le_of_eq le_self_add hr.2.2)
    have hK0 : 0 ≤ K := sphereConst_nonneg
    have hr0 := hrm.1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    have h3 := (hD r hrr).2
    linarith
  refine ⟨(2 * K * 2 ^ (Module.finrank ℝ E - 1)).toNNReal, R' / 2, by positivity, fun r hr hrR ↦ ?_⟩
  obtain ⟨r', hr', hr'P⟩ := exists_mem_Ioo_of_ae_restrict hae (a := r) (b := 2 * r) (by linarith)
    (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hmono : varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r) ≤
      varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r') :=
    measure_mono (preimage_mono (ball_subset_ball hr'.1.le))
  have hfin : varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r') ≠ ∞ := measure_ne_top _ _
  have hK0 := sphereConst_nonneg (E := E)
  have h4 : (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r')).toReal ≤
      2 * K * 2 ^ (Module.finrank ℝ E - 1) * r ^ (Module.finrank ℝ E - 1) := by
    have : r' ^ (Module.finrank ℝ E - 1) ≤ (2 * r) ^ (Module.finrank ℝ E - 1) :=
      pow_le_pow_left₀ (by linarith [hr'.1]) hr'.2.le _
    rw [mul_pow] at this
    calc _ ≤ 2 * (K * r' ^ (Module.finrank ℝ E - 1)) := by linarith
      _ ≤ 2 * (K * (2 ^ (Module.finrank ℝ E - 1) * r ^ (Module.finrank ℝ E - 1))) := by gcongr
      _ = _ := by ring
  calc varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)
      ≤ varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r') := hmono
    _ = ENNReal.ofReal (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r')).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal (2 * K * 2 ^ (Module.finrank ℝ E - 1) * r ^ (Module.finrank ℝ E - 1)) :=
        ENNReal.ofReal_le_ofReal h4
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr.le]
        rfl

theorem pos_volumes_of_pos_varMeasure {A : Set E}
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E} {r : ℝ}
    (hball : ball x r ⊆ (Ω : Set E))
    (hρ : 0 < varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)) :
    0 < volume (A ∩ ball x r) ∧ 0 < volume (ball x r \ A) := by
  rw [varMeasure_ball_eq_perimeter hf hball] at hρ
  set U : Opens E := ⟨ball x r, isOpen_ball⟩ with hU
  constructor
  · refine pos_iff_ne_zero.2 fun h0 ↦ hρ.ne' ?_
    have hae : (A.indicator fun _ ↦ (1 : ℝ)) =ᵐ[volume.restrict (U : Set E)] fun _ ↦ 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' U.isOpen.measurableSet]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy hyU
      have : y ∉ A := fun hyA ↦ hy ⟨hyA, hyU⟩
      simp [this]
    unfold perimeter
    rw [variation_congr_ae hae, variation_const]
  · refine pos_iff_ne_zero.2 fun h0 ↦ hρ.ne' ?_
    have hae : (A.indicator fun _ ↦ (1 : ℝ)) =ᵐ[volume.restrict (U : Set E)] fun _ ↦ 1 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' U.isOpen.measurableSet]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy hyU
      have : y ∈ A := by by_contra hyA; exact hy ⟨hyU, hyA⟩
      simp [this]
    unfold perimeter
    rw [variation_congr_ae hae, variation_const]

section ODE

/-- Real comparison lemma: if `m = min G H` with `G = ∫ g`, `H = ∫ h` satisfies
`g, h ≥ β m^q` a.e. and `m > 0` on `(0, R]`, then `m r ≥ β ((1-q) β^q r)^(1/(1-q))`. -/
theorem ode_comparison {g h : ℝ → ℝ} {R β q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (hR : 0 < R)
    (hgi : IntervalIntegrable g volume 0 R) (hhi : IntervalIntegrable h volume 0 R)
    (hpos : ∀ r ∈ Ioc 0 R, 0 < min (∫ s in (0 : ℝ)..r, g s) (∫ s in (0 : ℝ)..r, h s))
    (hg : ∀ᵐ s, s ∈ Ioc 0 R →
      β * (min (∫ t in (0 : ℝ)..s, g t) (∫ t in (0 : ℝ)..s, h t)) ^ q ≤ g s)
    (hh : ∀ᵐ s, s ∈ Ioc 0 R →
      β * (min (∫ t in (0 : ℝ)..s, g t) (∫ t in (0 : ℝ)..s, h t)) ^ q ≤ h s) :
    ∀ r ∈ Icc 0 R, β * (((1 - q) * β ^ q * r) ^ (1 / (1 - q))) ≤
      min (∫ s in (0 : ℝ)..r, g s) (∫ s in (0 : ℝ)..r, h s) := by
  set G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s with hG
  set H : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, h s with hH
  set m : ℝ → ℝ := fun r ↦ min (G r) (H r) with hm
  have hIcc : Icc 0 R = Set.uIcc 0 R := by rw [uIcc_of_le hR.le]
  have hGc : ContinuousOn G (Icc 0 R) := by
    rw [hIcc]; exact intervalIntegral.continuousOn_primitive_interval' hgi (by simp [hR.le])
  have hHc : ContinuousOn H (Icc 0 R) := by
    rw [hIcc]; exact intervalIntegral.continuousOn_primitive_interval' hhi (by simp [hR.le])
  have hmc : ContinuousOn m (Icc 0 R) := hGc.inf hHc
  have hm0 : m 0 = 0 := by simp [hm, hG, hH]
  have hmnn : ∀ r ∈ Icc 0 R, 0 ≤ m r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0, hm0]
    · exact (hpos r ⟨h0, hr.2⟩).le
  have hmqc : ContinuousOn (fun r ↦ m r ^ q) (Icc 0 R) := hmc.rpow_const (fun _ _ ↦ Or.inr hq0.le)
  have hmqi : ∀ r ∈ Icc 0 R, IntervalIntegrable (fun t ↦ m t ^ q) volume 0 r := by
    intro r hr
    refine (hmqc.mono ?_).intervalIntegrable_of_Icc hr.1
    exact Icc_subset_Icc_right hr.2
  set F : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, m t ^ q with hF
  have hFc : ContinuousOn F (Icc 0 R) := by
    rw [hIcc]
    exact intervalIntegral.continuousOn_primitive_interval' (hmqi R ⟨hR.le, le_rfl⟩)
      (by simp [hR.le])
  have hF0 : F 0 = 0 := by simp [hF]
  -- `β F ≤ m`
  have hβF : ∀ r ∈ Icc 0 R, β * F r ≤ m r := by
    intro r hr
    have key : ∀ (k : ℝ → ℝ), IntervalIntegrable k volume 0 R →
        (∀ᵐ s, s ∈ Ioc 0 R → β * m s ^ q ≤ k s) → β * F r ≤ ∫ s in (0 : ℝ)..r, k s := by
      intro k hk hae
      have hkr : IntervalIntegrable k volume 0 r :=
        hk.mono_set (by
          rw [uIcc_of_le hr.1, uIcc_of_le hR.le]; exact Icc_subset_Icc_right hr.2)
      rw [hF]; simp only
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hr.1,
        intervalIntegral.integral_of_le hr.1]
      refine setIntegral_mono_ae_restrict ?_ ?_ ?_
      · exact ((hmqi r hr).const_mul β).1
      · exact hkr.1
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hae] with s hs hsr
        exact hs ⟨hsr.1, hsr.2.trans hr.2⟩
    exact le_min (key g hgi hg) (key h hhi hh)
  have hFpos : ∀ r ∈ Ioc 0 R, 0 < F r := by
    intro r hr
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hmqi r ⟨hr.1.le, hr.2⟩) ?_ hr.1
    intro x hx
    exact Real.rpow_pos_of_pos (hpos x ⟨hx.1, hx.2.le.trans hr.2⟩) q
  have hFd : ∀ r ∈ Ioo 0 R, HasDerivAt F (m r ^ q) r := by
    intro r hr
    have hmeas : StronglyMeasurableAtFilter (fun t ↦ m t ^ q) (𝓝 r) volume :=
      (hmqc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    have hca : ContinuousAt (fun t ↦ m t ^ q) r := hmqc.continuousAt (Icc_mem_nhds hr.1 hr.2)
    exact intervalIntegral.integral_hasDerivAt_right (hmqi r ⟨hr.1.le, hr.2.le⟩) hmeas hca
  set c₀ : ℝ := (1 - q) * β ^ q with hc₀
  have hc₀pos : 0 < c₀ := by positivity [sub_pos.2 hq1]
  set Φ : ℝ → ℝ := fun r ↦ F r ^ (1 - q) - c₀ * r with hΦ
  have hΦmono : MonotoneOn Φ (Icc 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R) ?_ ?_ ?_
    · exact (hFc.rpow_const (fun _ _ ↦ Or.inr (sub_pos.2 hq1).le)).sub
        (continuousOn_const.mul continuousOn_id)
    · rw [interior_Icc]
      intro r hr
      have := ((hFd r hr).rpow_const (p := 1 - q) (Or.inl (hFpos r ⟨hr.1, hr.2.le⟩).ne')).sub
        ((hasDerivAt_id r).const_mul c₀)
      exact this.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      have hFr := hFpos r ⟨hr.1, hr.2.le⟩
      have hd : HasDerivAt Φ (m r ^ q * (1 - q) * F r ^ (1 - q - 1) - c₀ * 1) r :=
        ((hFd r hr).rpow_const (p := 1 - q) (Or.inl hFr.ne')).sub
          ((hasDerivAt_id r).const_mul c₀)
      rw [hd.deriv]
      have h1 : β * F r ≤ m r := hβF r ⟨hr.1.le, hr.2.le⟩
      have h2 : β ^ q * F r ^ q ≤ m r ^ q := by
        rw [← Real.mul_rpow hβ.le hFr.le]
        exact Real.rpow_le_rpow (by positivity) h1 hq0.le
      have h3 : F r ^ q * F r ^ (1 - q - 1) = 1 := by
        rw [← Real.rpow_add hFr]; simp
      have : c₀ ≤ m r ^ q * (1 - q) * F r ^ (1 - q - 1) := by
        have : (β ^ q * F r ^ q) * (1 - q) * F r ^ (1 - q - 1) ≤
            m r ^ q * (1 - q) * F r ^ (1 - q - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sub_pos.2 hq1).le)
            (Real.rpow_nonneg hFr.le _)
        calc c₀ = (1 - q) * β ^ q * (F r ^ q * F r ^ (1 - q - 1)) := by rw [h3]; ring
          _ = (β ^ q * F r ^ q) * (1 - q) * F r ^ (1 - q - 1) := by ring
          _ ≤ _ := this
      linarith
  intro r hr
  have hΦ0 : Φ 0 = 0 := by
    simp [hΦ, hF0, Real.zero_rpow (sub_pos.2 hq1).ne']
  have hΦr : 0 ≤ Φ r := hΦ0 ▸ hΦmono ⟨le_rfl, hR.le⟩ hr hr.1
  have hFr0 : 0 ≤ F r := by
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0, hF0]
    · exact (hFpos r ⟨h0, hr.2⟩).le
  have h4 : c₀ * r ≤ F r ^ (1 - q) := by simp only [hΦ] at hΦr; linarith
  have h5 : (c₀ * r) ^ (1 / (1 - q)) ≤ F r := by
    have := Real.rpow_le_rpow (by have := hr.1; positivity) h4 (one_div_nonneg.2 (sub_pos.2 hq1).le)
    rw [one_div, Real.rpow_rpow_inv hFr0 (sub_pos.2 hq1).ne'] at this
    rwa [one_div]
  calc β * (c₀ * r) ^ (1 / (1 - q)) ≤ β * F r := by gcongr
    _ ≤ m r := hβF r hr

end ODE

theorem volume_inter_closedBall_eq_ball [Nontrivial E] (S : Set E) (x : E) (r : ℝ) :
    volume (S ∩ closedBall x r) = volume (S ∩ ball x r) := by
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ ball_subset_closedBall))
  have : S ∩ closedBall x r ⊆ (S ∩ ball x r) ∪ sphere x r := by
    intro y hy
    rcases (mem_closedBall.1 hy.2).lt_or_eq with h | h
    · exact Or.inl ⟨hy.1, mem_ball.2 h⟩
    · exact Or.inr (mem_sphere.2 h)
  refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
  simp [Measure.addHaar_sphere]

theorem integral_radialDensity_eq [Nontrivial E] {S : Set E} (hS : MeasurableSet S) (x : E)
    {r : ℝ} (hr : 0 ≤ r) (hfin : ∀ᵐ s ∂(volume.restrict (Ioc 0 r)), radialDensity S x s < ∞) :
    ∫ s in (0 : ℝ)..r, (radialDensity S x s).toReal = (volume (S ∩ ball x r)).toReal := by
  rw [intervalIntegral.integral_of_le hr,
    integral_toReal (f := radialDensity S x) (Measure.measurable_rnDeriv _ _).aemeasurable hfin,
    ← volume_inter_closedBall_eq hS x hr, volume_inter_closedBall_eq_ball]

/-- The relative isoperimetric inequality in real form on balls inside `Ω`. The constant does not
depend on the set `A`. -/
theorem exists_isoperimetric_real (Ω : Opens E) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ {A : Set E}, MeasurableSet A →
      MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)) →
      ∀ (x : E) (r : ℝ), 0 < r → ball x r ⊆ (Ω : Set E) →
      (min (volume (A ∩ ball x r)).toReal (volume (ball x r \ A)).toReal) ^ (1 / (p : ℝ)) ≤
        Cr * (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal := by
  obtain ⟨C, hCtop, hiso⟩ := relative_isoperimetric (E := E) hp
  refine ⟨C.toReal + 1, by positivity, fun {A} hA hf x r hr hball ↦ ?_⟩
  have hρfin : varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r) ≠ ∞ := measure_ne_top _ _
  have hfin1 : volume (A ∩ ball x r) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hfin2 : volume (ball x r \ A) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have h := hiso hA x hr
  rw [← varMeasure_ball_eq_perimeter hf hball] at h
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hCtop hρfin) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_min hfin1 hfin2] at h2
  refine h2.trans ?_
  gcongr
  linarith

theorem exists_volume_lower_real {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      c * r ^ Module.finrank ℝ E ≤ (volume (A ∩ ball x r)).toReal ∧
      c * r ^ Module.finrank ℝ E ≤ (volume (ball x r \ A)).toReal := by
  set n := Module.finrank ℝ E with hn
  have hnpos : 0 < n := by exact_mod_cast hp.pos
  have : Nontrivial E := Module.finrank_pos_iff.1 hnpos
  have hsum : (n : ℝ)⁻¹ + (p : ℝ)⁻¹ = 1 := by simpa using hp.coe.inv_add_inv_eq_one
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.symm.pos
  set q : ℝ := 1 / (p : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hq1 : 1 - q = (n : ℝ)⁻¹ := by rw [hq, one_div]; linarith
  have hq1' : q < 1 := by rw [← sub_pos, hq1]; positivity
  obtain ⟨R, hRpos, hR⟩ := exists_closedBall_subset_opens hx.1
  obtain ⟨r₁, hr₁, hD⟩ := reducedBoundary_norm_derivOn_ge hx (ε := 1 / 2) (by norm_num)
  obtain ⟨Cr, hCrpos, hisoR⟩ := exists_isoperimetric_real Ω hp
  set β : ℝ := 1 / (2 * Cr) with hβ
  have hβpos : 0 < β := by positivity
  set Rb := min R r₁ with hRb
  have hRbpos : 0 < Rb := lt_min hRpos hr₁
  set R'' := Rb / 2 with hR''
  have hR''pos : 0 < R'' := by positivity
  set K := sphereConst E with hK
  have hK0 : 0 ≤ K := sphereConst_nonneg
  -- notation for the volumes
  set G : ℝ → ℝ := fun r ↦ (volume (A ∩ ball x r)).toReal with hG
  set H : ℝ → ℝ := fun r ↦ (volume (ball x r \ A)).toReal with hH
  have hball : ∀ r ∈ Ioo 0 Rb, ball x r ⊆ (Ω : Set E) := fun r hr ↦
    ball_subset_closedBall.trans ((closedBall_subset_closedBall
      (hr.2.le.trans (min_le_left _ _))).trans hR)
  -- the isoperimetric inequality in real form
  have hkey : ∀ r ∈ Ioo 0 Rb, (min (G r) (H r)) ^ q ≤
      Cr * (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal := by
    intro r hr
    exact hisoR hA hf x r hr.1 (hball r hr)
  have hsub : Ioc 0 R'' ⊆ Ioo 0 Rb := fun s hs ↦ ⟨hs.1, hs.2.trans_lt (by linarith)⟩
  have hGG : ∀ᵐ s ∂(volume.restrict (Ioc 0 R'')), _ :=
    ae_restrict_of_ae_restrict_of_subset (hsub.trans (Ioo_subset_Ioo_right (min_le_left R r₁)))
      (ae_gaussGreen hA hf x hR)
  have hβCr : β * Cr = 1 / 2 := by rw [hβ]; field_simp
  have hmain : ∀ᵐ s ∂(volume.restrict (Ioc 0 R'')),
      radialDensity A x s ≠ ∞ ∧ radialDensity Aᶜ x s ≠ ∞ ∧
      (radialDensity A x s).toReal ≤ K * s ^ (n - 1) ∧
      (radialDensity Aᶜ x s).toReal ≤ K * s ^ (n - 1) ∧
      β * (min (G s) (H s)) ^ q ≤ (radialDensity A x s).toReal ∧
      β * (min (G s) (H s)) ^ q ≤ (radialDensity Aᶜ x s).toReal := by
    filter_upwards [hGG, ae_restrict_mem measurableSet_Ioc] with s hs hsm
    obtain ⟨h1, h2, h3⟩ := hs
    have hsr := hsub hsm
    have hs0 : 0 < s := hsm.1
    have hsum_ne : radialDensity A x s + radialDensity Aᶜ x s ≠ ∞ := by
      rw [h3]; exact ENNReal.ofReal_ne_top
    have hA_ne : radialDensity A x s ≠ ∞ := ne_top_of_le_ne_top hsum_ne le_self_add
    have hAc_ne : radialDensity Aᶜ x s ≠ ∞ := ne_top_of_le_ne_top hsum_ne le_add_self
    have hKs : 0 ≤ K * s ^ (n - 1) := by positivity
    have hDA := (ENNReal.ofReal_le_iff_le_toReal hA_ne).1 h1
    have hDAc := (ENNReal.ofReal_le_iff_le_toReal hAc_ne).1 h2
    have hbA : (radialDensity A x s).toReal ≤ K * s ^ (n - 1) :=
      ENNReal.toReal_le_of_le_ofReal hKs (h3 ▸ le_self_add)
    have hbAc : (radialDensity Aᶜ x s).toReal ≤ K * s ^ (n - 1) :=
      ENNReal.toReal_le_of_le_ofReal hKs (h3 ▸ le_add_self)
    have hρ := hD s ⟨hsr.1, hsr.2.trans_le (min_le_right _ _)⟩
    have hk := hkey s hsr
    have hβm : β * (min (G s) (H s)) ^ q ≤
        ‖derivOn Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x s)‖ := by
      have h4 : β * (min (G s) (H s)) ^ q ≤
          β * (Cr * (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x s)).toReal) := by
        gcongr
      have h5 := hρ.2
      nlinarith
    exact ⟨hA_ne, hAc_ne, hbA, hbAc, hβm.trans hDA, hβm.trans hDAc⟩
  have hident : ∀ s ∈ Ioc 0 R'', (∫ t in (0 : ℝ)..s, (radialDensity A x t).toReal) = G s ∧
      (∫ t in (0 : ℝ)..s, (radialDensity Aᶜ x t).toReal) = H s := by
    intro s hs
    have hsub' : Ioc 0 s ⊆ Ioc 0 R'' := Ioc_subset_Ioc_right hs.2
    refine ⟨integral_radialDensity_eq hA x hs.1.le
      (ae_restrict_of_ae_restrict_of_subset hsub' (hmain.mono fun t ht ↦ ht.1.lt_top)), ?_⟩
    rw [integral_radialDensity_eq hA.compl x hs.1.le
      (ae_restrict_of_ae_restrict_of_subset hsub' (hmain.mono fun t ht ↦ ht.2.1.lt_top))]
    simp only [hH]
    rw [sdiff_eq, inter_comm]
  have hint : ∀ S : Set E, (∀ᵐ s ∂(volume.restrict (Ioc 0 R'')),
      (radialDensity S x s).toReal ≤ K * s ^ (n - 1)) →
      IntervalIntegrable (fun s ↦ (radialDensity S x s).toReal) volume 0 R'' := by
    intro S hbd
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hR''pos.le).2
      (Measure.integrableOn_of_bounded (M := K * R'' ^ (n - 1)) measure_Ioc_lt_top.ne
        (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable ?_)
    filter_upwards [hbd, ae_restrict_mem measurableSet_Ioc] with s hs hsm
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsm.1.le hsm.2 _) hK0)
  have hgi := hint A (hmain.mono fun s hs ↦ hs.2.2.1)
  have hhi := hint Aᶜ (hmain.mono fun s hs ↦ hs.2.2.2.1)
  have hpos : ∀ r ∈ Ioc 0 R'', 0 < min (∫ t in (0 : ℝ)..r, (radialDensity A x t).toReal)
      (∫ t in (0 : ℝ)..r, (radialDensity Aᶜ x t).toReal) := by
    intro r hr
    rw [(hident r hr).1, (hident r hr).2]
    have hrb := hsub hr
    obtain ⟨hv1, hv2⟩ := pos_volumes_of_pos_varMeasure hf (hball r hrb)
      (hD r ⟨hr.1, hrb.2.trans_le (min_le_right _ _)⟩).1
    have hfin1 : volume (A ∩ ball x r) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hfin2 : volume (ball x r \ A) ≠ ∞ :=
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    exact lt_min (ENNReal.toReal_pos hv1.ne' hfin1) (ENNReal.toReal_pos hv2.ne' hfin2)
  have hg : ∀ᵐ s, s ∈ Ioc 0 R'' → β * (min (∫ t in (0 : ℝ)..s, (radialDensity A x t).toReal)
      (∫ t in (0 : ℝ)..s, (radialDensity Aᶜ x t).toReal)) ^ q ≤ (radialDensity A x s).toReal := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hmain, ae_restrict_mem measurableSet_Ioc] with s hs hsm
    rw [(hident s hsm).1, (hident s hsm).2]
    exact hs.2.2.2.2.1
  have hh : ∀ᵐ s, s ∈ Ioc 0 R'' → β * (min (∫ t in (0 : ℝ)..s, (radialDensity A x t).toReal)
      (∫ t in (0 : ℝ)..s, (radialDensity Aᶜ x t).toReal)) ^ q ≤ (radialDensity Aᶜ x s).toReal := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hmain, ae_restrict_mem measurableSet_Ioc] with s hs hsm
    rw [(hident s hsm).1, (hident s hsm).2]
    exact hs.2.2.2.2.2
  have hode := ode_comparison (g := fun s ↦ (radialDensity A x s).toReal)
    (h := fun s ↦ (radialDensity Aᶜ x s).toReal) hq0 hq1' hβpos hR''pos hgi hhi hpos hg hh
  refine ⟨β * ((1 - q) * β ^ q) ^ n, by have := sub_pos.2 hq1'; positivity, R'', hR''pos,
    fun r hr hrR ↦ ?_⟩
  have h1 := hode r ⟨hr.le, hrR⟩
  rw [(hident r ⟨hr, hrR⟩).1, (hident r ⟨hr, hrR⟩).2] at h1
  have e : 1 / (1 - q) = (n : ℝ) := by rw [hq1]; field_simp
  rw [e, Real.rpow_natCast, mul_pow] at h1
  have e2 : β * ((1 - q) * β ^ q) ^ n * r ^ n = β * (((1 - q) * β ^ q) ^ n * r ^ n) := by ring
  rw [e2]
  exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩

theorem reducedBoundary_volume_lower {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ c : ℝ≥0, 0 < c ∧ ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      c * ENNReal.ofReal r ^ (Module.finrank ℝ E) ≤ volume (A ∩ ball x r) ∧
      c * ENNReal.ofReal r ^ (Module.finrank ℝ E) ≤ volume (ball x r \ A) := by
  obtain ⟨c, hc, r₀, hr₀, h⟩ := exists_volume_lower_real hA hf hx hp
  refine ⟨c.toNNReal, by simpa using hc, r₀, hr₀, fun r hr hrr ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h r hr hrr.le
  have key : ∀ S : Set E, volume S ≠ ∞ → c * r ^ Module.finrank ℝ E ≤ (volume S).toReal →
      (c.toNNReal : ℝ≥0∞) * ENNReal.ofReal r ^ (Module.finrank ℝ E) ≤ volume S := by
    intro S hS hle
    calc (c.toNNReal : ℝ≥0∞) * ENNReal.ofReal r ^ (Module.finrank ℝ E)
        = ENNReal.ofReal (c * r ^ Module.finrank ℝ E) := by
          rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow hr.le]; rfl
      _ ≤ ENNReal.ofReal (volume S).toReal := ENNReal.ofReal_le_ofReal hle
      _ = volume S := ENNReal.ofReal_toReal hS
  exact ⟨key _ ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne h1,
    key _ ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne h2⟩

theorem reducedBoundary_perimeter_lower {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ c : ℝ≥0, 0 < c ∧ ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      c * ENNReal.ofReal r ^ (Module.finrank ℝ E - 1) ≤
        varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r) := by
  set n := Module.finrank ℝ E with hn
  have hnpos : 0 < n := by exact_mod_cast hp.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hsum : (n : ℝ)⁻¹ + (p : ℝ)⁻¹ = 1 := by simpa using hp.coe.inv_add_inv_eq_one
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.symm.pos
  set q : ℝ := 1 / (p : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hnq : (n : ℝ) * q = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnpos, hq, one_div]
    have : (p : ℝ)⁻¹ = 1 - (n : ℝ)⁻¹ := by linarith
    rw [this]; field_simp; simp
  obtain ⟨Cr, hCr, hisoR⟩ := exists_isoperimetric_real Ω hp
  obtain ⟨c, hc, r₀, hr₀, hvol⟩ := exists_volume_lower_real hA hf hx hp
  obtain ⟨R, hRpos, hR⟩ := exists_closedBall_subset_opens hx.1
  set c₂ : ℝ := c ^ q / Cr with hc₂
  have hc₂pos : 0 < c₂ := by positivity
  refine ⟨c₂.toNNReal, by simpa using hc₂pos, min r₀ (R / 2), by positivity, fun r hr hrr ↦ ?_⟩
  have hrR : r < R := by have := hrr.trans_le (min_le_right _ _); linarith
  have hball : ball x r ⊆ (Ω : Set E) :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall hrR.le).trans hR)
  obtain ⟨h1, h2⟩ := hvol r hr (hrr.le.trans (min_le_left _ _))
  have hm : c * r ^ n ≤ min (volume (A ∩ ball x r)).toReal (volume (ball x r \ A)).toReal :=
    le_min h1 h2
  have h3 : (c * r ^ n) ^ q ≤ (min (volume (A ∩ ball x r)).toReal
      (volume (ball x r \ A)).toReal) ^ q := Real.rpow_le_rpow (by positivity) hm hq0.le
  have h4 := hisoR hA hf x r hr hball
  have e : (c * r ^ n) ^ q = c ^ q * r ^ (n - 1) := by
    rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr.le, hnq,
      Real.rpow_natCast]
  have h5 : c₂ * r ^ (n - 1) ≤
      (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal := by
    rw [hc₂, div_mul_eq_mul_div, div_le_iff₀ hCr]
    rw [e] at h3
    linarith
  have hfin : varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r) ≠ ∞ := measure_ne_top _ _
  calc (c₂.toNNReal : ℝ≥0∞) * ENNReal.ofReal r ^ (n - 1)
      = ENNReal.ofReal (c₂ * r ^ (n - 1)) := by
        rw [ENNReal.ofReal_mul hc₂pos.le, ENNReal.ofReal_pow hr.le]; rfl
    _ ≤ ENNReal.ofReal (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal :=
        ENNReal.ofReal_le_ofReal h5
    _ = _ := ENNReal.ofReal_toReal hfin

end BV
