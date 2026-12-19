/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# One-sided traces of functions with a measure derivative in one direction

Let `G : W × ℝ → ℝ` be integrable on `U × (-δ, δ)` and let `∂_t G = q m` there, for a finite
measure `m` and `|q| ≤ 1`, in the weak sense with test functions `ψ(y) K(t)` (`ψ` smooth, `K`
Lipschitz). Then `G` has one-sided traces `γ⁺, γ⁻` on `U × {0}`: for almost every `y₀ ∈ U`,
`r^{-(d+1)} ∫_{B_r(y₀) × (0, r)} |G - γ⁺(y₀)| → 0` (`d = dim W`), and similarly from below. The jump
part of `q m` on `U × {0}` is `(γ⁺ - γ⁻) dy`; in particular `q = 0` `m`-a.e. on the part of
`U × {0}` where `γ⁺ = γ⁻`.

## Proof

* `A_s(y) = s⁻¹ ∫_0^s G(y, t) dt`. Testing with the ramp `K` with
  `K' = s'⁻¹ 1_{(0,s')} - s⁻¹ 1_{(0,s)}` and duality give `∫_V |A_s - A_{s'}| ≤ m(V × (0, s'))`
  for open `V ⊆ U`: so `A_s → γ⁺` in `L¹`.
* The same for `G(·, t)` at almost every `t`: `∫_V |G(·, t) - γ⁺| ≤ m(V × (0, t])` (Lebesgue's
  differentiation theorem in `t` and Fatou's lemma). The lower trace by reflection `t ↦ -t`.
* At almost every `y₀`: `γ⁺` has a Lebesgue point and `m(B_r(y₀) × (0, r]) = o(r^d)` (the
  measures `S ↦ m(S × (0, ρ])` decrease to `0`, and their densities with respect to Lebesgue
  measure tend to `0` a.e.).
* Jump: test with the tent `K_s(t) = (1 - |t|/s)⁺` and let `s → 0`.

## Main declarations

* `HasVertDeriv`: the hypothesis.
* `HasVertDeriv.exists_trace`, `HasVertDeriv.exists_trace_neg`: the traces and the `L¹` estimates.
* `lintegral_enorm_le_of_forall_contDiff`: duality, `∫_V |F| ≤ c` if `|∫_V ψ F| ≤ c` for all
  smooth `ψ` with `|ψ| ≤ 1` and compact support in `V`.
* `ramp`, `vavg`: the ramp test functions and the vertical averages `A_{a,b}`.
* `HasVertDeriv.lintegral_vavg_sub_le`: `∫_V |A_{a,b} - A_{c,d}| ≤ m(V × (min a c, max b d))`.
* `HasVertDeriv.exists_lim`: the `L¹` limit of `A_{0,s}` as `s → 0`.
* `HasVertDeriv.comp_reflect`: the reflected problem `G(y, -t)`.

The box limits are in `BD/Trace/FlatLimit.lean`, the jump in `BD/Trace/FlatJump.lean`.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal ContDiff

noncomputable section

/-! ### Ramps -/

/-- The ramp from `0` (for `t ≤ a`) to `1` (for `t ≥ b`), affine on `[a, b]`. -/
def ramp (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

theorem ramp_nonneg (a b t : ℝ) : 0 ≤ ramp a b t := le_max_left _ _

theorem ramp_le_one (a b t : ℝ) : ramp a b t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : ramp a b t = 0 := by
  have : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [ramp, max_eq_left (min_le_of_right_le this)]

theorem ramp_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : ramp a b t = 1 := by
  have : 1 ≤ (t - a) / (b - a) := (one_le_div (sub_pos.2 hab)).2 (by linarith)
  rw [ramp, min_eq_left this, max_eq_right zero_le_one]

theorem ramp_of_mem {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    ramp a b t = (t - a) / (b - a) := by
  have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) (by linarith)
  have h1 : (t - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.2 hab)).2 (by linarith [ht.2])
  rw [ramp, min_eq_right h1, max_eq_right h0]

theorem lipschitzWith_ramp {a b : ℝ} (hab : a < b) :
    LipschitzWith (Real.toNNReal (b - a)⁻¹) (ramp a b) := by
  have h1 : LipschitzWith 1 (fun x : ℝ => max 0 (min 1 x)) :=
    (LipschitzWith.id.const_min 1).const_max 0
  have h2 : LipschitzWith (Real.toNNReal (b - a)⁻¹) (fun t : ℝ => (t - a) / (b - a)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.2 (sub_pos.2 hab).le),
      div_sub_div_same, sub_sub_sub_cancel_right, abs_div, abs_of_pos (sub_pos.2 hab),
      div_eq_inv_mul]
  have := h1.comp h2
  rw [one_mul] at this
  exact this

theorem hasDerivAt_ramp {a b t : ℝ} (hab : a < b) (hta : t ≠ a) (htb : t ≠ b) :
    HasDerivAt (ramp a b) ((Ioo a b).indicator (fun _ => (b - a)⁻¹) t) t := by
  rcases lt_or_gt_of_ne hta with h | h
  · rw [indicator_of_notMem (fun h' => by linarith [h'.1])]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx using ramp_of_le hab (le_of_lt hx)
  rcases lt_or_gt_of_ne htb with h' | h'
  · rw [indicator_of_mem (show t ∈ Ioo a b from ⟨h, h'⟩)]
    have : HasDerivAt (fun x => (x - a) / (b - a)) (1 / (b - a)) t :=
      ((hasDerivAt_id' t).sub_const a).div_const (b - a)
    rw [one_div] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with x hx using ramp_of_mem hab ⟨hx.1.le, hx.2.le⟩
  · rw [indicator_of_notMem (fun h'' => by linarith [h''.2])]
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h'] with x hx using ramp_of_ge hab (le_of_lt hx)

theorem ramp_sub_ramp_eq_zero {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∉ Ioo (min a c) (max b d)) : ramp a b t - ramp c d t = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with ht | ht
  · rw [ramp_of_le hab (ht.trans (min_le_left _ _)), ramp_of_le hcd (ht.trans (min_le_right _ _)),
      sub_zero]
  · rw [ramp_of_ge hab ((le_max_left _ _).trans ht), ramp_of_ge hcd ((le_max_right _ _).trans ht),
      sub_self]

theorem abs_ramp_sub_ramp_le (a b c d t : ℝ) : |ramp a b t - ramp c d t| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [ramp_nonneg a b t, ramp_le_one a b t, ramp_nonneg c d t,
    ramp_le_one c d t]

theorem tsupport_ramp_sub_ramp_subset {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    tsupport (fun t => ramp a b t - ramp c d t) ⊆ Icc (min a c) (max b d) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra hc
  exact ht (ramp_sub_ramp_eq_zero hab hcd fun h' => hc (Ioo_subset_Icc_self h'))

namespace BD

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-! ### Duality: an `L¹` bound from bounds on smooth test functions -/

section Duality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a compact `K` inside an open set `O` there is a smooth function with values in `[0, 1]`,
equal to `1` on `K`, with compact support inside `O`. -/
theorem exists_contDiff_eq_one_of_isCompact {K O : Set E} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O ∧
      (∀ x, φ x ∈ Icc 0 1) ∧ ∀ x ∈ K, φ x = 1 := by
  obtain ⟨O', hO', hKO', hcl, hcpt⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨φ, hφ, hrange, hsupp, h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hO' hK.isClosed hKO'
  refine ⟨φ, hφ, ?_, ?_, fun x => hrange (mem_range_self x), fun x hx => (h1 x).1 hx⟩
  · rw [HasCompactSupport, tsupport, hsupp]; exact hcpt
  · rw [tsupport, hsupp]; exact hcl

variable [MeasurableSpace E] [BorelSpace E]

/-- Auxiliary version of `lintegral_enorm_le_of_forall_contDiff` for strongly measurable `F`. -/
theorem lintegral_enorm_le_of_forall_contDiff_aux {μ : Measure E} {V : Set E} (hV : IsOpen V)
    {F : E → ℝ} (hFm : StronglyMeasurable F) (hF : IntegrableOn F V μ) {c : ℝ≥0∞}
    (h : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      (∀ y, |ψ y| ≤ 1) → ‖∫ y in V, ψ y * F y ∂μ‖ₑ ≤ c) :
    ∫⁻ y in V, ‖F y‖ₑ ∂μ ≤ c := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set η : ℝ≥0 := ε / 4 with hη_def
  have hη : (η : ℝ≥0∞) ≠ 0 := by simp [hη_def, hε.ne']
  set ν := (μ.restrict V).withDensity (fun y => ‖F y‖ₑ) with hν
  have hνS : ∀ S, MeasurableSet S → S ⊆ V → ν S = ∫⁻ y in S, ‖F y‖ₑ ∂μ := by
    intro S hS hSV
    rw [hν, withDensity_apply _ hS, Measure.restrict_restrict hS, inter_eq_left.2 hSV]
  have hνfin : ∀ S, ν S ≠ ⊤ := by
    intro S
    refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ S))
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hF.2.ne
  set P := V ∩ {y | 0 < F y}
  set N := V ∩ {y | F y < 0}
  have hP : MeasurableSet P :=
    hV.measurableSet.inter (measurableSet_lt measurable_const hFm.measurable)
  have hN : MeasurableSet N :=
    hV.measurableSet.inter (measurableSet_lt hFm.measurable measurable_const)
  obtain ⟨K₁, hK₁P, hK₁, hK₁ε⟩ := hP.exists_isCompact_sdiff_lt (hνfin P) hη
  obtain ⟨K₂, hK₂N, hK₂, hK₂ε⟩ := hN.exists_isCompact_sdiff_lt (hνfin N) hη
  have hK₁V : K₁ ⊆ V := hK₁P.trans inter_subset_left
  have hK₂V : K₂ ⊆ V := hK₂N.trans inter_subset_left
  have hK₁K₂ : K₁ ⊆ V \ K₂ := fun y hy => ⟨hK₁V hy, fun hy' =>
    lt_asymm (show 0 < F y from (hK₁P hy).2) (show F y < 0 from (hK₂N hy').2)⟩
  obtain ⟨φ₁, hφ₁, hφ₁c, hφ₁V, hφ₁01, hφ₁K⟩ :=
    exists_contDiff_eq_one_of_isCompact hK₁ (hV.sdiff hK₂.isClosed) hK₁K₂
  have hK₂' : K₂ ⊆ V \ tsupport φ₁ := fun y hy => ⟨hK₂V hy, fun hy' => (hφ₁V hy').2 hy⟩
  obtain ⟨φ₂, hφ₂, hφ₂c, hφ₂V, hφ₂01, hφ₂K⟩ :=
    exists_contDiff_eq_one_of_isCompact hK₂ (hV.sdiff (isClosed_tsupport _)) hK₂'
  set ψ := fun y => φ₁ y - φ₂ y with hψ
  have hφ₂z : ∀ y ∈ tsupport φ₁, φ₂ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hy' => (hφ₂V hy').2 hy
  have hψ1 : ∀ y, |ψ y| ≤ 1 := by
    intro y
    by_cases hy : y ∈ tsupport φ₁
    · simp only [hψ, hφ₂z y hy, sub_zero]
      rw [abs_le]; constructor <;> linarith [(hφ₁01 y).1, (hφ₁01 y).2]
    · simp only [hψ, image_eq_zero_of_notMem_tsupport hy, zero_sub, abs_neg]
      rw [abs_le]; constructor <;> linarith [(hφ₂01 y).1, (hφ₂01 y).2]
  have hψV : tsupport ψ ⊆ V := by
    refine (closure_minimal (fun y hy => ?_) ((isClosed_tsupport φ₁).union
      (isClosed_tsupport φ₂))).trans (union_subset (hφ₁V.trans sdiff_subset)
      (hφ₂V.trans sdiff_subset))
    by_contra hc
    simp only [mem_union, not_or] at hc
    exact hy (by simp [hψ, image_eq_zero_of_notMem_tsupport hc.1,
      image_eq_zero_of_notMem_tsupport hc.2])
  have hbound := h ψ (hφ₁.sub hφ₂) (hφ₁c.sub hφ₂c) hψV hψ1
  set B := (P \ K₁) ∪ (N \ K₂)
  have hB : MeasurableSet B := (hP.diff hK₁.measurableSet).union (hN.diff hK₂.measurableSet)
  have hBV : B ⊆ V := union_subset (sdiff_subset.trans inter_subset_left)
    (sdiff_subset.trans inter_subset_left)
  have hpt : ∀ y ∈ V, ‖F y‖ - ψ y * F y ≤ 2 * B.indicator (fun y => ‖F y‖) y := by
    intro y hyV
    have h2 : ‖F y‖ - ψ y * F y ≤ 2 * ‖F y‖ := by
      have : |ψ y * F y| ≤ ‖F y‖ := by
        rw [abs_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (abs_nonneg _) (hψ1 y)
      linarith [neg_abs_le (ψ y * F y)]
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB]; exact h2
    · rw [indicator_of_notMem hyB, mul_zero]
      rcases lt_trichotomy (F y) 0 with hneg | hzero | hpos
      · have hyK : y ∈ K₂ := by by_contra hc; exact hyB (Or.inr ⟨⟨hyV, hneg⟩, hc⟩)
        have h1 : φ₁ y = 0 := image_eq_zero_of_notMem_tsupport (fun h' => (hφ₁V h').2 hyK)
        simp [hψ, h1, hφ₂K y hyK, Real.norm_eq_abs, abs_of_neg hneg]
      · simp [hzero]
      · have hyK : y ∈ K₁ := by by_contra hc; exact hyB (Or.inl ⟨⟨hyV, hpos⟩, hc⟩)
        have h2' : φ₂ y = 0 := hφ₂z y (subset_tsupport _ (by simp [hφ₁K y hyK]))
        simp [hψ, h2', hφ₁K y hyK, Real.norm_eq_abs, abs_of_pos hpos]
  have hψF : Integrable (fun y => ψ y * F y) (μ.restrict V) :=
    hF.bdd_mul (c := 1) (hφ₁.sub hφ₂).continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hψ1 y)
  have hI : ∫ y in V, ‖F y‖ ∂μ ≤ ‖∫ y in V, ψ y * F y ∂μ‖ + 2 * ∫ y in B, ‖F y‖ ∂μ := by
    have e2 : ∫ y in V, (‖F y‖ - ψ y * F y) ∂μ ≤
        ∫ y in V, 2 * B.indicator (fun y => ‖F y‖) y ∂μ :=
      setIntegral_mono_on (hF.norm.sub hψF) ((hF.norm.indicator hB).const_mul 2)
        hV.measurableSet hpt
    rw [integral_const_mul, setIntegral_indicator hB, inter_eq_right.2 hBV,
      integral_sub hF.norm hψF] at e2
    linarith [le_abs_self (∫ y in V, ψ y * F y ∂μ), Real.norm_eq_abs (∫ y in V, ψ y * F y ∂μ)]
  have hJ : ENNReal.ofReal (∫ y in B, ‖F y‖ ∂μ) ≤ η + η := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm (hF.mono_set hBV)]
    calc ∫⁻ y in B, ‖F y‖ₑ ∂μ
        ≤ ∫⁻ y in P \ K₁, ‖F y‖ₑ ∂μ + ∫⁻ y in N \ K₂, ‖F y‖ₑ ∂μ := lintegral_union_le _ _ _
      _ ≤ η + η := by
        rw [← hνS _ (hP.diff hK₁.measurableSet) (sdiff_subset.trans inter_subset_left),
          ← hνS _ (hN.diff hK₂.measurableSet) (sdiff_subset.trans inter_subset_left)]
        exact add_le_add hK₁ε.le hK₂ε.le
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hF]
  calc ENNReal.ofReal (∫ y in V, ‖F y‖ ∂μ)
      ≤ ENNReal.ofReal ‖∫ y in V, ψ y * F y ∂μ‖ + ENNReal.ofReal (2 * ∫ y in B, ‖F y‖ ∂μ) :=
        (ENNReal.ofReal_le_ofReal hI).trans ENNReal.ofReal_add_le
    _ ≤ c + 2 * (η + η) := by
        gcongr
        · rw [ofReal_norm]; exact hbound
        · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; gcongr
    _ = c + ε := by
        congr 1
        rw [show (2 : ℝ≥0∞) * (η + η) = ((2 * (η + η) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl]
        congr 1
        rw [hη_def]; ring

/-- **Duality**: if `|∫_V ψ F| ≤ c` for every smooth `ψ` with `|ψ| ≤ 1` and compact support in
the open set `V`, then `∫_V |F| ≤ c`. -/
theorem lintegral_enorm_le_of_forall_contDiff {μ : Measure E} {V : Set E} (hV : IsOpen V)
    {F : E → ℝ} (hF : IntegrableOn F V μ) {c : ℝ≥0∞}
    (h : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      (∀ y, |ψ y| ≤ 1) → ‖∫ y in V, ψ y * F y ∂μ‖ₑ ≤ c) :
    ∫⁻ y in V, ‖F y‖ₑ ∂μ ≤ c := by
  have hF' : Integrable F (μ.restrict V) := hF
  set F' := hF'.aestronglyMeasurable.mk F
  have hFF' : F =ᵐ[μ.restrict V] F' := hF'.aestronglyMeasurable.ae_eq_mk
  rw [lintegral_congr_ae (g := fun y => ‖F' y‖ₑ) (hFF'.mono fun y hy => by simp only [hy])]
  refine lintegral_enorm_le_of_forall_contDiff_aux hV
    hF'.aestronglyMeasurable.stronglyMeasurable_mk (hF'.congr hFF') fun ψ h1 h2 h3 h4 => ?_
  rw [← integral_congr_ae (f := fun y => ψ y * F y) (hFF'.mono fun y hy => congrArg (ψ y * ·) hy)]
  exact h ψ h1 h2 h3 h4

end Duality

/-- `∂_t G = q m` in `U × (-δ, δ)`, tested with `ψ(y) K(t)`. -/
structure HasVertDeriv (U : Set W) (δ : ℝ) (G : W × ℝ → ℝ) (m : Measure (W × ℝ))
    (q : W × ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  pos : 0 < δ
  integrableOn : IntegrableOn G (U ×ˢ Ioo (-δ) δ)
  finite : m (U ×ˢ Ioo (-δ) δ) < ⊤
  measurable : Measurable q
  abs_le : ∀ p, |q p| ≤ 1
  eq : ∀ ψ : W → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    ∀ (K : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L K → tsupport K ⊆ Ioo (-δ) δ →
      ∫ p in U ×ˢ Ioo (-δ) δ, G p * (ψ p.1 * deriv K p.2) =
        - ∫ p in U ×ˢ Ioo (-δ) δ, ψ p.1 * K p.2 * q p ∂m

/-- The vertical average `(b - a)⁻¹ ∫_a^b G(y, t) dt`. -/
def vavg (G : W × ℝ → ℝ) (a b : ℝ) (y : W) : ℝ := (b - a)⁻¹ * ∫ t in Ioo a b, G (y, t)

/-- Lebesgue measure on a box `U × I` as a product measure. -/
theorem volume_restrict_prod (U : Set W) (I : Set ℝ) :
    (volume : Measure (W × ℝ)).restrict (U ×ˢ I) =
      (volume.restrict U).prod (volume.restrict I) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- The reflection `(y, t) ↦ (y, -t)`. -/
def reflect : (W × ℝ) ≃ᵐ (W × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk measurable_snd.neg
  measurable_invFun := measurable_fst.prodMk measurable_snd.neg

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W] in
@[simp] theorem reflect_apply (p : W × ℝ) : reflect p = (p.1, -p.2) := rfl

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W] in
theorem reflect_preimage_prod (A : Set W) (I : Set ℝ) :
    reflect ⁻¹' (A ×ˢ I) = A ×ˢ (Neg.neg ⁻¹' I) := rfl

theorem measurePreserving_reflect : MeasurePreserving (reflect : W × ℝ → W × ℝ) volume volume :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

theorem neg_preimage_Ioo (a b : ℝ) : Neg.neg ⁻¹' Ioo a b = Ioo (-b) (-a) := by
  ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
    constructor <;> linarith

theorem neg_preimage_Ioc (a b : ℝ) : Neg.neg ⁻¹' Ioc a b = Ico (-b) (-a) := by
  ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;>
    constructor <;> linarith

namespace HasVertDeriv

variable {U : Set W} {δ : ℝ} {G : W × ℝ → ℝ} {m : Measure (W × ℝ)} {q : W × ℝ → ℝ}

/-- `G` is integrable on `U × (a, b)` with respect to the product measure. -/
theorem integrable_prod (h : HasVertDeriv U δ G m q) {a b : ℝ} (ha : -δ ≤ a) (hb : b ≤ δ) :
    Integrable G ((volume.restrict U).prod (volume.restrict (Ioo a b))) := by
  rw [← volume_restrict_prod]
  exact h.integrableOn.mono_set (prod_mono subset_rfl (Ioo_subset_Ioo ha hb))

/-- The vertical averages are integrable on `U`. -/
theorem integrableOn_vavg (h : HasVertDeriv U δ G m q) {a b : ℝ} (ha : -δ ≤ a) (hb : b ≤ δ) :
    IntegrableOn (vavg G a b) U :=
  (h.integrable_prod ha hb).integral_prod_left.const_mul _

/-- Testing `∂_t G = q m` with `ψ(y) K(t)`, `K` the difference of two ramps. -/
theorem integral_mul_vavg_sub (h : HasVertDeriv U δ G m q) {ψ : W → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    {a b c d : ℝ} (ha : -δ < a) (hab : a < b) (hb : b < δ) (hc : -δ < c) (hcd : c < d)
    (hd : d < δ) :
    ∫ y in U, ψ y * (vavg G a b y - vavg G c d y) =
      - ∫ p in U ×ˢ Ioo (-δ) δ, ψ p.1 * (ramp a b p.2 - ramp c d p.2) * q p ∂m := by
  set K : ℝ → ℝ := fun t => ramp a b t - ramp c d t with hK
  have hL : LipschitzWith _ K := (lipschitzWith_ramp hab).sub (lipschitzWith_ramp hcd)
  have hKs : tsupport K ⊆ Ioo (-δ) δ := (tsupport_ramp_sub_ramp_subset hab hcd).trans
    (Icc_subset_Ioo (lt_min ha hc) (max_lt hb hd))
  rw [← h.eq ψ hψ hψc hψU K _ hL hKs]
  obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hint : Integrable (fun p : W × ℝ => G p * (ψ p.1 * deriv K p.2))
      ((volume.restrict U).prod (volume.restrict (Ioo (-δ) δ))) :=
    (h.integrable_prod le_rfl le_rfl).mul_bdd
      (((hψ.continuous.measurable.comp measurable_fst).mul
        ((measurable_deriv K).comp measurable_snd)).aestronglyMeasurable)
      (Eventually.of_forall fun p => by
        rw [norm_mul]
        exact mul_le_mul (hCψ _) (norm_deriv_le_of_lipschitz hL) (norm_nonneg _)
          ((norm_nonneg _).trans (hCψ p.1)))
  rw [volume_restrict_prod, integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [(h.integrable_prod le_rfl le_rfl).prod_right_ae] with y hy
  have hder : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)), G (y, t) * (ψ y * deriv K t) =
      ψ y * ((b - a)⁻¹ * (Ioo a b).indicator (fun t => G (y, t)) t) -
        ψ y * ((d - c)⁻¹ * (Ioo c d).indicator (fun t => G (y, t)) t) := by
    refine ae_restrict_of_ae ?_
    have hfin : volume ({a, b, c, d} : Set ℝ) = 0 := Set.Finite.measure_zero (by simp) _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfin] with t ht
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
    have hdK : HasDerivAt K _ t :=
      (hasDerivAt_ramp hab ht.1 ht.2.1).sub (hasDerivAt_ramp hcd ht.2.2.1 ht.2.2.2)
    rw [hdK.deriv]
    by_cases h1 : t ∈ Ioo a b <;> by_cases h2 : t ∈ Ioo c d <;> simp [h1, h2] <;> ring
  have hi1 := hy.indicator (measurableSet_Ioo (a := a) (b := b))
  have hi2 := hy.indicator (measurableSet_Ioo (a := c) (b := d))
  rw [integral_congr_ae hder, integral_sub ((hi1.const_mul _).const_mul _)
    ((hi2.const_mul _).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, setIntegral_indicator measurableSet_Ioo,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 (Ioo_subset_Ioo ha.le hb.le),
    inter_eq_right.2 (Ioo_subset_Ioo hc.le hd.le), vavg, vavg, mul_sub]

/-- The bound `|∫_V ψ (A_{a,b} - A_{c,d})| ≤ m(V × (min a c, max b d))` for `|ψ| ≤ 1`. -/
theorem enorm_integral_mul_vavg_sub_le (h : HasVertDeriv U δ G m q) {V : Set W}
    (hV : IsOpen V) (hVU : V ⊆ U) {ψ : W → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ V) (hψ1 : ∀ y, |ψ y| ≤ 1)
    {a b c d : ℝ} (ha : -δ < a) (hab : a < b) (hb : b < δ) (hc : -δ < c) (hcd : c < d)
    (hd : d < δ) :
    ‖∫ y in V, ψ y * (vavg G a b y - vavg G c d y)‖ₑ ≤
      m (V ×ˢ Ioo (min a c) (max b d)) := by
  have hzero : ∀ y ∉ V, ψ y * (vavg G a b y - vavg G c d y) = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hψV h')), zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (fun y hy => hzero y (fun h' => hy (hVU h'))),
    h.integral_mul_vavg_sub hψ hψc (hψV.trans hVU) ha hab hb hc hcd hd, eNorm_neg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ p in U ×ˢ Ioo (-δ) δ, ‖ψ p.1 * (ramp a b p.2 - ramp c d p.2) * q p‖ₑ ∂m
      ≤ ∫⁻ p in U ×ˢ Ioo (-δ) δ, (V ×ˢ Ioo (min a c) (max b d)).indicator 1 p ∂m := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ V ×ˢ Ioo (min a c) (max b d)
        · rw [indicator_of_mem hp, Pi.one_apply, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul, abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _)
            (hψ1 _)).trans (abs_ramp_sub_ramp_le _ _ _ _ _))).trans (h.abs_le p)
        · rw [indicator_of_notMem hp]
          simp only [mem_prod, not_and_or] at hp
          rcases hp with hp | hp
          · simp [image_eq_zero_of_notMem_tsupport (fun h' => hp (hψV h'))]
          · simp [ramp_sub_ramp_eq_zero hab hcd hp]
    _ = m.restrict (U ×ˢ Ioo (-δ) δ) (V ×ˢ Ioo (min a c) (max b d)) :=
        lintegral_indicator_one (hV.measurableSet.prod measurableSet_Ioo)
    _ ≤ m (V ×ˢ Ioo (min a c) (max b d)) := Measure.restrict_apply_le _ _

/-- **The basic `L¹` estimate**: `∫_V |A_{a,b} - A_{c,d}| ≤ m(V × (min a c, max b d))`. -/
theorem lintegral_vavg_sub_le (h : HasVertDeriv U δ G m q) {V : Set W} (hV : IsOpen V)
    (hVU : V ⊆ U) {a b c d : ℝ} (ha : -δ < a) (hab : a < b) (hb : b < δ) (hc : -δ < c)
    (hcd : c < d) (hd : d < δ) :
    ∫⁻ y in V, ‖vavg G a b y - vavg G c d y‖ₑ ≤ m (V ×ˢ Ioo (min a c) (max b d)) :=
  lintegral_enorm_le_of_forall_contDiff hV
    (((h.integrableOn_vavg ha.le hb.le).sub (h.integrableOn_vavg hc.le hd.le)).mono_set hVU)
    fun _ h1 h2 h3 h4 => h.enorm_integral_mul_vavg_sub_le hV hVU h1 h2 h3 h4 ha hab hb hc hcd hd

/-- `m(V × (0, s]) → 0` as `s → 0⁺`. -/
theorem tendsto_measure_prod_Ioc (h : HasVertDeriv U δ G m q) {V : Set W}
    (hV : MeasurableSet V) (hVU : V ⊆ U) :
    Tendsto (fun s => m (V ×ˢ Ioc 0 s)) (𝓝[>] 0) (𝓝 0) := by
  have hsub : V ×ˢ Ioc 0 (δ / 2) ⊆ U ×ˢ Ioo (-δ) δ := prod_mono hVU fun t ht =>
    ⟨by linarith [ht.1, h.pos], by linarith [ht.2, h.pos]⟩
  have := tendsto_measure_biInter_gt (μ := m) (s := fun s => V ×ˢ Ioc (0 : ℝ) s) (a := 0)
    (fun _ _ => (hV.prod measurableSet_Ioc).nullMeasurableSet)
    (fun _ _ _ hij => prod_mono subset_rfl (Ioc_subset_Ioc_right hij))
    ⟨δ / 2, half_pos h.pos, ne_top_of_le_ne_top h.finite.ne (measure_mono hsub)⟩
  have hempty : (⋂ r > (0 : ℝ), V ×ˢ Ioc (0 : ℝ) r) = ∅ := by
    ext ⟨y, t⟩
    simp only [mem_iInter, mem_prod, mem_Ioc, mem_empty_iff_false, iff_false, not_forall]
    by_cases ht : 0 < t
    · exact ⟨t / 2, half_pos ht, fun h' => by linarith [h'.2.2]⟩
    · exact ⟨1, one_pos, fun h' => ht h'.2.1⟩
  rwa [hempty, measure_empty] at this

/-- **Existence of the trace**: `A_s = vavg G 0 s` converges in `L¹(U)` as `s → 0`, with
`∫_V |A_s - γ| ≤ m(V × (0, s])`. -/
theorem exists_lim (h : HasVertDeriv U δ G m q) :
    ∃ γ : W → ℝ, Measurable γ ∧ ∀ V, IsOpen V → V ⊆ U → ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in V, ‖vavg G 0 s y - γ y‖ₑ ≤ m (V ×ˢ Ioc 0 s) := by
  have h0 : -δ < 0 := neg_lt_zero.2 h.pos
  set s : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2) with hs_def
  have hs : ∀ n, s n ∈ Ioo 0 δ := fun n =>
    ⟨div_pos h.pos (by positivity),
      div_lt_self h.pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have hs_anti : Antitone s := fun i j hij =>
    div_le_div_of_nonneg_left h.pos.le (by positivity) (by gcongr)
  have hs_lim : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hs n).1⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hmem : ∀ n, MemLp (vavg G 0 (s n)) 1 (volume.restrict U) := fun n =>
    memLp_one_iff_integrable.2 (h.integrableOn_vavg h0.le (hs n).2.le)
  set F : ℕ → Lp ℝ 1 (volume.restrict U) := fun n => (hmem n).toLp _
  have hfin : ∀ r ∈ Ioo 0 δ, m (U ×ˢ Ioc 0 r) ≠ ⊤ := fun r hr =>
    ne_top_of_le_ne_top h.finite.ne (measure_mono (prod_mono subset_rfl fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2, hr.2]⟩))
  have hb : Tendsto (fun N => (m (U ×ˢ Ioc 0 (s N))).toReal) atTop (𝓝 0) := by
    have := (h.tendsto_measure_prod_Ioc h.isOpen.measurableSet subset_rfl).comp hs_lim
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  have hcau : CauchySeq F := by
    refine cauchySeq_of_le_tendsto_0 _ (fun n k N hn hk => ?_) hb
    rw [dist_edist, Lp.edist_toLp_toLp, eLpNorm_one_eq_lintegral_eNorm
      ((hmem n).aestronglyMeasurable.sub (hmem k).aestronglyMeasurable)]
    refine ENNReal.toReal_mono (hfin _ (hs N)) ?_
    calc ∫⁻ y in U, ‖(vavg G 0 (s n) - vavg G 0 (s k)) y‖ₑ
        ≤ m (U ×ˢ Ioo (min 0 0) (max (s n) (s k))) :=
          h.lintegral_vavg_sub_le h.isOpen subset_rfl h0 (hs n).1 (hs n).2 h0 (hs k).1 (hs k).2
      _ ≤ m (U ×ˢ Ioc 0 (s N)) := by
          refine measure_mono (prod_mono subset_rfl ?_)
          rw [min_self]
          exact Ioo_subset_Ioc_self.trans
            (Ioc_subset_Ioc_right (max_le (hs_anti hn) (hs_anti hk)))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, (Lp.stronglyMeasurable L).measurable, fun V hV hVU t ht => ?_⟩
  have hL' : Tendsto (fun n => ∫⁻ y in U, ‖vavg G 0 (s n) y - L y‖ₑ) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' F L).1 hL).congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
    refine lintegral_congr_ae ?_
    filter_upwards [(hmem n).coeFn_toLp] with y hy
    simp [F, hy]
  have hlim : Tendsto (fun n => m (V ×ˢ Ioc 0 t) + ∫⁻ y in U, ‖vavg G 0 (s n) y - L y‖ₑ)
      atTop (𝓝 (m (V ×ˢ Ioc 0 t))) := by
    simpa using tendsto_const_nhds.add hL'
  refine ge_of_tendsto hlim ?_
  filter_upwards [(tendsto_nhdsWithin_iff.1 hs_lim).1.eventually (gt_mem_nhds ht.1)] with n hn
  have hmeas : AEMeasurable (fun y => ‖vavg G 0 (s n) y - L y‖ₑ) (volume.restrict V) :=
    (((h.integrableOn_vavg h0.le (hs n).2.le).mono_set hVU).aestronglyMeasurable.sub
      (Lp.stronglyMeasurable L).aestronglyMeasurable).eNorm
  calc ∫⁻ y in V, ‖vavg G 0 t y - L y‖ₑ
      ≤ ∫⁻ y in V, (‖vavg G 0 t y - vavg G 0 (s n) y‖ₑ + ‖vavg G 0 (s n) y - L y‖ₑ) :=
        lintegral_mono fun y => by rw [← sub_add_sub_cancel (vavg G 0 t y) (vavg G 0 (s n) y)]
                                   exact eNorm_add_le _ _
    _ = (∫⁻ y in V, ‖vavg G 0 t y - vavg G 0 (s n) y‖ₑ) +
          ∫⁻ y in V, ‖vavg G 0 (s n) y - L y‖ₑ := lintegral_add_right' _ hmeas
    _ ≤ m (V ×ˢ Ioc 0 t) + ∫⁻ y in U, ‖vavg G 0 (s n) y - L y‖ₑ := by
        refine add_le_add ((h.lintegral_vavg_sub_le hV hVU h0 ht.1 ht.2 h0 (hs n).1
          (hs n).2).trans (measure_mono (prod_mono subset_rfl ?_))) (lintegral_mono_set hVU)
        rw [min_self, max_eq_left hn.le]
        exact Ioo_subset_Ioc_self

/-- **Traces of the slices** (for strongly measurable `G`): for a.e. `t ∈ (0, δ)`,
`∫_V |G(·, t) - γ| ≤ m(V × (0, t])`. Lebesgue's differentiation theorem in `t`. -/
theorem ae_lintegral_le_of_stronglyMeasurable (h : HasVertDeriv U δ G m q)
    (hG : StronglyMeasurable G) {γ : W → ℝ} (hγ : Measurable γ)
    (h1 : ∀ V, IsOpen V → V ⊆ U → ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in V, ‖vavg G 0 s y - γ y‖ₑ ≤ m (V ×ˢ Ioc 0 s)) :
    ∀ᵐ t, t ∈ Ioo 0 δ → ∀ V, IsOpen V → V ⊆ U →
      ∫⁻ y in V, ‖G (y, t) - γ y‖ₑ ≤ m (V ×ˢ Ioc 0 t) := by
  have h0 : -δ < 0 := neg_lt_zero.2 h.pos
  set hk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hk_def
  have hk_pos : ∀ k, 0 < hk k := fun k => by positivity
  have hk_lim : Tendsto hk atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Φ : ℕ → W × ℝ → ℝ := fun k p => vavg G (p.2 - hk k) p.2 p.1 with hΦ_def
  have hΦ : ∀ k, Measurable (Φ k) := by
    intro k
    set S := {z : (W × ℝ) × ℝ | z.1.2 - hk k < z.2 ∧ z.2 < z.1.2}
    have hS : MeasurableSet S :=
      (measurableSet_lt (f := fun z : (W × ℝ) × ℝ => z.1.2 - hk k) (g := fun z => z.2)
        (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (f := fun z : (W × ℝ) × ℝ => z.2) (g := fun z => z.1.2)
          (by fun_prop) (by fun_prop))
    have hH : StronglyMeasurable (S.indicator fun z => G (z.1.1, z.2)) :=
      (hG.comp_measurable (by fun_prop)).indicator hS
    have h3 : (fun p : W × ℝ => ∫ τ in Ioo (p.2 - hk k) p.2, G (p.1, τ)) =
        fun p => ∫ τ, S.indicator (fun z => G (z.1.1, z.2)) (p, τ) := by
      ext p
      rw [← integral_indicator measurableSet_Ioo]
      rfl
    have h4 : Measurable fun p : W × ℝ => ∫ τ in Ioo (p.2 - hk k) p.2, G (p.1, τ) := by
      rw [h3]; exact hH.integral_prod_right'.measurable
    exact (by fun_prop : Measurable fun p : W × ℝ => (p.2 - (p.2 - hk k))⁻¹).mul h4
  set C := {p : W × ℝ | p.2 ∈ Ioo 0 δ → Tendsto (fun k => Φ k p - G p) atTop (𝓝 0)}
  have hC : MeasurableSet C := by
    have : C = {p : W × ℝ | p.2 ∈ Ioo 0 δ}ᶜ ∪
        {p | Tendsto (fun k => Φ k p - G p) atTop (𝓝 0)} := by
      ext p; simp only [C, mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [this]
    exact (measurableSet_Ioo.preimage measurable_snd).compl.union
      (measurableSet_tendsto _ fun k => (hΦ k).sub hG.measurable)
  have hae : ∀ᵐ y ∂(volume.restrict U), ∀ᵐ t, (y, t) ∈ C := by
    filter_upwards [(h.integrable_prod le_rfl le_rfl).prod_right_ae] with y hy
    set f := (Ioo (-δ) δ).indicator (fun t => G (y, t))
    have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioo).2 hy
    filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1)
      |>.ae_tendsto_average hf.locallyIntegrable] with t ht htI
    have hlim : Tendsto (fun k => t - hk k) atTop (𝓝[<] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.sub hk_lim,
        Eventually.of_forall fun k => ?_⟩
      simp [hk_pos k]
    have h1 := (ht.comp (Real.tendsto_Icc_vitaliFamily_left t)).comp hlim
    have hft : f t = G (y, t) := indicator_of_mem (Ioo_subset_Ioo h0.le le_rfl htI) _
    rw [hft, ← tendsto_sub_nhds_zero_iff] at h1
    refine h1.congr' ?_
    filter_upwards [(tendsto_order.1 hk_lim).2 t htI.1] with k hk'
    have hsub : Ioo (t - hk k) t ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (by linarith) htI.2.le
    simp only [Function.comp_apply, Φ, vavg]
    rw [setAverage_eq, Real.volume_real_Icc_of_le (by linarith [hk_pos k]),
      integral_Icc_eq_integral_Ioo, setIntegral_indicator measurableSet_Ioo,
      inter_eq_left.2 hsub, smul_eq_mul]
  have hswap : ∀ᵐ t, ∀ᵐ y ∂(volume.restrict U), (y, t) ∈ C :=
    (Measure.ae_ae_comm (p := fun y t => (y, t) ∈ C) (by simpa using hC)).1 hae
  filter_upwards [hswap] with t ht htI V hV hVU
  have hconv : ∀ᵐ y ∂(volume.restrict V), Tendsto (fun k => ‖Φ k (y, t) - γ y‖ₑ) atTop
      (𝓝 ‖G (y, t) - γ y‖ₑ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU ht] with y hy
    exact ((tendsto_sub_nhds_zero_iff.1 (hy htI)).sub_const (γ y)).eNorm
  have hbd : ∀ s ∈ Ioo 0 t, liminf (fun k => ∫⁻ y in V, ‖Φ k (y, t) - γ y‖ₑ) atTop ≤
      m (V ×ˢ Ioc 0 t) + m (V ×ˢ Ioc 0 s) := by
    intro s hs
    have hsδ : s ∈ Ioo 0 δ := ⟨hs.1, hs.2.trans htI.2⟩
    have hmeas : AEMeasurable (fun y => ‖vavg G 0 s y - γ y‖ₑ) (volume.restrict V) :=
      (((h.integrableOn_vavg h0.le hsδ.2.le).mono_set hVU).aestronglyMeasurable.sub
        hγ.aestronglyMeasurable).eNorm
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [(tendsto_order.1 hk_lim).2 t htI.1] with k hk'
    calc ∫⁻ y in V, ‖Φ k (y, t) - γ y‖ₑ
        ≤ ∫⁻ y in V, (‖Φ k (y, t) - vavg G 0 s y‖ₑ + ‖vavg G 0 s y - γ y‖ₑ) :=
          lintegral_mono fun y => by rw [← sub_add_sub_cancel (Φ k (y, t)) (vavg G 0 s y)]
                                     exact eNorm_add_le _ _
      _ = (∫⁻ y in V, ‖Φ k (y, t) - vavg G 0 s y‖ₑ) + ∫⁻ y in V, ‖vavg G 0 s y - γ y‖ₑ :=
          lintegral_add_right' _ hmeas
      _ ≤ m (V ×ˢ Ioc 0 t) + m (V ×ˢ Ioc 0 s) := by
          have hpos : 0 ≤ t - hk k := by linarith
          refine add_le_add ((h.lintegral_vavg_sub_le (a := t - hk k) (b := t) (c := 0) (d := s)
            hV hVU (by linarith) (by linarith [hk_pos k]) htI.2 h0 hs.1 hsδ.2).trans
            (measure_mono (prod_mono subset_rfl ?_))) (h1 V hV hVU s hsδ)
          rw [min_eq_right hpos, max_eq_left hs.2.le]
          exact Ioo_subset_Ioc_self
  calc ∫⁻ y in V, ‖G (y, t) - γ y‖ₑ
      = ∫⁻ y in V, liminf (fun k => ‖Φ k (y, t) - γ y‖ₑ) atTop :=
        lintegral_congr_ae (hconv.mono fun y hy => hy.liminf_eq.symm)
    _ ≤ liminf (fun k => ∫⁻ y in V, ‖Φ k (y, t) - γ y‖ₑ) atTop :=
        lintegral_liminf_le' fun k =>
          (((hΦ k).comp measurable_prodMk_right).sub hγ).eNorm.aemeasurable
    _ ≤ m (V ×ˢ Ioc 0 t) := by
        have hlim : Tendsto (fun s => m (V ×ˢ Ioc 0 t) + m (V ×ˢ Ioc 0 s)) (𝓝[>] 0)
            (𝓝 (m (V ×ˢ Ioc 0 t))) := by
          simpa using tendsto_const_nhds.add (h.tendsto_measure_prod_Ioc hV.measurableSet hVU)
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT htI.1] with s hs using hbd s hs

/-- `HasVertDeriv` only depends on the a.e. class of `G` on `U × (-δ, δ)`. -/
theorem congr_ae (h : HasVertDeriv U δ G m q) {g : W × ℝ → ℝ}
    (hg : G =ᵐ[volume.restrict (U ×ˢ Ioo (-δ) δ)] g) : HasVertDeriv U δ g m q where
  isOpen := h.isOpen
  pos := h.pos
  integrableOn := Integrable.congr h.integrableOn hg
  finite := h.finite
  measurable := h.measurable
  abs_le := h.abs_le
  eq ψ hψ hψc hψU K L hL hK := by
    rw [← h.eq ψ hψ hψc hψU K L hL hK]
    exact (integral_congr_ae (hg.mono fun p hp => by simp only [hp])).symm

/-- The reflected problem: `∂_t (G(y, -t)) = -q(y, -t) (m ∘ reflect)`. -/
theorem comp_reflect (h : HasVertDeriv U δ G m q) :
    HasVertDeriv U δ (fun p => G (p.1, -p.2)) (m.map reflect) (fun p => -q (p.1, -p.2)) where
  isOpen := h.isOpen
  pos := h.pos
  integrableOn := by
    have := (measurePreserving_reflect (W := W)).integrableOn_comp_preimage
      reflect.measurableEmbedding (f := G) (s := U ×ˢ Ioo (-δ) δ)
    rw [reflect_preimage_prod, neg_preimage_Ioo, neg_neg] at this
    exact this.2 h.integrableOn
  finite := by
    rw [reflect.map_apply, reflect_preimage_prod, neg_preimage_Ioo, neg_neg]
    exact h.finite
  measurable := (h.measurable.comp (by fun_prop)).neg
  abs_le p := by rw [abs_neg]; exact h.abs_le _
  eq ψ hψ hψc hψU K L hL hK := by
    set S := U ×ˢ Ioo (-δ) δ
    have hS : reflect ⁻¹' S = S := by
      rw [reflect_preimage_prod, neg_preimage_Ioo, neg_neg]
    have hL' : LipschitzWith L (fun t => K (-t)) := LipschitzWith.of_dist_le_mul fun x y => by
      have := hL.dist_le_mul (-x) (-y)
      rwa [dist_neg_neg] at this
    have hK' : tsupport (fun t => K (-t)) ⊆ Ioo (-δ) δ := by
      refine (tsupport_comp_subset_preimage K (f := Neg.neg) continuous_neg).trans ?_
      have : Neg.neg ⁻¹' Ioo (-δ) δ = Ioo (-δ) δ := by rw [neg_preimage_Ioo, neg_neg]
      exact (preimage_mono hK).trans this.subset
    have heq := h.eq ψ hψ hψc hψU _ L hL' hK'
    have h1 := (measurePreserving_reflect (W := W)).setIntegral_preimage_emb
      reflect.measurableEmbedding (fun p => G p * (ψ p.1 * -deriv (fun t => K (-t)) p.2)) S
    rw [hS] at h1
    simp only [reflect_apply, neg_neg, deriv_comp_neg] at h1
    simp only [deriv_comp_neg, mul_neg, integral_neg, neg_inj] at heq
    rw [h1, MeasurableEquiv.restrict_map, hS,
      reflect.measurableEmbedding.integral_map]
    simp only [reflect_apply, neg_neg, mul_neg, integral_neg, Prod.mk.eta]
    exact heq

end HasVertDeriv

/-- **The upper trace** `γ = lim_{s → 0} A_s`, `A_s(y) = s⁻¹ ∫_0^s G(y, t) dt`, with the
estimates `∫_V |A_s - γ| ≤ m(V × (0, s])` and, for a.e. `t`, `∫_V |G(·, t) - γ| ≤ m(V × (0, t])`. -/
theorem HasVertDeriv.exists_trace {U : Set W} {δ : ℝ} {G : W × ℝ → ℝ} {m : Measure (W × ℝ)}
    {q : W × ℝ → ℝ} (h : HasVertDeriv U δ G m q) :
    ∃ γ : W → ℝ, Measurable γ ∧
      (∀ V, IsOpen V → V ⊆ U → ∀ s ∈ Ioo 0 δ,
        ∫⁻ y in V, ‖s⁻¹ * (∫ t in Ioo 0 s, G (y, t)) - γ y‖ₑ ≤ m (V ×ˢ Ioc 0 s)) ∧
      (∀ V, IsOpen V → V ⊆ U → ∀ᵐ t, t ∈ Ioo 0 δ →
        ∫⁻ y in V, ‖G (y, t) - γ y‖ₑ ≤ m (V ×ˢ Ioc 0 t)) := by
  have hGm := h.integrableOn.aestronglyMeasurable
  set g := hGm.mk G
  have hgG : G =ᵐ[volume.restrict (U ×ˢ Ioo (-δ) δ)] g := hGm.ae_eq_mk
  have hg := h.congr_ae hgG
  have hgG' : G =ᵐ[(volume.restrict U).prod (volume.restrict (Ioo (-δ) δ))] g := by
    rwa [← volume_restrict_prod]
  have hy : ∀ᵐ y ∂volume.restrict U, ∀ᵐ t ∂volume.restrict (Ioo (-δ) δ),
      G (y, t) = g (y, t) := Measure.ae_ae_of_ae_prod hgG'
  have ht : ∀ᵐ t ∂volume.restrict (Ioo (-δ) δ), ∀ᵐ y ∂volume.restrict U,
      G (y, t) = g (y, t) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgG')
  obtain ⟨γ, hγ, h1⟩ := h.exists_lim
  have h1g : ∀ V, IsOpen V → V ⊆ U → ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in V, ‖vavg g 0 s y - γ y‖ₑ ≤ m (V ×ˢ Ioc 0 s) := by
    intro V hV hVU s hs
    refine le_of_eq_of_le (lintegral_congr_ae ?_) (h1 V hV hVU s hs)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU hy] with y hy
    rw [vavg, vavg, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo (by linarith [h.pos]) hs.2.le) hy)]
  have h2 := hg.ae_lintegral_le_of_stronglyMeasurable hGm.stronglyMeasurable_mk hγ h1g
  refine ⟨γ, hγ, fun V hV hVU s hs => by simpa [vavg] using h1 V hV hVU s hs,
    fun V hV hVU => ?_⟩
  filter_upwards [h2, (ae_restrict_iff' measurableSet_Ioo).1 ht] with t h2t htt htI
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (h2t htI V hV hVU)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU
    (htt (Ioo_subset_Ioo (by linarith [h.pos]) le_rfl htI))] with y hy
  rw [hy]

/-- **The lower trace**, by reflection `t ↦ -t`. -/
theorem HasVertDeriv.exists_trace_neg {U : Set W} {δ : ℝ} {G : W × ℝ → ℝ} {m : Measure (W × ℝ)}
    {q : W × ℝ → ℝ} (h : HasVertDeriv U δ G m q) :
    ∃ γ : W → ℝ, Measurable γ ∧
      (∀ V, IsOpen V → V ⊆ U → ∀ s ∈ Ioo 0 δ,
        ∫⁻ y in V, ‖s⁻¹ * (∫ t in Ioo (-s) 0, G (y, t)) - γ y‖ₑ ≤ m (V ×ˢ Ico (-s) 0)) ∧
      (∀ V, IsOpen V → V ⊆ U → ∀ᵐ t, t ∈ Ioo (-δ) 0 →
        ∫⁻ y in V, ‖G (y, t) - γ y‖ₑ ≤ m (V ×ˢ Ico t 0)) := by
  obtain ⟨γ, hγ, h1, h2⟩ := h.comp_reflect.exists_trace
  have hmap : ∀ (A : Set W) (I : Set ℝ), m.map reflect (A ×ˢ I) = m (A ×ˢ (Neg.neg ⁻¹' I)) :=
    fun A I => by rw [reflect.map_apply, reflect_preimage_prod]
  have hint : ∀ y s, ∫ t in Ioo 0 s, G (y, -t) = ∫ t in Ioo (-s) 0, G (y, t) := by
    intro y s
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => G (y, t)) (Ioo (-s) 0)
    rwa [neg_preimage_Ioo, neg_neg, neg_zero] at this
  refine ⟨γ, hγ, fun V hV hVU s hs => ?_, fun V hV hVU => ?_⟩
  · have := h1 V hV hVU s hs
    simp only [hint, hmap, neg_preimage_Ioc, neg_zero] at this
    exact this
  · filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (h2 V hV hVU)] with t ht htI
    have := ht ⟨by linarith [htI.2], by linarith [htI.1]⟩
    simp only [neg_neg, hmap, neg_preimage_Ioc, neg_zero] at this
    exact this

end BD
