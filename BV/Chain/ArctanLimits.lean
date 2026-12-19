/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Chain.Superposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Reduction to bounded functions by `arctan`

For an unbounded `f` the approximate limits are those of the bounded function `arctan ∘ f`,
transported by `tan`. Because `tan (±π/2) = 0` and `sSup`, `sInf` of an empty or unbounded set are
`0`, this holds at every point, including those where `f⁻` or `f⁺` should be `±∞`.

## Main declarations

* `apLiminf_eq_tan`, `apLimsup_eq_tan`: `f^∓ = tan (arctan ∘ f)^∓`.
* `measurable_apLiminf`, `measurable_apLimsup`: `f^∓` are Borel.
* `dslope_comp_tan`: the difference quotients of `ψ ∘ tan` factor.
* `tanTrunc`: the Lipschitz functions `trunc k ∘ tan`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal Pointwise

noncomputable section

set_option linter.unusedSectionVars false

namespace BV

/-! ### Suprema under `arctan` -/

theorem sSup_preimage_arctan {A : Set ℝ} (hA : IsLowerSet A) (hne : A.Nonempty)
    (hb : ∀ s ∈ A, s ≤ Real.pi / 2) (hl : ∀ s, s < -(Real.pi / 2) → s ∈ A) :
    sSup (Real.arctan ⁻¹' A) = Real.tan (sSup A) := by
  have hbdd : BddAbove A := ⟨_, hb⟩
  have hle : sSup A ≤ Real.pi / 2 := csSup_le hne hb
  have hge : -(Real.pi / 2) ≤ sSup A := le_of_forall_lt fun s hs ↦ by
    obtain ⟨r, hr, hr'⟩ := exists_between hs
    exact hr.trans_le (le_csSup hbdd (hl r hr'))
  have hmem : ∀ t : ℝ, Real.arctan t < sSup A → t ∈ Real.arctan ⁻¹' A := fun t ht ↦ by
    obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hne ht
    exact hA hts.le hs
  rcases eq_or_lt_of_le hle with h | hlt
  · have : Real.arctan ⁻¹' A = univ := eq_univ_of_forall fun t ↦
      hmem t (h ▸ Real.arctan_lt_pi_div_two t)
    rw [this, Real.sSup_univ, h, Real.tan_pi_div_two]
  rcases eq_or_lt_of_le hge with h | hgt
  · have : Real.arctan ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun t ht ↦
      absurd (le_csSup hbdd (show Real.arctan t ∈ A from ht))
        (not_le.2 (h ▸ Real.neg_pi_div_two_lt_arctan t))
    rw [this, Real.sSup_empty, ← h, Real.tan_neg, Real.tan_pi_div_two, neg_zero]
  have hat := Real.arctan_tan hgt hlt
  have hlub : IsLUB (Real.arctan ⁻¹' A) (Real.tan (sSup A)) := by
    refine ⟨fun t ht ↦ ?_, fun u hu ↦ le_of_forall_lt fun t ht ↦ ?_⟩
    · rw [← Real.arctan_le_arctan_iff, hat]
      exact le_csSup hbdd ht
    · obtain ⟨r, hr, hr'⟩ := exists_between ht
      refine hr.trans_le (hu (hmem r ?_))
      rwa [← hat, Real.arctan_lt_arctan_iff]
  refine hlub.csSup_eq ⟨Real.tan (sSup A) - 1, hmem _ ?_⟩
  conv_rhs => rw [← hat]
  exact Real.arctan_lt_arctan_iff.2 (by linarith)

theorem sInf_preimage_arctan {A : Set ℝ} (hA : IsUpperSet A) (hne : A.Nonempty)
    (hb : ∀ s ∈ A, -(Real.pi / 2) ≤ s) (hl : ∀ s, Real.pi / 2 < s → s ∈ A) :
    sInf (Real.arctan ⁻¹' A) = Real.tan (sInf A) := by
  have h := sSup_preimage_arctan (A := -A) (fun a b hba ha ↦ hA (neg_le_neg hba) ha)
    hne.neg (fun s hs ↦ by have := hb (-s) hs; linarith) (fun s hs ↦ hl (-s) (by linarith))
  have h1 : -(Real.arctan ⁻¹' A) = Real.arctan ⁻¹' (-A) := by
    ext t
    change Real.arctan (-t) ∈ A ↔ -Real.arctan t ∈ A
    rw [Real.arctan_neg]
  rw [Real.sInf_def, Real.sInf_def, h1, h, Real.tan_neg]

/-! ### Difference quotients -/

/-- Composition with `tan` on `(-π/2, π/2)`; no differentiability of `ψ` is needed. -/
theorem deriv_comp_tan (ψ : ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    deriv (ψ ∘ Real.tan) s = deriv ψ (Real.tan s) * deriv Real.tan s := by
  have hc : Real.cos s ≠ 0 := (Real.cos_pos_of_mem_Ioo hs).ne'
  by_cases h : DifferentiableAt ℝ ψ (Real.tan s)
  · exact deriv_comp s h (Real.differentiableAt_tan.2 hc)
  · rw [deriv_zero_of_not_differentiableAt h, zero_mul]
    refine deriv_zero_of_not_differentiableAt fun h' ↦ h ?_
    have he : ψ = (ψ ∘ Real.tan) ∘ Real.arctan := by
      funext t; simp [Function.comp, Real.tan_arctan]
    rw [he]
    refine DifferentiableAt.comp _ ?_ (Real.differentiable_arctan _)
    rwa [Real.arctan_tan hs.1 hs.2]

/-- The difference quotient only depends on the function near the points. -/
theorem dslope_congr_of_eventuallyEq {ψ χ : ℝ → ℝ} {a b : ℝ} (ha : ψ =ᶠ[𝓝 a] χ)
    (hb : ψ b = χ b) : dslope ψ a b = dslope χ a b := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same, dslope_same, ha.deriv_eq]
  · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field, hb, ha.eq_of_nhds]

/-- **Chain rule for difference quotients** under `tan`. -/
theorem dslope_comp_tan (ψ : ℝ → ℝ) {a b : ℝ} (ha : a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hb : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    dslope (ψ ∘ Real.tan) a b = dslope ψ (Real.tan a) (Real.tan b) * dslope Real.tan a b := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same, dslope_same, dslope_same, deriv_comp_tan ψ ha]
  · have hne' : Real.tan b ≠ Real.tan a := fun h ↦ hne (Real.injOn_tan hb ha h)
    rw [dslope_of_ne _ hne, dslope_of_ne _ hne, dslope_of_ne _ hne', slope_def_field,
      slope_def_field, slope_def_field, Function.comp, Function.comp,
      div_mul_div_cancel₀ (sub_ne_zero.2 hne')]

/-- Difference quotients of monotone functions are nonnegative. -/
theorem dslope_nonneg_of_monotone {ψ : ℝ → ℝ} (h : Monotone ψ) (a b : ℝ) : 0 ≤ dslope ψ a b := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same]; exact h.deriv_nonneg
  · rw [dslope_of_ne _ hne, slope_def_field]
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (h h'.le)) (sub_nonpos.2 h'.le)
    · exact div_nonneg (sub_nonneg.2 (h h'.le)) (sub_nonneg.2 h'.le)

/-! ### Truncations of `tan` -/

theorem measurable_tan : Measurable Real.tan := by
  have : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [this]
  exact Real.measurable_sin.div Real.measurable_cos

/-- `tanTrunc k s = tan (trunc (arctan k) s)`: equal to `trunc k ∘ tan` on `(-π/2, π/2)`, and
Lipschitz on `ℝ`. -/
def tanTrunc (k : ℕ) : ℝ → ℝ := Real.tan ∘ trunc (Real.arctan k)

theorem arctan_natCast_nonneg (k : ℕ) : 0 ≤ Real.arctan k := Real.arctan_nonneg.2 k.cast_nonneg

theorem trunc_arctan_mem (k : ℕ) (s : ℝ) :
    trunc (Real.arctan k) s ∈ Icc (-Real.arctan k) (Real.arctan k) :=
  abs_le.1 (abs_trunc_le (arctan_natCast_nonneg k) s)

theorem trunc_arctan_mem_Ioo (k : ℕ) (s : ℝ) :
    trunc (Real.arctan k) s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨h1, h2⟩ := trunc_arctan_mem k s
  have := Real.arctan_lt_pi_div_two k
  exact ⟨by linarith, by linarith⟩

theorem tanTrunc_mono (k : ℕ) : Monotone (tanTrunc k) := fun _ _ h ↦
  Real.strictMonoOn_tan.monotoneOn (trunc_arctan_mem_Ioo k _) (trunc_arctan_mem_Ioo k _)
    (trunc_mono _ h)

theorem tanTrunc_zero (k : ℕ) : tanTrunc k 0 = 0 := by
  rw [tanTrunc, Function.comp_apply, trunc_zero (arctan_natCast_nonneg k), Real.tan_zero]

theorem trunc_arctan_comm (k : ℕ) (t : ℝ) :
    trunc (Real.arctan k) (Real.arctan t) = Real.arctan (trunc k t) := by
  rw [trunc, trunc, Real.arctan_mono.map_max, Real.arctan_mono.map_min, Real.arctan_neg]

theorem tanTrunc_arctan (k : ℕ) (t : ℝ) : tanTrunc k (Real.arctan t) = trunc k t := by
  rw [tanTrunc, Function.comp_apply, trunc_arctan_comm, Real.tan_arctan]

theorem tanTrunc_eq {k : ℕ} {s : ℝ} (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    tanTrunc k s = trunc k (Real.tan s) := by
  rw [← tanTrunc_arctan, Real.arctan_tan hs.1 hs.2]

theorem tanTrunc_pi_div_two (k : ℕ) : tanTrunc k (Real.pi / 2) = k := by
  have h := Real.arctan_lt_pi_div_two k
  have h0 := arctan_natCast_nonneg k
  rw [tanTrunc, Function.comp_apply, trunc, min_eq_left h.le, max_eq_right (by linarith),
    Real.tan_arctan]

theorem tanTrunc_neg_pi_div_two (k : ℕ) : tanTrunc k (-(Real.pi / 2)) = -k := by
  have h := Real.arctan_lt_pi_div_two k
  have h0 := arctan_natCast_nonneg k
  rw [tanTrunc, Function.comp_apply, trunc, min_eq_right (by linarith), max_eq_left (by linarith),
    Real.tan_neg, Real.tan_arctan]

theorem exists_lipschitzWith_tanTrunc (k : ℕ) : ∃ K : ℝ≥0, LipschitzWith K (tanTrunc k) := by
  set a := Real.arctan k with ha
  have hsub : Icc (-a) a ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun s hs ↦ by
    have := Real.arctan_lt_pi_div_two k
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hd : ∀ s ∈ Icc (-a) a, HasDerivWithinAt Real.tan (1 / Real.cos s ^ 2) (Icc (-a) a) s :=
    fun s hs ↦ (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo (hsub hs)).ne').hasDerivWithinAt
  have hcont : ContinuousOn (fun s : ℝ ↦ 1 / Real.cos s ^ 2) (Icc (-a) a) := by
    have h2 : ContinuousOn (fun s : ℝ ↦ Real.cos s ^ 2) (Icc (-a) a) := by fun_prop
    refine continuousOn_const.div h2 fun s hs ↦ ?_
    have h3 : Real.cos s ^ 2 ≠ 0 := (pow_pos (Real.cos_pos_of_mem_Ioo (hsub hs)) 2).ne'
    exact h3
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C.toNNReal * 1, ?_⟩
  have h := (convex_Icc (-a) a).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := C.toNNReal) hd
    fun s hs ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hC s hs).trans (Real.le_coe_toNNReal C)
  rw [← lipschitzOnWith_univ]
  exact h.comp (lipschitzWith_trunc a).lipschitzOnWith fun s _ ↦ trunc_arctan_mem k s

/-- The difference quotients of `φ ∘ tanTrunc k` on `(-π/2, π/2)`. -/
theorem dslope_comp_tanTrunc (φ : ℝ → ℝ) (k : ℕ) {a b : ℝ}
    (ha : a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hb : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    dslope (φ ∘ tanTrunc k) a b =
      dslope (φ ∘ trunc k) (Real.tan a) (Real.tan b) * dslope Real.tan a b := by
  rw [← dslope_comp_tan _ ha hb]
  refine dslope_congr_of_eventuallyEq ?_ (by simp only [Function.comp, tanTrunc_eq hb])
  filter_upwards [isOpen_Ioo.mem_nhds ha] with s hs
  simp only [Function.comp, tanTrunc_eq hs]

/-- For large `k`, `φ ∘ trunc k` has the difference quotients of `φ`. -/
theorem eventually_dslope_comp_trunc (φ : ℝ → ℝ) (a b : ℝ) :
    ∀ᶠ k : ℕ in atTop, dslope (φ ∘ trunc k) a b = dslope φ a b := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max |a| |b|)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : max |a| |b| < k := hN.trans_le (by exact_mod_cast hk)
  exact dslope_congr_of_eventuallyEq
    ((trunc_eventuallyEq ((le_max_left _ _).trans_lt hk')).fun_comp φ)
    (by rw [Function.comp_apply, trunc_of_abs_le ((le_max_right _ _).trans hk'.le)])

theorem dslope_tan_nonneg {a b : ℝ} (ha : a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hb : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 ≤ dslope Real.tan a b := by
  have h := dslope_comp_tanTrunc id
  obtain ⟨k, hk⟩ := (eventually_dslope_comp_trunc id (Real.tan a) (Real.tan b)).exists
  have h1 := h k ha hb
  have h2 : dslope id (Real.tan a) (Real.tan b) = 1 := by
    rcases eq_or_ne (Real.tan b) (Real.tan a) with h | h
    · rw [h, dslope_same, deriv_id]
    · rw [dslope_of_ne _ h, slope_def_field, id, id, div_self (sub_ne_zero.2 h)]
  rw [hk, h2, one_mul] at h1
  rw [← h1]
  exact dslope_nonneg_of_monotone (tanTrunc_mono k) a b

/-- At a jump reaching `±π/2` the difference quotients of `tanTrunc k` blow up. -/
theorem tendsto_dslope_tanTrunc_atTop {a b : ℝ} (hab : a < b) (ha : -(Real.pi / 2) ≤ a)
    (hb : b ≤ Real.pi / 2) (h : a = -(Real.pi / 2) ∨ b = Real.pi / 2) :
    Tendsto (fun k ↦ dslope (tanTrunc k) a b) atTop atTop := by
  have hd : ∀ k, dslope (tanTrunc k) a b = (tanTrunc k b - tanTrunc k a) / (b - a) := fun k ↦ by
    rw [dslope_of_ne _ hab.ne', slope_def_field]
  simp_rw [hd]
  refine Tendsto.atTop_div_const (sub_pos.2 hab) ?_
  have hpi := Real.pi_div_two_pos
  have hT : ∀ {s : ℝ}, s ∈ Ico 0 (Real.pi / 2) → ∀ k, tanTrunc k s ≤ Real.tan s := fun {s} hs k ↦ by
    have hs' : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hs.1], hs.2⟩
    rw [tanTrunc_eq hs', trunc]
    exact max_le (by linarith [Real.tan_nonneg_of_nonneg_of_le_pi_div_two hs.1 hs.2.le,
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (min_le_right _ _)
  have hTneg : ∀ {s : ℝ}, s ∈ Ico 0 (Real.pi / 2) → ∀ k, -Real.tan s ≤ tanTrunc k (-s) :=
    fun {s} hs k ↦ by
      have hs' : -s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [tanTrunc_eq hs', trunc, Real.tan_neg]
      refine le_max_of_le_right (le_min ?_ le_rfl)
      linarith [Real.tan_nonneg_of_nonneg_of_le_pi_div_two hs.1 hs.2.le,
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rcases h with h | h
  · have hm : max (-b) 0 ∈ Ico 0 (Real.pi / 2) :=
      ⟨le_max_right _ _, max_lt (by linarith) hpi⟩
    refine tendsto_atTop_mono (fun k ↦ ?_)
      (tendsto_atTop_add_const_left _ (-Real.tan (max (-b) 0)) tendsto_natCast_atTop_atTop)
    have h1 := (hTneg hm k).trans (tanTrunc_mono k (neg_le.1 (le_max_left (-b) 0)))
    rw [h, tanTrunc_neg_pi_div_two]
    linarith
  · have hm : max a 0 ∈ Ico 0 (Real.pi / 2) := ⟨le_max_right _ _, max_lt (by linarith) hpi⟩
    refine tendsto_atTop_mono (fun k ↦ ?_)
      (tendsto_atTop_add_const_left _ (-Real.tan (max a 0)) tendsto_natCast_atTop_atTop)
    have h1 := (tanTrunc_mono k (le_max_left a 0)).trans (hT hm k)
    rw [h, tanTrunc_pi_div_two]
    linarith

/-! ### Approximate limits -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

theorem abs_arctan_le (f : E → ℝ) (y : E) : |(Real.arctan ∘ f) y| ≤ Real.pi / 2 :=
  abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

variable [Nontrivial E]

/-- The approximate limits of a function bounded by `M` lie in `[-M, M]`. -/
theorem apLiminf_mem_Icc {f : E → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) (x : E) :
    -M ≤ apLiminf f x ∧ apLiminf f x ≤ apLimsup f x ∧ apLimsup f x ≤ M := by
  obtain ⟨-, hb1⟩ := levelAlpha_bounds (x := x) hM (T := univ) dense_univ
  obtain ⟨-, hb0⟩ := levelBeta_bounds (x := x) hM (T := univ) dense_univ
  refine ⟨le_of_forall_lt fun s hs ↦ ?_, levelAlpha_le_levelBeta (x := x) hM dense_univ,
    csInf_le hb0 ⟨mem_univ _, hasDensity_zero_of_ge hM le_rfl⟩⟩
  obtain ⟨r, hr, hr'⟩ := exists_between hs
  exact hr.trans_le (le_csSup hb1 ⟨mem_univ _, hasDensity_one_of_lt hM hr'⟩)

theorem superlevel_arctan (f : E → ℝ) (t : ℝ) :
    {y | Real.arctan t < (Real.arctan ∘ f) y} = {y | t < f y} := by
  ext y; exact Real.arctan_lt_arctan_iff

/-- **`f⁻ = tan (arctan ∘ f)⁻`**, for every `f` and at every point. -/
theorem apLiminf_eq_tan (f : E → ℝ) (x : E) :
    apLiminf f x = Real.tan (apLiminf (Real.arctan ∘ f) x) := by
  have hM := abs_arctan_le f
  set A : Set ℝ := {s | s ∈ (univ : Set ℝ) ∧ HasDensity 1 {y | s < (Real.arctan ∘ f) y} x} with hA
  obtain ⟨hne, -⟩ := levelAlpha_bounds (x := x) hM (T := univ) dense_univ
  have h := sSup_preimage_arctan (A := A) (fun a b hba ha ↦ ⟨mem_univ _, hd_mono_one hba ha.2⟩)
    hne (fun s hs ↦ ?_) (fun s hs ↦ ⟨mem_univ _, hasDensity_one_of_lt hM hs⟩)
  · rw [apLiminf, levelAlpha, apLiminf, levelAlpha, ← h]
    congr 1
    ext t
    change t ∈ univ ∧ HasDensity 1 _ x ↔ Real.arctan t ∈ univ ∧ HasDensity 1 _ x
    rw [superlevel_arctan]; simp only [mem_univ]
  · by_contra hlt
    exact hd_not_one_zero hs.2 (hasDensity_zero_of_ge hM (not_le.1 hlt).le)

/-- **`f⁺ = tan (arctan ∘ f)⁺`**, for every `f` and at every point. -/
theorem apLimsup_eq_tan (f : E → ℝ) (x : E) :
    apLimsup f x = Real.tan (apLimsup (Real.arctan ∘ f) x) := by
  have hM := abs_arctan_le f
  set A : Set ℝ := {s | s ∈ (univ : Set ℝ) ∧ HasDensity 0 {y | s < (Real.arctan ∘ f) y} x} with hA
  obtain ⟨hne, -⟩ := levelBeta_bounds (x := x) hM (T := univ) dense_univ
  have h := sInf_preimage_arctan (A := A) (fun a b hba ha ↦ ⟨mem_univ _, hd_mono_zero hba ha.2⟩)
    hne (fun s hs ↦ ?_) (fun s hs ↦ ⟨mem_univ _, hasDensity_zero_of_ge hM hs.le⟩)
  · rw [apLimsup, levelBeta, apLimsup, levelBeta, ← h]
    congr 1
    ext t
    change t ∈ univ ∧ HasDensity 0 _ x ↔ Real.arctan t ∈ univ ∧ HasDensity 0 _ x
    rw [superlevel_arctan]; simp only [mem_univ]
  · by_contra hlt
    exact hd_not_one_zero (hasDensity_one_of_lt hM (not_le.1 hlt)) hs.2

/-- `f⁻` is Borel, for every Borel `f`. -/
theorem measurable_apLiminf {f : E → ℝ} (hf : Measurable f) : Measurable (apLiminf f) := by
  rw [show apLiminf f = Real.tan ∘ apLiminf (Real.arctan ∘ f) from funext (apLiminf_eq_tan f)]
  exact measurable_tan.comp
    (measurable_apLiminf_of_bounded (Real.measurable_arctan.comp hf) (abs_arctan_le f))

/-- `f⁺` is Borel, for every Borel `f`. -/
theorem measurable_apLimsup {f : E → ℝ} (hf : Measurable f) : Measurable (apLimsup f) := by
  rw [show apLimsup f = Real.tan ∘ apLimsup (Real.arctan ∘ f) from funext (apLimsup_eq_tan f)]
  exact measurable_tan.comp
    (measurable_apLimsup_of_bounded (Real.measurable_arctan.comp hf) (abs_arctan_le f))

end BV
