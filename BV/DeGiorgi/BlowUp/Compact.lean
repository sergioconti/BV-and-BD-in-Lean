/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Space.CompactnessBV
import BV.DeGiorgi.BlowUp.Limit

/-!
# Blow-up: compactness

For `r_k → 0` the sets `A_{r_k}` have, on every ball `B_R(0)`, perimeter `≤ C R^{n-1}` (upper
density bound plus `variation_dilate_le`), hence by the compactness theorem for `BV` (and a
diagonal argument over `R = 1, 2, …`) a subsequence converges in `L¹_loc(E)` to `1_F`.

## Main declarations

* `exists_blowup_subseq`: a subsequence of `A_{r_k}` converges in `L¹_loc(E)` to `1_F` for a
  measurable `F`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem diag_subseq {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ R (s φ : ℕ → ℕ), StrictMono φ → Q R s → Q R (s ∘ φ))
    (htail : ∀ R (s : ℕ → ℕ) N, Q R (fun k ↦ s (k + N)) → Q R s)
    (hex : ∀ R (s : ℕ → ℕ), StrictMono s → ∃ φ, StrictMono φ ∧ Q R (s ∘ φ)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ R, Q R d := by
  classical
  let step : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun R s ↦
    if h : StrictMono s then s ∘ (hex R s h).choose else s
  let σ : ℕ → ℕ → ℕ := fun R ↦ Nat.rec id (fun R s ↦ step R s) R
  have σS : ∀ R, σ (R + 1) = step R (σ R) := fun R ↦ rfl
  have hmono : ∀ R, StrictMono (σ R) := by
    intro R
    induction R with
    | zero => exact strictMono_id
    | succ R ih =>
      rw [σS, show step R (σ R) = σ R ∘ (hex R (σ R) ih).choose from dite_eq_left ih]
      exact ih.comp (hex R (σ R) ih).choose_spec.1
  have hstep : ∀ R, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ σ (R + 1) = σ R ∘ ψ ∧ Q R (σ (R + 1)) := by
    intro R
    have ih := hmono R
    refine ⟨(hex R (σ R) ih).choose, (hex R (σ R) ih).choose_spec.1, ?_, ?_⟩
    · rw [σS]; exact dite_eq_left ih
    · rw [σS, show step R (σ R) = σ R ∘ (hex R (σ R) ih).choose from dite_eq_left ih]
      exact (hex R (σ R) ih).choose_spec.2
  choose ψ hψ hσψ hQσ using hstep
  have hsub : ∀ R m, R + 1 ≤ m → ∃ τ : ℕ → ℕ, StrictMono τ ∧ σ m = σ (R + 1) ∘ τ := by
    intro R m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m hm ih =>
      obtain ⟨τ, hτ, h⟩ := ih
      refine ⟨τ ∘ ψ m, hτ.comp (hψ m), ?_⟩
      rw [hσψ, h]; rfl
  let d : ℕ → ℕ := fun k ↦ σ k k
  have hd : StrictMono d := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    change σ k k < σ (k + 1) (k + 1)
    rw [hσψ k]
    exact (hmono k) (lt_of_lt_of_le (Nat.lt_succ_self k) (StrictMono.id_le (hψ k) (k + 1)))
  refine ⟨d, hd, fun R ↦ ?_⟩
  have hex2 : ∀ k, ∃ j, d (k + (R + 1)) = σ (R + 1) j := by
    intro k
    obtain ⟨τ, -, h⟩ := hsub R (k + (R + 1)) (by omega)
    exact ⟨τ (k + (R + 1)), by simp only [d]; rw [h]; rfl⟩
  choose ρ hρ using hex2
  have hρm : StrictMono ρ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h1 : d (k + (R + 1)) < d (k + 1 + (R + 1)) :=
      hd (show k + (R + 1) < k + 1 + (R + 1) by omega)
    rw [hρ k, hρ (k + 1)] at h1
    exact (hmono (R + 1)).lt_iff_lt.1 h1
  apply htail R d (R + 1)
  have : (fun k ↦ d (k + (R + 1))) = σ (R + 1) ∘ ρ := funext hρ
  rw [this]
  exact hQ R _ _ hρm (hQσ R)

/-- `y` lies, for a.e. `y ∈ B̄_R(0)`, eventually in or eventually out of the sets `S (s k)`. -/
def AeEventually (S : ℕ → Set E) (R : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ᵐ y : E, y ∈ closedBall (0 : E) R →
    (∀ᶠ k in atTop, y ∈ S (s k)) ∨ (∀ᶠ k in atTop, y ∉ S (s k))

theorem exists_subseq_ae_aux {S : ℕ → Set E} (hS : ∀ k, MeasurableSet (S k)) (R : ℕ) {M : ℝ≥0}
    {K : ℕ} (hb : ∀ k ≥ K, variation (⟨ball (0 : E) ((R : ℝ) + 1), isOpen_ball⟩ : Opens E)
      ((S k).indicator fun _ ↦ (1 : ℝ)) ≤ M)
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ AeEventually S R (s ∘ φ) := by
  set Ω' : Opens E := ⟨ball (0 : E) ((R : ℝ) + 1), isOpen_ball⟩ with hΩ'
  have : IsFiniteMeasure (volume.restrict (Ω' : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let T : ℕ → Set E := fun j ↦ S (s (j + K))
  have hmem : ∀ j, MemLp ((T j).indicator fun _ ↦ (1 : ℝ)) 1 (volume.restrict (Ω' : Set E)) := by
    intro j
    refine memLp_one_iff_integrable.2 ?_
    exact (integrable_const (μ := volume.restrict (Ω' : Set E)) (1 : ℝ)).mono'
      ((measurable_const.indicator (hS _)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by by_cases h : y ∈ T j <;> simp [h])
  have hvar : ∀ j, variation Ω' (⇑((hmem j).toLp _)) ≤ M := by
    intro j
    rw [variation_congr_ae (MemLp.coeFn_toLp (hmem j))]
    exact hb (s (j + K)) (le_trans (Nat.le_add_left K j) (hs.id_le _))
  let u : ℕ → BVSpace Ω' := fun j ↦ BVSpace.mk ((hmem j).toLp _)
    ((hvar j).trans_lt ENNReal.coe_lt_top)
  have hu : ∀ j, ‖u j‖ ≤ (volume (Ω' : Set E)).toReal + M := by
    intro j
    rw [BVSpace.norm_def]
    refine add_le_add ?_ ?_
    · change ‖(hmem j).toLp _‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm
        (measurable_const.indicator (hS _)).aestronglyMeasurable]
      refine ENNReal.toReal_mono measure_ball_lt_top.ne ?_
      calc ∫⁻ y in (Ω' : Set E), ‖(T j).indicator (fun _ ↦ (1 : ℝ)) y‖ₑ
          ≤ ∫⁻ y in (Ω' : Set E), 1 := lintegral_mono fun y ↦ by
            by_cases h : y ∈ T j <;> simp [h]
        _ = volume (Ω' : Set E) := by simp
    · change (variation Ω' ⇑((hmem j).toLp _)).toReal ≤ M
      exact ENNReal.toReal_le_of_le_ofReal M.2 (by simpa using hvar j)
  obtain ⟨φ', g, hφ', -, hconv⟩ := BVSpace.exists_subseq_tendsto u hu
  set K' : Set E := closedBall (0 : E) R with hK'
  have hK'c : IsCompact K' := isCompact_closedBall _ _
  have hK'sub : K' ⊆ (Ω' : Set E) := closedBall_subset_ball (by linarith)
  have hconv' := hconv K' hK'c hK'sub
  -- translate to the indicators
  have hae : ∀ j, ∀ᵐ y ∂(volume.restrict K'),
      BVSpace.toLp (u j) y = (T j).indicator (fun _ ↦ (1 : ℝ)) y := fun j ↦
    ae_restrict_of_ae_restrict_of_subset hK'sub (MemLp.coeFn_toLp (hmem j))
  set gg : E → ℝ := ⇑(BVSpace.toLp g) with hgg
  have hgi : Integrable gg (volume.restrict K') :=
    (L1.integrable_coeFn (BVSpace.toLp g)).mono_measure (Measure.restrict_mono hK'sub le_rfl)
  have hind : ∀ j, Integrable ((T j).indicator fun _ ↦ (1 : ℝ)) (volume.restrict K') := fun j ↦
    ((hmem j).integrable le_rfl).mono_measure (Measure.restrict_mono hK'sub le_rfl)
  have hL1 : Tendsto (fun k ↦ eLpNorm ((fun y ↦ (T (φ' k)).indicator (fun _ ↦ (1 : ℝ)) y) - gg) 1
      (volume.restrict K')) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k ↦ ENNReal.ofReal (∫ x in K',
        |BVSpace.toLp (u (φ' k)) x - gg x|)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hconv'
    refine h2.congr fun k ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm ((hind _).sub hgi).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm
      ((hind _).sub hgi)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae (φ' k)] with y hy
    simp [Real.norm_eq_abs, hy]
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (μ := volume.restrict K')
    (f := fun k y ↦ (T (φ' k)).indicator (fun _ ↦ (1 : ℝ)) y) (g := gg) one_ne_zero hL1
  obtain ⟨ns, hns, hns'⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨fun k ↦ φ' (ns k) + K, fun a b hab ↦ ?_, ?_⟩
  · exact Nat.add_lt_add_right (hφ' (hns hab)) K
  · have h3 := (ae_restrict_iff' (isCompact_closedBall (0 : E) (R : ℝ)).measurableSet).1 hns'
    filter_upwards [h3] with y hy hyK
    have hlim := hy hyK
    by_cases hL : (1 / 2 : ℝ) < gg y
    · left
      filter_upwards [hlim.eventually (lt_mem_nhds hL)] with k hk
      by_contra hnot
      have : (T (φ' (ns k))).indicator (fun _ ↦ (1 : ℝ)) y = 0 := indicator_of_notMem hnot _
      simp only [this] at hk
      linarith
    · right
      have hL1' : gg y < 1 := by linarith [not_lt.1 hL]
      filter_upwards [hlim.eventually (gt_mem_nhds hL1')] with k hk hmem'
      have : (T (φ' (ns k))).indicator (fun _ ↦ (1 : ℝ)) y = 1 := indicator_of_mem hmem' _
      simp only [this] at hk
      linarith

theorem exists_subseq_ae_eventually {S : ℕ → Set E} (hS : ∀ k, MeasurableSet (S k))
    (hbd : ∀ R : ℕ, ∃ (M : ℝ≥0) (K : ℕ), ∀ k ≥ K,
      variation (⟨ball (0 : E) ((R : ℝ) + 1), isOpen_ball⟩ : Opens E)
        ((S k).indicator fun _ ↦ (1 : ℝ)) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ R, AeEventually S R φ := by
  refine diag_subseq (Q := AeEventually S) ?_ ?_ ?_
  · intro R s φ hφ h
    unfold AeEventually at h ⊢
    filter_upwards [h] with y hy hyK
    rcases hy hyK with h1 | h1
    · exact Or.inl (hφ.tendsto_atTop.eventually h1)
    · exact Or.inr (hφ.tendsto_atTop.eventually h1)
  · intro R s N h
    unfold AeEventually at h ⊢
    filter_upwards [h] with y hy hyK
    have shift : ∀ P : ℕ → Prop, (∀ᶠ k in atTop, P (k + N)) → ∀ᶠ k in atTop, P k := by
      intro P h1
      obtain ⟨a, ha⟩ := eventually_atTop.1 h1
      refine eventually_atTop.2 ⟨a + N, fun b hb ↦ ?_⟩
      have := ha (b - N) (by omega)
      rwa [Nat.sub_add_cancel (by omega : N ≤ b)] at this
    rcases hy hyK with h1 | h1
    · exact Or.inl (shift (fun k ↦ y ∈ S (s k)) h1)
    · exact Or.inr (shift (fun k ↦ y ∉ S (s k)) h1)
  · intro R s hs
    obtain ⟨M, K, hb⟩ := hbd R
    exact exists_subseq_ae_aux hS R hb s hs

theorem blowup_alg (C : ℝ≥0) {a b : ℝ} (ha : 0 < a) (m : ℕ) :
    ENNReal.ofReal ((a ^ m)⁻¹) * ((C : ℝ≥0∞) * ENNReal.ofReal (a * b) ^ m) =
      C * ENNReal.ofReal b ^ m := by
  have h0 : ENNReal.ofReal (a ^ m) ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le, ha]
  have h1 : ENNReal.ofReal (a ^ m) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_inv_of_pos (pow_pos ha m), ENNReal.ofReal_mul ha.le, mul_pow,
    ← ENNReal.ofReal_pow ha.le]
  calc (ENNReal.ofReal (a ^ m))⁻¹ * (C * (ENNReal.ofReal (a ^ m) * ENNReal.ofReal b ^ m))
      = ((ENNReal.ofReal (a ^ m))⁻¹ * ENNReal.ofReal (a ^ m)) * (C * ENNReal.ofReal b ^ m) := by
        ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 h1, one_mul]

theorem exists_blowup_subseq {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) [Nontrivial E]
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Set E, MeasurableSet F ∧ ∀ R : ℝ,
      Tendsto (fun k ↦ ∫⁻ y in ball (0 : E) R,
        ‖(blowupSet A x (r (φ k))).indicator (fun _ ↦ (1 : ℝ)) y -
          F.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ)
        atTop (𝓝 0) := by
  set S : ℕ → Set E := fun k ↦ blowupSet A x (r k) with hSdef
  have hSm : ∀ k, MeasurableSet (S k) := fun k ↦
    (by fun_prop : Measurable fun y : E ↦ x + r k • y) hA
  have hind : ∀ k, (S k).indicator (fun _ ↦ (1 : ℝ)) =
      fun y ↦ (A.indicator fun _ ↦ (1 : ℝ)) (x + r k • y) := by
    intro k; ext y
    by_cases h : x + r k • y ∈ A <;> simp [S, blowupSet, h]
  obtain ⟨C, r₀, hr₀, hC⟩ := reducedBoundary_perimeter_upper hA hf hx
  obtain ⟨ρ₀, hρ₀, hρ₀Ω⟩ := exists_closedBall_subset_opens hx.1
  have hbd : ∀ R : ℕ, ∃ (M : ℝ≥0) (K : ℕ), ∀ k ≥ K,
      variation (⟨ball (0 : E) ((R : ℝ) + 1), isOpen_ball⟩ : Opens E)
        ((S k).indicator fun _ ↦ (1 : ℝ)) ≤ M := by
    intro R
    have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hρ : 0 < min r₀ ρ₀ := lt_min hr₀ hρ₀
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (hr0.eventually (gt_mem_nhds (div_pos hρ hR1)))
    refine ⟨C * ((R : ℝ≥0) + 1) ^ (Module.finrank ℝ E - 1), K, fun k hk ↦ ?_⟩
    have hrk := hK k hk
    rw [lt_div_iff₀ hR1] at hrk
    have h1 : r k * ((R : ℝ) + 1) < r₀ := hrk.trans_le (min_le_left _ _)
    have h2 : r k * ((R : ℝ) + 1) < ρ₀ := hrk.trans_le (min_le_right _ _)
    have hball : ball x (r k * ((R : ℝ) + 1)) ⊆ (Ω : Set E) :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall h2.le).trans hρ₀Ω)
    rw [hind k]
    refine (variation_dilate_le _ x (hr k) hR1).trans ?_
    have h3 := hC (r k * ((R : ℝ) + 1)) (mul_pos (hr k) hR1) h1
    rw [varMeasure_ball_eq_perimeter hf hball] at h3
    calc _ ≤ ENNReal.ofReal ((r k ^ (Module.finrank ℝ E - 1))⁻¹) *
          ((C : ℝ≥0∞) * ENNReal.ofReal (r k * ((R : ℝ) + 1)) ^ (Module.finrank ℝ E - 1)) := by
          gcongr
          exact h3
      _ = _ := by
          rw [blowup_alg C (hr k)]
          rw [ENNReal.ofReal_add (by positivity) zero_le_one]
          simp
  obtain ⟨φ, hφ, hAE⟩ := exists_subseq_ae_eventually hSm hbd
  set F : Set E := {y | ∀ᶠ k in atTop, y ∈ S (φ k)} with hF
  have hFm : MeasurableSet F := by
    have : F = ⋃ N, ⋂ k, ⋂ (_ : N ≤ k), S (φ k) := by
      ext y; simp [F, eventually_atTop]
    rw [this]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.iInter fun _ ↦ hSm _
  refine ⟨φ, hφ, F, hFm, fun R ↦ ?_⟩
  have hRN : ball (0 : E) R ⊆ closedBall (0 : E) (⌈R⌉₊ : ℕ) := fun y hy ↦ by
    rw [mem_closedBall_zero_iff]
    exact (mem_ball_zero_iff.1 hy).le.trans (Nat.le_ceil R)
  have hae := hAE ⌈R⌉₊
  unfold AeEventually at hae
  have hind' : ∀ k, (blowupSet A x (r (φ k))).indicator (fun _ ↦ (1 : ℝ)) =
      (S (φ k)).indicator (fun _ ↦ (1 : ℝ)) := fun k ↦ rfl
  simp only [hind']
  have := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (ball (0 : E) R))
    (F := fun k y ↦ ‖(S (φ k)).indicator (fun _ ↦ (1 : ℝ)) y - F.indicator (fun _ ↦ (1 : ℝ)) y‖ₑ)
    (f := fun _ ↦ 0) (fun _ ↦ 1)
    (fun k ↦ (((measurable_const.indicator (hSm _)).sub
      (measurable_const.indicator hFm)).eNorm))
    (fun k ↦ ae_of_all _ fun y ↦ ?_) (by simp [measure_ball_lt_top.ne]) ?_
  · simpa using this
  · by_cases h1 : y ∈ S (φ k) <;> by_cases h2 : y ∈ F <;> simp [h1, h2]
  · refine (ae_restrict_iff' measurableSet_ball).2 (hae.mono fun y hy hyb ↦ ?_)
    rcases hy (hRN hyb) with h1 | h1
    · have hyF : y ∈ F := h1
      refine tendsto_const_nhds.congr' (h1.mono fun k hk ↦ ?_)
      simp [hk, hyF]
    · have hyF : y ∉ F := fun h2 ↦ by
        obtain ⟨k, hk1, hk2⟩ := (h2.and h1).exists
        exact hk2 hk1
      refine tendsto_const_nhds.congr' (h1.mono fun k hk ↦ ?_)
      simp [hk, hyF]

end BV
