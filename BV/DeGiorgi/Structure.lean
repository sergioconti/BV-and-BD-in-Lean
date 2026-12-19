/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Structure.PieceMeasure
import BV.DeGiorgi.Rectifiability
import BV.DeGiorgi.Structure.ThetaExplicit

/-!
# De Giorgi's structure theorem: `|D1_A| = (Θ/2^k) μH[k]⌞∂*A`

With the explicit constant (`varPush_eq_normalizedHausdorff`): for `k = n - 1`, `ω_k` the volume of
the unit ball of `ℝ^k` and `κ = volumeScale E` the volume of an orthonormal parallelepiped
(`κ = 1` for the standard Lebesgue measure), `|D1_A| = κ · (ω_k / 2^k) μH[k] ⌞ ∂*A`, i.e.
`|D1_A| = κ · 𝓗^k ⌞ ∂*A` for the normalized Hausdorff measure `𝓗^k = (ω_k/2^k) μH[k]`.

## Main declarations

* `varPush_eq_hausdorff`: `r^{-k}|D1_A|(B_r(x)) → Θ` on `∂*A` and `|D1_A| = (Θ/2^k) μH[k]⌞∂*A`.
* `varPush_eq_normalizedHausdorff`: the same with the explicit constant.
* `hausdorff_null_of_varPush_null`: subsets of `∂*A` that are `|D1_A|`-null are `μH[k]`-null.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

section Helpers

/-- A bounded cone piece has finite `μH[k]`-measure. -/
theorem hausdorff_ne_top_of_cone {ν₀ : E →L[ℝ] ℝ} (hν : ‖ν₀‖ = 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) {T : Set E} (hTb : Bornology.IsBounded T) (hcone : ConeProp ν₀ θ T) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] T ≠ ∞ := by
  set k := Module.finrank ℝ E - 1 with hk
  have hXfin := hyperHaar_hyperProj_image_lt_top hν hTb
  have hkV : Module.finrank ℝ (hyper ν₀) = k := finrank_hyper ν₀ hν
  have hnorm : μH[(k : ℝ)] (hyperProj ν₀ '' T) =
      2 ^ k * (hyperHaar ν₀ (ball 0 1))⁻¹ * hyperHaar ν₀ (hyperProj ν₀ '' T) := by
    have := hausdorffMeasure_apply_eq (hyperHaar ν₀) (hyperProj ν₀ '' T)
    rwa [hkV] at this
  obtain ⟨-, hb2⟩ := hausdorff_piece_bounds hν hθ0 hθ hcone
  refine ne_top_of_le_ne_top ?_ hb2
  rw [hnorm]
  have hM0 : (hyperHaar ν₀ (ball 0 1))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (hyperHaar_ball_pos ν₀).ne'
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hM0)
      hXfin.ne)

/-- Summing the piece bounds over a measurable partition of a cone cover. -/
theorem sum_piece_bounds (μ : Measure E) [IsFiniteMeasure μ] {Θ : ℝ} (hΘ : 0 < Θ) {Sb : Set E}
    (hSb : MeasurableSet Sb)
    (hd : ∀ x ∈ Sb, Tendsto (fun r : ℝ ↦ (r ^ (Module.finrank ℝ E - 1))⁻¹ * (μ (ball x r)).toReal)
      (𝓝[>] 0) (𝓝 Θ))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ν : ℕ → E →L[ℝ] ℝ) (T : ℕ → Set E)
    (hν : ∀ i, ‖ν i‖ = 1) (hTc : ∀ i, IsCompact (T i)) (hcover : Sb ⊆ ⋃ i, T i)
    (hcone : ∀ i, ConeProp (ν i) θ (T i)) {U : Set E} (hU : MeasurableSet U) :
    ENNReal.ofReal (Real.sqrt (1 - θ ^ 2)) ^ (Module.finrank ℝ E - 1) *
        (ENNReal.ofReal Θ / 2 ^ (Module.finrank ℝ E - 1) *
          μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (U ∩ Sb)) ≤ μ (U ∩ Sb) ∧
      μ (U ∩ Sb) ≤ ENNReal.ofReal (Real.sqrt (1 - θ ^ 2))⁻¹ ^ (Module.finrank ℝ E - 1) *
        (ENNReal.ofReal Θ / 2 ^ (Module.finrank ℝ E - 1) *
          μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (U ∩ Sb)) := by
  set k := Module.finrank ℝ E - 1 with hk
  have hTm : ∀ i, MeasurableSet (T i) := fun i ↦ (hTc i).isClosed.measurableSet
  set P : ℕ → Set E := fun i ↦ U ∩ Sb ∩ disjointed T i with hP
  have hPm : ∀ i, MeasurableSet (P i) := fun i ↦
    (hU.inter hSb).inter (MeasurableSet.disjointed hTm i)
  have hPd : Pairwise (Function.onFun Disjoint P) := fun i j hij ↦
    ((disjoint_disjointed T) hij).mono inter_subset_right inter_subset_right
  have hPU : (⋃ i, P i) = U ∩ Sb := by
    ext x
    simp only [hP, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨i, h1, -⟩; exact h1
    · intro hx
      have : x ∈ ⋃ i, disjointed T i := by
        rw [iUnion_disjointed]; exact hcover hx.2
      obtain ⟨i, hi⟩ := mem_iUnion.1 this
      exact ⟨i, hx, hi⟩
  have hPT : ∀ i, P i ⊆ T i := fun i x hx ↦ disjointed_subset T i hx.2
  have hpiece := fun i ↦ piece_measure_bounds_borel (hν i) hθ0.le hθ1 μ hΘ (hPm i)
    ((hTc i).isBounded.subset (hPT i))
    (fun x hx y hy ↦ hcone i x (hPT i hx) y (hPT i hy))
    (fun x hx ↦ hd x hx.1.2)
  have h1 : μ (U ∩ Sb) = ∑' i, μ (P i) := by rw [← hPU, measure_iUnion hPd hPm]
  have h2 : μH[(k : ℝ)] (U ∩ Sb) = ∑' i, μH[(k : ℝ)] (P i) := by
    rw [← hPU, measure_iUnion hPd hPm]
  constructor
  · rw [h1, h2, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i ↦ (hpiece i).1
  · rw [h1, h2, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i ↦ (hpiece i).2

theorem eq_of_bounds {X Y : ℝ≥0∞} {c c' : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 1))
    (hc' : Tendsto c' atTop (𝓝 1)) (h1 : ∀ j, c j * X ≤ Y) (h2 : ∀ j, Y ≤ c' j * X) :
    Y = X := by
  refine le_antisymm ?_ ?_
  · have := ENNReal.Tendsto.mul_const hc' (Or.inl one_ne_zero) (b := X)
    rw [one_mul] at this
    exact ge_of_tendsto' this h2
  · have := ENNReal.Tendsto.mul_const hc (Or.inl one_ne_zero) (b := X)
    rw [one_mul] at this
    exact le_of_tendsto' this h1

theorem tendsto_sqrt_factors (k : ℕ) :
    Tendsto (fun j : ℕ ↦ ENNReal.ofReal (Real.sqrt (1 - (1 / ((j : ℝ) + 2)) ^ 2)) ^ k) atTop
      (𝓝 1) ∧
    Tendsto (fun j : ℕ ↦ ENNReal.ofReal (Real.sqrt (1 - (1 / ((j : ℝ) + 2)) ^ 2))⁻¹ ^ k) atTop
      (𝓝 1) := by
  have hθ : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun j : ℕ ↦ Real.sqrt (1 - (1 / ((j : ℝ) + 2)) ^ 2)) atTop (𝓝 1) := by
    have := ((hθ.pow 2).const_sub 1).sqrt
    simpa using this
  have hs' : Tendsto (fun j : ℕ ↦ (Real.sqrt (1 - (1 / ((j : ℝ) + 2)) ^ 2))⁻¹) atTop (𝓝 1) := by
    simpa using hs.inv₀ one_ne_zero
  constructor
  · have h := ENNReal.tendsto_ofReal hs
    rw [ENNReal.ofReal_one] at h
    have := ((ENNReal.continuous_pow k).tendsto 1).comp h
    simpa [Function.comp_def] using this
  · have h := ENNReal.tendsto_ofReal hs'
    rw [ENNReal.ofReal_one] at h
    have := ((ENNReal.continuous_pow k).tendsto 1).comp h
    simpa [Function.comp_def] using this

/-- Measure comparison on a measurable subset of the reduced boundary where the density is `Θ`. -/
theorem varPush_inter_eq {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {Θ : ℝ} (hΘ : 0 < Θ)
    {Sb : Set E} (hSb : MeasurableSet Sb)
    (hSbS : Sb ⊆ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hd : ∀ x ∈ Sb, Tendsto (fun r : ℝ ↦ (r ^ (Module.finrank ℝ E - 1))⁻¹ *
      (varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal) (𝓝[>] 0) (𝓝 Θ))
    {U : Set E} (hU : MeasurableSet U) :
    varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) (U ∩ Sb) =
      ENNReal.ofReal Θ / 2 ^ (Module.finrank ℝ E - 1) *
        μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (U ∩ Sb) := by
  set k := Module.finrank ℝ E - 1 with hk
  have hbd : ∀ j : ℕ, ∃ (ν : ℕ → E →L[ℝ] ℝ) (T : ℕ → Set E), (∀ i, ‖ν i‖ = 1) ∧
      (∀ i, IsCompact (T i)) ∧ Sb ⊆ ⋃ i, T i ∧ ∀ i, ConeProp (ν i) (1 / ((j : ℝ) + 2)) (T i) := by
    intro j
    have h0 : 0 < 1 / ((j : ℝ) + 2) := by positivity
    have h1 : 1 / ((j : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    obtain ⟨ν, T, h2, h3, h4, h5⟩ := exists_countable_cone_cover hA hf hp h0 h1
    exact ⟨ν, T, h2, h3, hSbS.trans h4, h5⟩
  choose ν T hν hTc hcov hcone using hbd
  have hb := fun j : ℕ ↦ sum_piece_bounds (varPush Ω (A.indicator fun _ ↦ (1 : ℝ))) hΘ hSb hd
    (θ := 1 / ((j : ℝ) + 2)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    (ν j) (T j) (hν j) (hTc j) (hcov j) (hcone j) hU
  obtain ⟨hc, hc'⟩ := tendsto_sqrt_factors k
  exact eq_of_bounds hc hc' (fun j ↦ (hb j).1) (fun j ↦ (hb j).2)

/-- Points of the reduced boundary in a `|Df|`-null set form an `μH[k]`-null set. -/
theorem hausdorff_null_of_varPush_null {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {Θ : ℝ} (hΘ : 0 < Θ)
    (hd : ∀ x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)),
      Tendsto (fun r : ℝ ↦ (r ^ (Module.finrank ℝ E - 1))⁻¹ *
        (varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal) (𝓝[>] 0) (𝓝 Θ))
    {N : Set E} (hN : varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) N = 0) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) ∩ N)
      = 0 := by
  set k := Module.finrank ℝ E - 1 with hk
  set μ := varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) with hμ
  set S := reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) with hS
  obtain ⟨ν, T, hν, hTc, hcov, hcone⟩ := exists_countable_cone_cover hA hf hp
    (θ := 1 / 2) (by norm_num) (by norm_num)
  set W := ⋃ i, T i with hW
  have hWm : MeasurableSet W := MeasurableSet.iUnion fun i ↦ (hTc i).isClosed.measurableSet
  have hfin : ∀ i, μH[(k : ℝ)] (T i) ≠ ∞ := fun i ↦
    hausdorff_ne_top_of_cone (hν i) (by norm_num) (by norm_num) (hTc i).isBounded (hcone i)
  have hσW : SigmaFinite (μH[(k : ℝ)].restrict W) := by
    refine Measure.sigmaFinite_of_countable (S := insert Wᶜ (range T)) ?_ ?_ ?_
    · exact (countable_range T).insert _
    · intro s hs
      rcases hs with rfl | ⟨i, rfl⟩
      · rw [Measure.restrict_apply hWm.compl]; simp
      · rw [Measure.restrict_apply (hTc i).isClosed.measurableSet]
        exact lt_of_le_of_lt (measure_mono inter_subset_left) (hfin i |> lt_top_iff_ne_top.2)
    · ext x
      simp only [mem_sUnion, mem_insert_iff, mem_range, mem_univ, iff_true]
      by_cases hx : x ∈ W
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact ⟨T i, Or.inr ⟨i, rfl⟩, hi⟩
      · exact ⟨Wᶜ, Or.inl rfl, hx⟩
  have := hσW
  have hσ : SigmaFinite (μH[(k : ℝ)].restrict (S ∩ N)) :=
    Measure.sigmaFinite_of_le (μH[(k : ℝ)].restrict W)
      (Measure.restrict_mono (inter_subset_left.trans hcov) le_rfl)
  set t : ℝ≥0∞ := ENNReal.ofReal (Θ / 2 ^ (k + 1)) with ht
  have ht0 : t ≠ 0 := by
    rw [ht]; simpa using (show 0 < Θ / 2 ^ (k + 1) by positivity)
  have hdens : ∀ x ∈ S ∩ N, ∃ᶠ r in 𝓝[>] (0 : ℝ),
      t * ENNReal.ofReal (2 * r) ^ k ≤ μ (closedBall x r) := by
    intro x hx
    have h1 := (hd x hx.1).eventually (Ioi_mem_nhds (show Θ / 2 < Θ by linarith))
    refine (h1.and self_mem_nhdsWithin).frequently.mono fun r hr ↦ ?_
    obtain ⟨hr1, hr2⟩ := hr
    have hr0 : 0 < r := hr2
    have h2 : Θ / 2 * r ^ k ≤ (μ (ball x r)).toReal := by
      have h : Θ / 2 < (r ^ k)⁻¹ * (μ (ball x r)).toReal := hr1
      rw [inv_mul_eq_div, lt_div_iff₀ (pow_pos hr0 k)] at h
      exact h.le
    have h3 : t * ENNReal.ofReal (2 * r) ^ k = ENNReal.ofReal (Θ / 2 * r ^ k) := by
      rw [ht, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow, pow_succ]
      field_simp
    rw [h3]
    calc ENNReal.ofReal (Θ / 2 * r ^ k) ≤ ENNReal.ofReal (μ (ball x r)).toReal :=
          ENNReal.ofReal_le_ofReal h2
      _ = μ (ball x r) := ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ ≤ μ (closedBall x r) := measure_mono ball_subset_closedBall
  have := HausdorffDensity.hausdorffMeasure_mul_le_of_density μ k (S ∩ N) hσ t
    ENNReal.ofReal_ne_top hdens
  have h0 : μ (S ∩ N) = 0 := measure_mono_null inter_subset_right hN
  rw [h0, le_zero_iff] at this
  exact (mul_eq_zero.1 this).resolve_left ht0

end Helpers

/-- **De Giorgi's structure theorem (measure form).** With `k = n - 1`, the variation measure of a
set of finite perimeter is `(Θ/2^k) μH[k]` restricted to the reduced boundary, for a universal
constant `Θ > 0` (the density of the half-space; `Θ = ω_k` for the standard normalization). -/
theorem varPush_eq_hausdorff {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    ∃ Θ : ℝ, 0 < Θ ∧
      (∀ x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)),
        Tendsto (fun r : ℝ ↦ (r ^ (Module.finrank ℝ E - 1))⁻¹ *
          (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal) (𝓝[>] 0) (𝓝 Θ)) ∧
      ∀ T : Set E, MeasurableSet T →
        varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) T =
          ENNReal.ofReal Θ / 2 ^ (Module.finrank ℝ E - 1) *
            μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
              (T ∩ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) := by
  set f := A.indicator fun _ ↦ (1 : ℝ) with hfdef
  set μ := varPush Ω f with hμ
  set S := reducedBoundary Ω f with hS
  set k := Module.finrank ℝ E - 1 with hk
  have hae := hf.ae_mem_reducedBoundary_varPush
  have hnull : μ {y | ¬ (y ∈ S ∧ reducedNormal Ω f y = polarExt Ω f y)} = 0 := ae_iff.1 hae
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hex : ∀ x ∈ S, ∃ e, reducedNormal Ω f x e = 1 := fun x hx ↦
      exists_apply_eq_one_of_ne_zero _ (by
        intro h; have := norm_reducedNormal hx; rw [h, norm_zero] at this
        exact zero_ne_one this)
    obtain ⟨e₀, he₀⟩ := hex x₀ hx₀
    set Θ := halfSpaceDensity (reducedNormal Ω f x₀) e₀ with hΘdef
    have hΘ : 0 < Θ := (tendsto_varMeasure_ball_div hA hf hx₀ hp he₀).1
    have hdVar : ∀ x ∈ S, Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹ * (varMeasure Ω f (ball x r)).toReal)
        (𝓝[>] 0) (𝓝 Θ) := by
      intro x hx
      obtain ⟨e, he⟩ := hex x hx
      have h := (tendsto_varMeasure_ball_div hA hf hx hp he).2
      rwa [halfSpaceDensity_congr (norm_reducedNormal hx) (norm_reducedNormal hx₀) he he₀] at h
    have hdPush : ∀ x ∈ S, Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹ * (μ (ball x r)).toReal)
        (𝓝[>] 0) (𝓝 Θ) := by
      intro x hx
      refine (hdVar x hx).congr fun r ↦ ?_
      rw [varMeasure_eq_varPush f isOpen_ball.measurableSet]
    refine ⟨Θ, hΘ, hdVar, fun T hT ↦ ?_⟩
    set N := toMeasurable μ {y | ¬ (y ∈ S ∧ reducedNormal Ω f y = polarExt Ω f y)} with hN
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact hnull
    have hS' : Nᶜ ⊆ S := by
      intro y hy
      by_contra hyS
      exact hy (subset_toMeasurable μ _ (fun h ↦ hyS h.1))
    have hμT : μ T = μ (T ∩ Nᶜ) := by
      rw [← measure_inter_add_sdiff T hNm.compl]
      have : μ (T \ Nᶜ) = 0 :=
        measure_mono_null (fun x hx ↦ not_not.1 hx.2) hN0
      rw [this, add_zero]
    have hmain := varPush_inter_eq hA hf hp hΘ hNm.compl hS' (fun x hx ↦ hdPush x (hS' hx)) hT
    have hHnull := hausdorff_null_of_varPush_null hA hf hp hΘ hdPush hN0
    have hH : μH[(k : ℝ)] (T ∩ S) = μH[(k : ℝ)] (T ∩ Nᶜ) := by
      refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ hS'))
      calc μH[(k : ℝ)] (T ∩ S) ≤ μH[(k : ℝ)] ((T ∩ Nᶜ) ∪ (S ∩ N)) := by
            refine measure_mono fun x hx ↦ ?_
            by_cases hxN : x ∈ N
            · exact Or.inr ⟨hx.2, hxN⟩
            · exact Or.inl ⟨hx.1, hxN⟩
        _ ≤ μH[(k : ℝ)] (T ∩ Nᶜ) + μH[(k : ℝ)] (S ∩ N) := measure_union_le _ _
        _ = μH[(k : ℝ)] (T ∩ Nᶜ) := by rw [hHnull, add_zero]
    rw [hμT, hmain, hH]
  · have hS0 : S = ∅ := not_nonempty_iff_eq_empty.1 hne
    refine ⟨1, one_pos, fun x hx ↦ absurd hx (by simp [hS0]), fun T hT ↦ ?_⟩
    have huniv : {y | ¬ (y ∈ S ∧ reducedNormal Ω f y = polarExt Ω f y)} = univ := by
      ext y; simp [hS0]
    rw [huniv] at hnull
    have : μ T = 0 := measure_mono_null (subset_univ _) hnull
    rw [this, hS0]
    simp

/-! ### The explicit constant -/

theorem varPush_eq_normalizedHausdorff {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) (T : Set E)
    (hT : MeasurableSet T) :
    varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) T =
      ENNReal.ofReal (volumeScale E) *
        (ENNReal.ofReal
            (volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1)).toReal /
          2 ^ (Module.finrank ℝ E - 1) *
        μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
          (T ∩ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  obtain ⟨Θ, hΘ, hdens, hmeas⟩ := varPush_eq_hausdorff hA hf hp
  have hΘ' : Θ = thetaConst E ∨ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) = ∅ := by
    by_cases hS : (reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))).Nonempty
    · left
      obtain ⟨x, hx⟩ := hS
      obtain ⟨e, he⟩ := exists_apply_eq_one_of_ne_zero
        (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) (by
          intro h; have := norm_reducedNormal hx; rw [h, norm_zero] at this; exact zero_ne_one this)
      obtain ⟨-, h2⟩ := tendsto_varMeasure_ball_div hA hf hx hp he
      rw [tendsto_nhds_unique (hdens x hx) h2]
      exact halfSpaceDensity_eq_thetaConst (norm_reducedNormal hx) he
    · right; exact not_nonempty_iff_eq_empty.1 hS
  rw [hmeas T hT]
  rcases hΘ' with h | h
  · rw [h, thetaConst_eq, ENNReal.ofReal_mul (by unfold volumeScale; positivity)]
    simp only [div_eq_mul_inv]; ring
  · simp [h]

end BV
