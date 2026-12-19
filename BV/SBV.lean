/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.SBV.Jump

/-!
# Ambrosio's closure and compactness theorems in `SBV`

Let `Ω` have finite measure, `q > 1`, and let `f k ∈ SBV(Ω)` with
`|f k| ≤ M`, `∫_Ω |∇f k|^q ≤ C`, `ℋ^{n-1}(S_{f k}) ≤ C`.
* **Closure** (`IsSBV.of_tendsto`): if `f k → g` in `L¹_loc(Ω)`, then `g ∈ SBV(Ω)` and
  `ℋ^{n-1}(S_g) ≤ liminf ℋ^{n-1}(S_{f k})`.
* **Compactness** (`exists_subseq_tendsto_isSBV`): a subsequence converges in `L¹_loc(Ω)` to such a
  `g`.

`S_f` is the approximate discontinuity set (`approxDiscSetIn`); it differs from the jump set by an
`ℋ^{n-1}`-null set (`MemBV.hausdorff_approxDiscSet_diff_jumpSet`). `ℋ^{n-1} = μH[n-1]` is not
normalized. The proof follows the idea of Alberti and Mantegazza: no weak convergence of the
gradients is needed, only the basic estimate `BV.variation_comp_le` for `φ ∘ f k`.

## Main declarations

* `IsSBV.of_tendsto`, `exists_subseq_tendsto_isSBV`.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

variable {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
  (hΩ : volume (Ω : Set E) ≠ ∞) {q : ℝ} (hq : 1 < q) {M : ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
  {f : ℕ → E → ℝ} (hfm : ∀ k, Measurable (f k)) (hS : ∀ k, IsSBV Ω (f k)) (hM : ∀ k x, |f k x| ≤ M)
  (hgrad : ∀ k, ∫⁻ x in (Ω : Set E), ‖derivDensityExt Ω (f k) x‖ₑ ^ q ≤ C)
  (hjump : ∀ k, μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' approxDiscSetIn Ω (f k)) ≤ C)
include hp hΩ hq hC hfm hS hM hgrad hjump

/-- **Ambrosio's closure theorem.** -/
theorem IsSBV.of_tendsto {g : E → ℝ} (hgm : Measurable g)
    (hlim : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun k ↦ ∫⁻ x in K, ‖f k x - g x‖ₑ) atTop (𝓝 0)) :
    IsSBV Ω g ∧ μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' approxDiscSetIn Ω g) ≤
      liminf (fun k ↦ μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
        (Subtype.val '' approxDiscSetIn Ω (f k))) atTop :=
  ⟨isSBV_of_tendsto hp hΩ hq hC hfm hgm hS hM hgrad hjump hlim,
    hausdorffMeasure_approxDiscSet_le_liminf hp hΩ hq hC hfm hgm hS hM hgrad hjump hlim⟩

/-- **Ambrosio's compactness theorem.** -/
theorem exists_subseq_tendsto_isSBV :
    ∃ (φ : ℕ → ℕ) (g : E → ℝ), StrictMono φ ∧ Measurable g ∧ (∀ x, |g x| ≤ M) ∧ IsSBV Ω g ∧
      (∀ K, IsCompact K → K ⊆ Ω →
        Tendsto (fun k ↦ ∫⁻ x in K, ‖f (φ k) x - g x‖ₑ) atTop (𝓝 0)) ∧
      μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (Subtype.val '' approxDiscSetIn Ω g) ≤
        liminf (fun k ↦ μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
          (Subtype.val '' approxDiscSetIn Ω (f (φ k)))) atTop := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  -- the truncation at `±M`
  set cl : ℝ → ℝ := fun t ↦ max (-M) (min M t) with hcl
  have hcl_lip : LipschitzWith 1 cl :=
    (LipschitzWith.const_max (LipschitzWith.const_min LipschitzWith.id M) (-M))
  have hcl_bd : ∀ t, |cl t| ≤ M := fun t ↦ abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_osc : ∀ s t, |cl s - cl t| ≤ 2 * M := fun s t ↦
    (abs_sub _ _).trans (by linarith [hcl_bd s, hcl_bd t])
  have hcl_id : ∀ t, |t| ≤ M → cl t = t := fun t ht ↦ by
    rw [abs_le] at ht
    simp only [hcl, min_eq_right ht.2, max_eq_right ht.1]
  -- a uniform bound on the variations
  set B : ℝ≥0∞ := (1 : ℝ≥0) * C ^ (1 / q) * volume (Ω : Set E) ^ (1 - 1 / q) +
    ENNReal.ofReal (gaussGreenConst E * (2 * M)) * C with hBdef
  have hq0 : 0 < 1 / q := by have : (0 : ℝ) < q := by linarith
                             positivity
  have hq1 : 0 ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hq.le
  have hB : B ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
      (ENNReal.rpow_ne_top_of_nonneg hq0.le hC)) (ENNReal.rpow_ne_top_of_nonneg hq1 hΩ),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC⟩
  have hvar : ∀ k, variation Ω (f k) ≤ B := by
    intro k
    have h := variation_comp_le hp (f := fun _ ↦ f k) (g := f k) (fun _ ↦ hfm k) (hfm k)
      (fun _ ↦ hS k) (fun K _ _ ↦ by simp) hcl_lip (Or.inr hΩ) hcl_osc hq (fun _ ↦ hgrad k)
      (U := Ω) le_rfl
    have hcomp : cl ∘ f k = f k := funext fun x ↦ hcl_id _ (hM k x)
    rw [hcomp, liminf_const] at h
    refine h.trans ?_
    rw [hBdef]
    gcongr
    exact (measure_mono inter_subset_left).trans (hjump k)
  -- the sequence in `BV(Ω)`
  have hint : ∀ k, Integrable (f k) (volume.restrict (Ω : Set E)) := fun k ↦ (hS k).memBV.1
  have hvarLp : ∀ k, varLp Ω ((hint k).toL1 (f k)) = variation Ω (f k) := fun k ↦
    variation_congr_ae (Integrable.coeFn_toL1 _)
  let u : ℕ → BVSpace Ω := fun k ↦ BVSpace.mk ((hint k).toL1 (f k))
    (by rw [hvarLp]; exact (hvar k).trans_lt hB.lt_top)
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ
  have hbound : ∀ k, ‖u k‖ ≤ M * (volume (Ω : Set E)).toReal + B.toReal := by
    intro k
    rw [BVSpace.norm_def]
    refine add_le_add ?_ ?_
    · simp only [u, BVSpace.toLp_mk]
      rw [L1.norm_eq_integral_norm, integral_congr_ae ((Integrable.coeFn_toL1 (hint k)).mono
        fun x hx ↦ by rw [hx])]
      calc ∫ x in (Ω : Set E), ‖f k x‖ ≤ ∫ _ in (Ω : Set E), M :=
            integral_mono (hint k).norm (integrable_const M) fun x ↦ hM k x
        _ = M * (volume (Ω : Set E)).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
    · simp only [BVSpace.var, u, BVSpace.toLp_mk, hvarLp]
      exact ENNReal.toReal_mono hB (hvar k)
  obtain ⟨φ, gB, hφ, -, hconv⟩ := BVSpace.exists_subseq_tendsto u hbound
  -- a measurable bounded representative of the limit
  have hgae := Lp.aestronglyMeasurable (BVSpace.toLp gB)
  set g₁ := hgae.mk _
  have hg₁m : Measurable g₁ := hgae.stronglyMeasurable_mk.measurable
  have hcongr : ∀ (h : E → ℝ), (BVSpace.toLp gB : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] h →
      ∀ K, K ⊆ (Ω : Set E) → ∀ k, ∫⁻ x in K, ‖f (φ k) x - h x‖ₑ =
        ENNReal.ofReal (∫ x in K, |BVSpace.toLp (u (φ k)) x - BVSpace.toLp gB x|) := by
    intro h hh K hK k
    have hi : Integrable (fun x ↦ BVSpace.toLp (u (φ k)) x - BVSpace.toLp gB x)
        (volume.restrict K) :=
      ((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).mono_measure
        (Measure.restrict_mono hK le_rfl)
    simp only [← Real.norm_eq_abs]
    rw [ofReal_integral_norm_eq_lintegral_eNorm hi]
    refine lintegral_congr_ae ?_
    have h1 : (BVSpace.toLp (u (φ k)) : E → ℝ) =ᵐ[volume.restrict K] f (φ k) :=
      ae_restrict_of_ae_restrict_of_subset hK (Integrable.coeFn_toL1 (hint (φ k)))
    have h2 := ae_restrict_of_ae_restrict_of_subset hK hh
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  have hconv' : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun k ↦ ENNReal.ofReal
      (∫ x in K, |BVSpace.toLp (u (φ k)) x - BVSpace.toLp gB x|)) atTop (𝓝 0) :=
    fun K hK hKΩ ↦ by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp (hconv K hK hKΩ)
      rwa [ENNReal.ofReal_zero] at this
  have hlim₁ : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖f (φ k) x - g₁ x‖ₑ) atTop (𝓝 0) := fun K hK hKΩ ↦ by
    simpa only [hcongr g₁ hgae.ae_eq_mk K hKΩ] using hconv' K hK hKΩ
  have hbd := ae_abs_le_of_tendsto hg₁m (fun k ↦ hM (φ k)) hlim₁
  set g := cl ∘ g₁
  have hgm : Measurable g := hcl_lip.continuous.measurable.comp hg₁m
  have hgg₁ : g₁ =ᵐ[volume.restrict (Ω : Set E)] g := by
    filter_upwards [hbd] with x hx
    exact (hcl_id _ hx).symm
  have hlim : ∀ K, IsCompact K → K ⊆ Ω →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖f (φ k) x - g x‖ₑ) atTop (𝓝 0) := fun K hK hKΩ ↦ by
    simpa only [hcongr g (hgae.ae_eq_mk.trans hgg₁) K hKΩ] using hconv' K hK hKΩ
  obtain ⟨hgS, hjg⟩ := IsSBV.of_tendsto hp hΩ hq hC (fun k ↦ hfm (φ k)) (fun k ↦ hS (φ k))
    (fun k ↦ hM (φ k)) (fun k ↦ hgrad (φ k)) (fun k ↦ hjump (φ k)) hgm hlim
  exact ⟨φ, g, hφ, hgm, fun x ↦ hcl_bd _, hgS, hlim, hjg⟩

end BV
