/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Showcase.Bridge

/-!
# Showcase: the Federer–Vol'pert theorem and the jump part

Proof of `Showcase.FedererVolpertStatement` from the library `BV`.

The plain definitions use averages `⨍⁻` in `[0, ∞]`, the library Bochner averages; near a point of
`Ω` the function is integrable on small balls and the two agree
(`BV.IntegrableNear.tendsto_setLAverage_iff`). A jump point in the plain sense with one-sided
limits `a`, `b` is a jump point of the library, so it has approximate upper and lower limits
`max a b` and `min a b` (`BV.IsApproxJump.apLimsup_eq_max`), which identifies the density
`θ = f⁺ - f⁻`.

## Main declarations

* `Showcase.FedererVolpert.inter_approxDiscSet_eq`,
  `Showcase.FedererVolpert.isJump_of_isApproxJump`,
  `Showcase.FedererVolpert.isApproxJump_of_isJump`: comparison with the library's `S_f` and
  jump points.
* `Showcase.federerVolpertStatement`
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal Distributions

noncomputable section

namespace Showcase

namespace FedererVolpert

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-! ### Comparison with the library -/

/-- In an open set where `f` is integrable, the plain `S_f` is the library's. -/
theorem inter_approxDiscSet_eq {Ω : Set ℝⁿ} (hΩ : IsOpen Ω) {f : ℝⁿ → ℝ}
    (hf : IntegrableOn f Ω) : Ω ∩ approxDiscSet f = Ω ∩ BV.approxDiscSet f := by
  ext x
  refine and_congr_right fun hx ↦ not_congr (exists_congr fun z ↦ ?_)
  have := (BV.integrableNear_of_mem (Ω := ⟨Ω, hΩ⟩) hf hx).tendsto_setLAverage_iff
    (fun r ↦ subset_rfl) z
  simp only [Real.norm_eq_abs] at this
  exact this

/-- The library's half ball for the functional `⟪v, ·⟫`. -/
theorem halfBall_eq (x v : ℝⁿ) (r : ℝ) :
    BV.halfBall x (InnerProductSpace.toDual ℝ ℝⁿ v) r =
      closedBall x r ∩ {y | 0 < inner ℝ (y - x) v} := by
  ext y
  simp only [BV.halfBall, mem_inter_iff, mem_ofPred_eq, InnerProductSpace.toDual_apply_apply,
    real_inner_comm]

theorem halfBall_neg_eq (x v : ℝⁿ) (r : ℝ) :
    BV.halfBall x (-InnerProductSpace.toDual ℝ ℝⁿ v) r =
      closedBall x r ∩ {y | inner ℝ (y - x) v < 0} := by
  ext y
  simp only [BV.halfBall, mem_inter_iff, mem_ofPred_eq, neg_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_comm, neg_pos]

/-- A jump point of the library, with normal `ℓ` (a functional), is a plain jump point, with
normal the vector representing `ℓ`. -/
theorem isJump_of_isApproxJump {f : ℝⁿ → ℝ} {x : ℝⁿ} (hf : BV.IntegrableNear f x) {a b : ℝ}
    {ℓ : ℝⁿ →L[ℝ] ℝ} (h : BV.IsApproxJump f x a b ℓ) :
    IsJump f x ((InnerProductSpace.toDual ℝ ℝⁿ).symm ℓ) a b := by
  have hv : ∀ w, ℓ w = inner ℝ w ((InnerProductSpace.toDual ℝ ℝⁿ).symm ℓ) := fun w ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  refine ⟨by rw [LinearIsometryEquiv.norm_map, h.norm_eq], h.ne, ?_, ?_⟩
  · refine (hf.tendsto_setLAverage_iff (fun r ↦ inter_subset_left) a).2 ?_
    have := h.pos
    simp only [BV.HasApproxLimitHalfVec, BV.halfBall, hv] at this
    exact this
  · refine (hf.tendsto_setLAverage_iff (fun r ↦ inter_subset_left) b).2 ?_
    have := h.neg
    simp only [BV.HasApproxLimitHalfVec, BV.halfBall, neg_apply, hv, neg_pos] at this
    exact this

/-- A plain jump point, with normal `v`, is a jump point of the library, with normal the
functional `⟪v, ·⟫`. -/
theorem isApproxJump_of_isJump {f : ℝⁿ → ℝ} {x : ℝⁿ} (hf : BV.IntegrableNear f x) {v : ℝⁿ}
    {a b : ℝ} (h : IsJump f x v a b) :
    BV.IsApproxJump f x a b (InnerProductSpace.toDual ℝ ℝⁿ v) := by
  refine ⟨by rw [LinearIsometryEquiv.norm_map, h.1], h.2.1, ?_, ?_⟩
  · refine (hf.tendsto_setLAverage_iff (BV.halfBall_subset x _) a).1 ?_
    simp only [halfBall_eq]
    exact h.2.2.1
  · refine (hf.tendsto_setLAverage_iff (BV.halfBall_subset x _) b).1 ?_
    simp only [halfBall_neg_eq]
    exact h.2.2.2

end FedererVolpert

open FedererVolpert

/-! ### The theorem -/

/-- **Federer–Vol'pert theorem and the jump part of `Df`**, from `BV.Euclidean.federerVolpert`,
`BV.Euclidean.ae_isApproxJump` and `BV.MemBV.varPush_restrict_weakDiscSet`, with
`θ = f⁺ - f⁻ = apLimsup f - apLiminf f`. -/
theorem federerVolpertStatement : FedererVolpertStatement := by
  intro n Ω f hn hΩ hf hBV
  have hBV' : BV.MemBV ⟨Ω, hΩ⟩ f := (isBV_iff hΩ f).1 hBV
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; omega
  have hp := BV.Euclidean.holderConjugate hn
  rw [euclideanHausdorffMeasure_eq, inter_approxDiscSet_eq hΩ hBV.1]
  obtain ⟨R, ⟨V, F, L, hV, hL, hRF⟩, h1, -⟩ :=
    BV.Euclidean.federerVolpert (Ω := ⟨Ω, hΩ⟩) hn hf hBV'
  refine ⟨?_, ?_, ?_⟩
  · -- rectifiability: parametrize the hyperplanes `V i` by `ℝ^{n-1}`
    have hVn : ∀ i, Module.finrank ℝ (V i) = n - 1 := fun i ↦ by
      have := hV i
      rw [finrank_euclideanSpace_fin] at this
      omega
    let e i : OrthonormalBasis (Fin (n - 1)) ℝ (V i) :=
      (stdOrthonormalBasis ℝ (V i)).reindex (finCongr (hVn i))
    refine ⟨fun i ↦ F i ∘ (e i).repr.symm,
      fun i ↦ ⟨L i * 1, (hL i).comp (e i).repr.symm.lipschitzWith⟩, ?_⟩
    refine measure_mono_null (sdiff_subset_sdiff_right (hRF.trans (iUnion_mono fun i ↦ ?_))) h1
    rw [(e i).repr.symm.surjective.range_comp]
  · -- `𝓗^{n-1}`-a.e. point of `S_f` is a jump point
    refine measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 (BV.Euclidean.ae_isApproxJump (Ω := ⟨Ω, hΩ⟩) hn hf hBV'))
    exact fun hP ↦ hx.2 ⟨_, _, _, isJump_of_isApproxJump
      (BV.integrableNear_of_mem (Ω := ⟨Ω, hΩ⟩) hBV.1 hx.1.1) (hP hx.1.1 hx.1.2).1⟩
  · -- the jump part: `|Df| ⌞ S_f = (f⁺ - f⁻) 𝓗^{n-1} ⌞ S_f`
    obtain ⟨⟨ν, hν⟩, -⟩ := exists_isDerivMeasure (by omega) hΩ hf hBV'
    refine ⟨_, ν, hν, fun x ↦ ENNReal.ofReal (BV.apLimsup f x - BV.apLiminf f x),
      ENNReal.measurable_ofReal.comp
        ((BV.measurable_apLimsup hf).sub (BV.measurable_apLiminf hf)), ?_, ?_⟩
    · rintro x hx ν' a b h
      have hI := BV.integrableNear_of_mem (Ω := ⟨Ω, hΩ⟩) hBV.1 hx.1
      have hJ := isApproxJump_of_isJump hI h
      dsimp only
      rw [hJ.apLimsup_eq_max hf hI, hJ.apLiminf_eq_min hf hI, max_sub_min_eq_abs, abs_sub_comm]
    · intro B hB hBS
      have hW := BV.measurableSet_weakDiscSet hf
      have key := hBV'.varPush_restrict_weakDiscSet hf hp (hB.inter hW)
        fun x hx ↦ ⟨(hBS hx.1).1, hx.2⟩
      have hBW : BV.varPush ⟨Ω, hΩ⟩ f (B \ BV.weakDiscSet f) = 0 :=
        measure_mono_null (sdiff_subset_sdiff_left fun x hx ↦ (hBS hx).2)
          (hBV'.varPush_approxDiscSet_diff hf hp)
      have hH : BV.normalizedHausdorff (EuclideanSpace ℝ (Fin n)) (n - 1)
          (B \ (B ∩ BV.weakDiscSet f)) = 0 := by
        rw [BV.Euclidean.normalizedHausdorff_eq_zero_iff]
        refine measure_mono_null (fun x hx ↦ ?_)
          (ae_iff.1 (hBV'.hausdorff_approxDiscSet_diff_weakDiscSet hf hp))
        exact fun hP ↦ hx.2 ⟨hx.1, hP (hBS hx.1).1 (hBS hx.1).2⟩
      rw [← measure_inter_add_sdiff B hW, hBW, add_zero, ← Measure.restrict_apply_univ, key,
        setLIntegral_congr (ae_eq_set.2 ⟨hH, by rw [sdiff_eq_empty.2 inter_subset_left,
          measure_empty]⟩), withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        BV.Euclidean.normalizedHausdorff_eq_smul, Measure.restrict_smul,
        lintegral_smul_measure, lintegral_smul_measure]
      rfl

end Showcase
