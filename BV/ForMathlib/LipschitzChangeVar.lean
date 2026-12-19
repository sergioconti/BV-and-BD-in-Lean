/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Lipschitz change of variables

## Main declarations

* `volume_image_le_of_lipschitzOnWith`: a `K`-Lipschitz self-map of `E` increases Haar measure at
  most by `K ^ n`.
* `lintegral_comp_le_of_leftInverse`: change-of-variables inequality for maps with a Lipschitz
  left inverse.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

namespace BV

theorem volume_image_le_of_lipschitzOnWith {K : ℝ≥0} {s : Set E} {f : E → E}
    (h : LipschitzOnWith K f s) :
    volume (f '' s) ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E * volume s := by
  have hvol : (volume : Measure E) = Measure.addHaarScalarFactor (volume : Measure E)
      μH[Module.finrank ℝ E] • μH[Module.finrank ℝ E] := Measure.isAddLeftInvariant_eq_smul _ _
  have h1 := h.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _)
  rw [ENNReal.rpow_natCast] at h1
  rw [hvol]
  simp only [smul_apply, smul_eq_mul, ENNReal.smul_def]
  calc _ ≤ _ * ((K : ℝ≥0∞) ^ Module.finrank ℝ E * μH[Module.finrank ℝ E] s) := by gcongr
    _ = _ := by ring

/-- Change of variables inequality for a measurable map `φ` on `A` having a `K`-Lipschitz left
inverse `ψ` on `φ '' A`. -/
theorem lintegral_comp_le_of_leftInverse {A T : Set E} (_hA : MeasurableSet A)
    (_hT : MeasurableSet T) {φ ψ : E → E} (hφ : Measurable φ) {K : ℝ≥0}
    (hψ : LipschitzOnWith K ψ (φ '' A)) (hinv : ∀ y ∈ A, ψ (φ y) = y) (hAT : φ '' A ⊆ T)
    {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y in A, h (φ y) ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E * ∫⁻ z in T, h z := by
  have hle : Measure.map φ (volume.restrict A) ≤
      (K : ℝ≥0∞) ^ Module.finrank ℝ E • volume.restrict T := by
    refine Measure.le_iff.2 fun S hS ↦ ?_
    rw [Measure.map_apply hφ hS, Measure.restrict_apply (hφ hS), smul_apply,
      Measure.restrict_apply hS, smul_eq_mul]
    have hsub : φ ⁻¹' S ∩ A ⊆ ψ '' (S ∩ φ '' A) := fun y hy ↦
      ⟨φ y, ⟨hy.1, y, hy.2, rfl⟩, hinv y hy.2⟩
    calc volume (φ ⁻¹' S ∩ A) ≤ volume (ψ '' (S ∩ φ '' A)) := measure_mono hsub
      _ ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E * volume (S ∩ φ '' A) :=
          volume_image_le_of_lipschitzOnWith (hψ.mono inter_subset_right)
      _ ≤ _ := by gcongr
  rw [← lintegral_map hh hφ]
  calc ∫⁻ z, h z ∂Measure.map φ (volume.restrict A)
      ≤ ∫⁻ z, h z ∂((K : ℝ≥0∞) ^ Module.finrank ℝ E • volume.restrict T) :=
        lintegral_mono' hle le_rfl
    _ = _ := lintegral_smul_measure _ _

end BV
