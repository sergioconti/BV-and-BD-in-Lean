/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Showcase.Bridge

/-!
# Showcase: the Besicovitch–Federer projection theorem

Proof of `Showcase.BesicovitchFedererStatement` from the library `BV`.

## Main declarations

* `Showcase.besicovitchFedererStatement`
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology Module
open scoped ENNReal Distributions

noncomputable section

namespace Showcase

/-- **Besicovitch–Federer projection theorem**, as stated in `Showcase.Statements`: the
hypothesis on Lipschitz images of `ℝ^{n-1}` gives pure `(n-1)`-unrectifiability in the sense
of the library, and `BV.Euclidean.besicovitchFederer` applies. -/
theorem besicovitchFedererStatement : BesicovitchFedererStatement := by
  intro n A hn hA hfin hlip
  have hE : ∀ B, (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) B =
      BV.normalizedHausdorff _ (n - 1) B := fun B ↦ by
    rw [euclideanHausdorffMeasure_eq]
  have hpu : BV.IsPurelyUnrectifiable (n - 1) A := by
    rintro S ⟨V, F, L, hdim, hL, hS⟩
    refine measure_mono_null (inter_subset_inter_right _ hS) ?_
    rw [inter_iUnion]
    refine measure_iUnion_null fun i ↦ ?_
    have hVi : finrank ℝ (V i) = n - 1 := by
      have := hdim i
      rw [finrank_euclideanSpace_fin] at this
      omega
    let e : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] V i :=
      ((stdOrthonormalBasis ℝ (V i)).reindex (finCongr hVi)).repr.symm
    have h0 := hlip (F i ∘ e) (L i * 1) ((hL i).comp e.lipschitzWith)
    rw [e.surjective.range_comp, hE] at h0
    have h1 := BV.Euclidean.normalizedHausdorff_eq_zero_iff.1 h0
    rwa [finrank_euclideanSpace_fin] at h1
  have hfin' : BV.normalizedHausdorff _ (n - 1) A ≠ ∞ := by
    rw [← hE]; exact hfin.ne
  filter_upwards [BV.Euclidean.besicovitchFederer hn hA hfin' hpu] with v hv
  rw [hE]
  convert hv using 3
  ext x
  rw [BV.projOrth_apply]

end Showcase
