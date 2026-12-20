/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Showcase.Bridge

/-!
# Showcase: the jump set and the jump part of `Eu` for `BD` functions

Proof of `Showcase.BDJumpSetStatement` from the library `BD`.

The plain `Eu = σ μ` is `BD.IsStrain` with `μ` finite, the plain `Θ_u` and `J_u` are `BD.densitySet`
and `BD.jumpSetL1` (`Showcase/Bridge.lean`). The density `θ` is the library's `BD.jumpTensor`,
`(a - b) ⊙ ν` for any jump triple `(ν, a, b)`.

## Main declarations

* `Showcase.bdJumpSetStatement`
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace Showcase

/-- **The jump set and the jump part of `Eu` for `u ∈ BD(Ω)`**, from
`BD.Main.jumpSetL1_subset_densitySet`, `BD.Main.hausdorffMeasure_densitySet_diff_jumpSet_loc`,
`BD.InBDloc.exists_isCountablyRectifiable_densitySet`, `BD.Main.strainMeasure_eq_zero_of_hausdorff`,
`BD.Main.jumpTensor_eq`, `BD.Main.measure_eq_lintegral_jumpTensor` and
`BD.Main.setIntegral_jumpTensor`, with `θ = BD.jumpTensor u`. -/
theorem bdJumpSetStatement : BDJumpSetStatement := by
  intro n Ω u μ σ hn hΩ hu hE
  have h : BD.IsStrain Ω u μ σ := hE.isStrain
  have hu' : LocallyIntegrableOn u Ω := hu.locallyIntegrableOn
  have hU : BD.InBDloc Ω u := ⟨hu', μ, σ, h⟩
  have hnull := euclideanHausdorffMeasure_eq_zero_iff (n := n) (by omega)
  rw [upperDensitySet_eq hΩ h]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- `J_u ⊆ Θ_u`
    rw [inter_jumpSetVec_eq]
    exact (BD.Main.jumpSetL1_subset_densitySet (by omega) hΩ hU).2
  · -- `𝓗^{n-1}(Θ_u ∖ J_u) = 0`
    rw [hnull]
    refine measure_mono_null ?_ (BD.Main.hausdorffMeasure_densitySet_diff_jumpSet_loc hn hΩ hU)
    rintro x ⟨hx, hxJ⟩
    refine ⟨hx, fun hJ ↦ hxJ ?_⟩
    rw [← inter_jumpSetVec_eq] at hJ
    exact hJ.2
  · -- rectifiability: parametrize the hyperplanes `V i` by `ℝ^{n-1}`
    obtain ⟨R, ⟨V, F, L, hV, hL, hRF⟩, h1⟩ := hU.exists_isCountablyRectifiable_densitySet hn hΩ
    have hVn : ∀ i, Module.finrank ℝ (V i) = n - 1 := fun i ↦ by
      have := hV i
      rw [finrank_euclideanSpace_fin] at this
      omega
    let e i : OrthonormalBasis (Fin (n - 1)) ℝ (V i) :=
      (stdOrthonormalBasis ℝ (V i)).reindex (finCongr (hVn i))
    refine ⟨fun i ↦ F i ∘ (e i).repr.symm,
      fun i ↦ ⟨L i * 1, (hL i).comp (e i).repr.symm.lipschitzWith⟩, ?_⟩
    rw [hnull]
    refine measure_mono_null (sdiff_subset_sdiff_right (hRF.trans (iUnion_mono fun i ↦ ?_))) h1
    rw [(e i).repr.symm.surjective.range_comp]
  · -- `|Eu|` vanishes on `𝓗^{n-1}`-null sets
    intro N hN
    rw [← BD.strainMeasure_eq hΩ h]
    exact BD.Main.strainMeasure_eq_zero_of_hausdorff hn hΩ hU ((hnull N).1 hN)
  · -- the jump part
    refine ⟨BD.jumpTensor u, fun x hx ν a b hj ↦ ?_, fun B hB hBΘ ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨h1, h2, h3, h4⟩ := isJumpVec_iff.1 hj
      exact BD.Main.jumpTensor_eq hΩ hU hx h1 h2 h3 h4
    · rw [euclideanHausdorffMeasure_eq]
      exact BD.Main.measure_eq_lintegral_jumpTensor hn hΩ h hu' hB hBΘ
    · rw [euclideanHausdorffMeasure_eq]
      exact (BD.Main.setIntegral_jumpTensor hn hΩ h hu' hB hBΘ).1

end Showcase
