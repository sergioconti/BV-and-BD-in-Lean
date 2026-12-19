/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.Structure

/-!
# The Gauss–Green formula on the reduced boundary

For a set `A` of finite perimeter in `Ω` and a test function `ψ ∈ 𝓓(Ω)`,
`∫_A ∂_v ψ = - c · ∫_{∂*A} ψ ⟨ν_A, v⟩ d μH[n-1]`, with `c = κ ω_{n-1} / 2^{n-1}` (`c = 𝓗^{n-1}`
normalization, `κ = 1` for standard Lebesgue measure). The normal `ν_A = reducedNormal` is the
polar density of `D1_A`; it points *into* `A`.

## Main declarations

* `gaussGreenConst E`: the constant `c = κ ω_{n-1} / 2^{n-1}`.
* `varPush_eq_smul_restrict`: `|D1_A| = c μH[n-1] ⌞ ∂*A`.
* `gaussGreen`: the Gauss–Green formula above.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

variable (E) in
/-- The normalized Hausdorff constant `κ ω_k / 2^k`, `k = n - 1`. -/
def gaussGreenConst : ℝ :=
  volumeScale E * (volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1)).toReal /
    2 ^ (Module.finrank ℝ E - 1)

theorem gaussGreenConst_pos [Nontrivial E] : 0 < gaussGreenConst E := by
  unfold gaussGreenConst volumeScale
  have h1 : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h2 : 0 < (volume (parallelepiped (stdOrthonormalBasis ℝ E))).toReal := by
    set b := (stdOrthonormalBasis ℝ E).toBasis with hb
    have hK : (parallelepiped (stdOrthonormalBasis ℝ E) : Set E) = b.parallelepiped := by
      rw [Module.Basis.coe_parallelepiped]; simp [hb]
    refine ENNReal.toReal_pos ?_ ?_
    · rw [hK]
      exact (Measure.measure_pos_of_nonempty_interior _ b.parallelepiped.interior_nonempty).ne'
    · rw [hK]; exact b.parallelepiped.isCompact.measure_lt_top.ne
  positivity

/-- `|D1_A| = c · μH[n-1] ⌞ ∂*A` as measures on `E`. -/
theorem varPush_eq_smul_restrict {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) =
      ENNReal.ofReal (gaussGreenConst E) •
        (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]).restrict
          (reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  refine Measure.ext fun T hT ↦ ?_
  rw [varPush_eq_normalizedHausdorff hA hf hp T hT, smul_apply,
    Measure.restrict_apply hT, smul_eq_mul]
  have hω : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hκ : 0 ≤ volumeScale E := ENNReal.toReal_nonneg
  unfold gaussGreenConst
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul hκ,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv]
  ring

/-- **Gauss–Green formula** on the reduced boundary: for a measurable `A` with `1_A ∈ BV(Ω)`, a test
function `ψ ∈ 𝓓(Ω)` and a direction `v`,
`∫_A ∂_v ψ = - c ∫_{∂*A} ψ ⟨ν_A, v⟩ dμH[n-1]`, where `ν_A` is the (inner) generalized normal. -/
theorem gaussGreen {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) (ψ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ y in A, lineDeriv ℝ ψ y v =
      -(gaussGreenConst E *
        ∫ y in reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)),
          ψ y * reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) y v
            ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]) := by
  set f : E → ℝ := A.indicator fun _ ↦ (1 : ℝ) with hfdef
  have h1 := hf.integral_mul_lineDeriv_eq_polar ψ v
  have h0 : ∫ y in A, lineDeriv ℝ ψ y v = ∫ y, f y * lineDeriv ℝ ψ y v := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ A <;> simp [hfdef, hy]
  rw [h0, h1, neg_inj]
  have h2 : ∫ z : Ω, ψ z * polarDensity Ω f z v ∂(totalVariation Ω f) =
      ∫ y, ψ y * polarExt Ω f y v ∂(varPush Ω f) := by
    unfold varPush
    rw [measurableEmbedding_val.integral_map]
    simp only [polarExt_coe]
  have h3 : ∫ y, ψ y * polarExt Ω f y v ∂(varPush Ω f) =
      ∫ y, ψ y * reducedNormal Ω f y v ∂(varPush Ω f) := by
    refine integral_congr_ae ?_
    filter_upwards [hf.ae_mem_reducedBoundary_varPush] with y hy
    rw [hy.2]
  rw [h2, h3, varPush_eq_smul_restrict hA hf hp, integral_smul_measure,
    ENNReal.toReal_ofReal (by unfold gaussGreenConst volumeScale; positivity), smul_eq_mul]

end BV
