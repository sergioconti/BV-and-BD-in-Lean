/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.Operations
import BV.Trace.Subgraph
import BV.DeGiorgi.Euclidean

/-!
# The strain of a two-valued field across a Lipschitz graph

Let `Γ = lipGraph e g` be the graph of a Lipschitz function, `U⁺ = {h > 0}` and `U⁻ = {h ≤ 0}`
the regions above and below it (`h = graphHeight e g`), and `ν_Γ = graphNormal e g` its normal,
pointing into `U⁺`. For constant vectors `a`, `b` the field `w = a` on `U⁺`, `b` on `U⁻` is in
`BD_loc(ℝⁿ)` and

  `Ew = c (a - b) ⊙ ν_Γ ℋ^{n-1} ⌞ Γ`,   `c = BV.gaussGreenConst (E n)`,

where `ℋ^{n-1}` is Mathlib's unnormalized Hausdorff measure, so `c ℋ^{n-1}` is the normalized
one. This is the Gauss–Green formula for the region above a Lipschitz graph (`gaussGreen_subgraph`)
applied to `w = b + (a - b) 1_{U⁺}`.

## Main declarations

* `twoValued e g a b`: the field `w`; `graphMeasure e g = c ℋ^{n-1} ⌞ Γ`, equal to the normalized
  `𝓗^{n-1} ⌞ Γ` (`graphMeasure_eq`; `smul_hausdorffMeasure_eq`: `c ℋ^{n-1} = 𝓗^{n-1}` on `ℝⁿ`).
* `integral_twoValued`: the distributional identity `Ew = c (a - b) ⊙ ν_Γ ℋ^{n-1} ⌞ Γ`.
* `isStrain_twoValued`, `inBDloc_twoValued`: `|Ew| = c |(a - b) ⊙ ν_Γ| ℋ^{n-1} ⌞ Γ` with density
  `(a - b) ⊙ ν_Γ / |(a - b) ⊙ ν_Γ|`, and `w ∈ BD_loc(ℝⁿ)`.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace ContDiff BV

noncomputable section

namespace BD

variable {n : ℕ} {e : E n} {g : E n → ℝ} {L : ℝ≥0}

/-- The field equal to `a` above the graph `Γ = lipGraph e g` and to `b` below it. -/
def twoValued (e : E n) (g : E n → ℝ) (a b : E n) (x : E n) : E n :=
  if 0 < BV.graphHeight e g x then a else b

theorem twoValued_eq (e : E n) (g : E n → ℝ) (a b : E n) :
    twoValued e g a b =
      fun x ↦ b + {x | 0 < BV.graphHeight e g x}.indicator (fun _ ↦ a - b) x := by
  ext x : 1
  by_cases hx : 0 < BV.graphHeight e g x
  · simp [twoValued, hx]
  · simp [twoValued, hx]

/-- `∫ ∂ⱼ φ = 0` for smooth `φ` with compact support. -/
theorem integral_pderiv_eq_zero {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (j : Fin n) : ∫ x, pderiv j φ x = 0 := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hφ'i : Integrable fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun _ : E n ↦ (1 : ℝ))
    (g := φ) (v := EuclideanSpace.single j 1) (μ := volume) (by simp) (by simpa using hφ'i)
    (by simpa using hφi) (fun x _ ↦ differentiableAt_const _) (fun x _ ↦ hd x)
  have h0 : ∀ x : E n, fderiv ℝ (fun _ : E n ↦ (1 : ℝ)) x (EuclideanSpace.single j 1) = 0 :=
    fun x ↦ by simp
  simp only [h0, zero_mul, integral_zero, neg_zero, one_mul] at h
  exact h

/-- The measure `c ℋ^{n-1} ⌞ Γ`, `c = gaussGreenConst (E n)`. -/
abbrev graphMeasure (e : E n) (g : E n → ℝ) : Measure (E n) :=
  ENNReal.ofReal (BV.gaussGreenConst (E n)) • μH[(n : ℝ) - 1].restrict (BV.lipGraph e g)

theorem finrank_sub_one_cast (hn : 2 ≤ n) :
    ((finrank ℝ (E n) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [finrank_euclideanSpace_fin, Nat.cast_sub (by omega), Nat.cast_one]

/-- **The strain of a two-valued field**: `Ew = c (a - b) ⊙ ν_Γ ℋ^{n-1} ⌞ Γ` in the sense of
distributions. -/
theorem integral_twoValued (hn : 2 ≤ n) (he : ‖e‖ = 1) (hg : LipschitzWith L g) (a b : E n)
    {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (i j : Fin n) :
    ∫ x, (twoValued e g a b x i * pderiv j φ x + twoValued e g a b x j * pderiv i φ x) / 2 =
      -∫ x, φ x * symProd (a - b) (BV.graphNormal e g x) (i, j) ∂graphMeasure e g := by
  have hp := BV.Euclidean.holderConjugate hn
  set U := {x | 0 < BV.graphHeight e g x}
  have hU : MeasurableSet U :=
    (isOpen_lt continuous_const (BV.lipschitzWith_graphHeight he hg).continuous).measurableSet
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hpi : ∀ k : Fin n, Integrable (pderiv k φ) := fun k ↦
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _)
  have hdec : ∀ k l : Fin n, (fun x ↦ twoValued e g a b x k * pderiv l φ x) = fun x ↦
      b k * pderiv l φ x + U.indicator (fun x ↦ (a - b) k * pderiv l φ x) x := by
    intro k l
    ext x
    by_cases hx : x ∈ U
    · simp only [twoValued, show 0 < BV.graphHeight e g x from hx, ite_true,
        indicator_of_mem hx, PiLp.sub_apply]
      ring
    · simp only [twoValued, show ¬ 0 < BV.graphHeight e g x from hx, ite_false,
        indicator_of_notMem hx, add_zero]
  have hint : ∀ k l : Fin n, Integrable fun x ↦ twoValued e g a b x k * pderiv l φ x := by
    intro k l
    rw [hdec]
    exact ((hpi l).const_mul (b k)).add (((hpi l).const_mul ((a - b) k)).indicator hU)
  -- `∫ wₖ ∂ₗ φ = -c (a - b)ₖ ∫_Γ φ ν_l`
  have key : ∀ k l : Fin n, ∫ x, twoValued e g a b x k * pderiv l φ x =
      -(BV.gaussGreenConst (E n) * ((a - b) k *
        ∫ x in BV.lipGraph e g, φ x * BV.graphNormal e g x l ∂μH[(n : ℝ) - 1])) := by
    intro k l
    have hGG := BV.gaussGreen_subgraph hp he hg hφ hφc (EuclideanSpace.single l 1)
    rw [finrank_sub_one_cast hn] at hGG
    have h2 : ∫ x in U, pderiv l φ x = ∫ x in U, lineDeriv ℝ φ x (EuclideanSpace.single l 1) :=
      setIntegral_congr_fun hU fun x _ ↦ (hd x).lineDeriv_eq_fderiv.symm
    rw [hdec, integral_add ((hpi l).const_mul _) (((hpi l).const_mul _).indicator hU),
      integral_const_mul, integral_pderiv_eq_zero hφ hφc, mul_zero, zero_add,
      integral_indicator hU, integral_const_mul, h2, hGG]
    simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    ring
  rw [graphMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal BV.Euclidean.gaussGreenConst_pos'.le, smul_eq_mul]
  have hsplit : ∀ x, (twoValued e g a b x i * pderiv j φ x +
      twoValued e g a b x j * pderiv i φ x) / 2 = (1 / 2 : ℝ) *
        (twoValued e g a b x i * pderiv j φ x + twoValued e g a b x j * pderiv i φ x) :=
    fun x ↦ by ring
  simp_rw [hsplit]
  rw [integral_const_mul, integral_add (hint i j) (hint j i), key, key]
  have hΓ : ∀ x, φ x * symProd (a - b) (BV.graphNormal e g x) (i, j) =
      (1 / 2 : ℝ) * ((a - b) i * (φ x * BV.graphNormal e g x j)) +
        (1 / 2 : ℝ) * ((a - b) j * (φ x * BV.graphNormal e g x i)) := fun x ↦ by
    simp only [symProd]; ring
  have hm : n - 1 + 1 = finrank ℝ (E n) := by rw [finrank_euclideanSpace_fin]; omega
  have hfin := BV.isFiniteMeasureOnCompacts_restrict_lipGraph hm he hg
  rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]] at hfin
  have hφi : Integrable φ (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g)) :=
    hφ.continuous.integrable_of_hasCompactSupport hφc
  have hνi : ∀ l : Fin n, Integrable (fun x ↦ φ x * BV.graphNormal e g x l)
      (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g)) := fun l ↦ by
    refine hφi.mono (hφ.continuous.measurable.mul
      ((EuclideanSpace.proj l).continuous.measurable.comp
        (BV.measurable_graphNormal e g))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact (PiLp.norm_apply_le _ l).trans (BV.norm_graphNormal_le e g x)
  simp_rw [hΓ]
  rw [integral_add ((hνi j).const_mul _ |>.const_mul _) ((hνi i).const_mul _ |>.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- On `ℝⁿ`, `c ℋ^{n-1}` is the normalized Hausdorff measure. -/
theorem smul_hausdorffMeasure_eq (hn : 2 ≤ n) :
    ENNReal.ofReal (BV.gaussGreenConst (E n)) • (μH[(n : ℝ) - 1] : Measure (E n)) = 𝓗[n - 1] := by
  rw [BV.Euclidean.normalizedHausdorff_eq_smul, finrank_sub_one_cast hn]

/-- On `ℝⁿ`, `graphMeasure e g = 𝓗^{n-1} ⌞ Γ`. -/
theorem graphMeasure_eq (hn : 2 ≤ n) (e : E n) (g : E n → ℝ) :
    graphMeasure e g = (𝓗[n - 1] : Measure (E n)).restrict (BV.lipGraph e g) := by
  rw [← smul_hausdorffMeasure_eq hn, Measure.restrict_smul]

theorem graphMeasure_lt_top (hn : 2 ≤ n) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {K : Set (E n)}
    (hK : IsCompact K) : graphMeasure e g K < ⊤ := by
  have hm : n - 1 + 1 = finrank ℝ (E n) := by rw [finrank_euclideanSpace_fin]; omega
  have hfin := BV.isFiniteMeasureOnCompacts_restrict_lipGraph hm he hg
  rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]] at hfin
  rw [graphMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin.lt_top_of_isCompact hK)

/-- **The strain of a two-valued field**: `|Ew| = c |(a - b) ⊙ ν_Γ| ℋ^{n-1} ⌞ Γ`, with density
`(a - b) ⊙ ν_Γ / |(a - b) ⊙ ν_Γ|`; that is, `Ew = c (a - b) ⊙ ν_Γ ℋ^{n-1} ⌞ Γ`. -/
theorem isStrain_twoValued (hn : 2 ≤ n) (he : ‖e‖ = 1) (hg : LipschitzWith L g) (a b : E n) :
    IsStrain univ (twoValued e g a b)
      ((graphMeasure e g).withDensity fun x ↦ ‖symProd (a - b) (BV.graphNormal e g x)‖ₑ)
      fun x ↦ ‖symProd (a - b) (BV.graphNormal e g x)‖⁻¹ •
        symProd (a - b) (BV.graphNormal e g x) := by
  have hm : Measurable fun x ↦ symProd (a - b) (BV.graphNormal e g x) :=
    (continuous_symProd.comp (continuous_const.prodMk continuous_id)).measurable.comp
      (BV.measurable_graphNormal e g)
  refine isStrain_withDensity hm (by simp) (fun K _ hK ↦ ?_)
    fun φ hφ hφc _ i j ↦ integral_twoValued hn he hg a b hφ hφc i j
  refine IntegrableOn.of_bound (graphMeasure_lt_top hn he hg hK) hm.aestronglyMeasurable ‖a - b‖
    (ae_of_all _ fun x ↦ ?_)
  exact (norm_symProd_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (BV.norm_graphNormal_le e g x))

/-- The two-valued field is in `BD_loc(ℝⁿ)`. -/
theorem inBDloc_twoValued (hn : 2 ≤ n) (he : ‖e‖ = 1) (hg : LipschitzWith L g) (a b : E n) :
    InBDloc univ (twoValued e g a b) := by
  refine ⟨?_, _, _, isStrain_twoValued hn he hg a b⟩
  have hU : MeasurableSet {x | 0 < BV.graphHeight e g x} :=
    (isOpen_lt continuous_const (BV.lipschitzWith_graphHeight he hg).continuous).measurableSet
  rw [twoValued_eq]
  exact ((locallyIntegrable_const b).add ((locallyIntegrable_const (a - b)).indicator hU)
    ).locallyIntegrableOn _

end BD
