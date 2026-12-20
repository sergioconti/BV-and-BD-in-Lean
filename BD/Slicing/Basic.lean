/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Decomposition
import BV.Slicing

/-!
# Slicing of fields of bounded deformation

Let `Φ : W × ℝ ≃L[ℝ] ℝⁿ` be a measure preserving linear isomorphism and `ξ = Φ (0, 1)`. The
slices of a field `u` in direction `ξ` are the scalar functions `u^ξ_y (t) = ⟨u (Φ (y, t)), ξ⟩` on
the open sets `Ω^ξ_y = {t | Φ (y, t) ∈ Ω}`; the typical example is `Φ (y, t) = J y + t ξ` with `J`
an isometry of `ℝ^{n-1}` onto `ξ^⊥`. Since the derivative of `u·ξ` in direction `ξ` is the measure
`⟨Eu ξ, ξ⟩ = ⟨σ ξ, ξ⟩ |Eu|` (`IsStrain.integral_direction`), the slicing theorem for functions
with a measure as directional derivative (`BV/Slicing.lean`) applies: for `u ∈ BD(Ω)` almost
every slice is in `BV(Ω^ξ_y)`, and

  `⟨Eu ξ, ξ⟩(B) = ∫ Du^ξ_y(B^ξ_y) dy`,   `|⟨Eu ξ, ξ⟩|(B) = ∫ |Du^ξ_y|(B^ξ_y) dy`.

The fine properties of the slices are in `BD/Slicing/Fine.lean`, the characterization of `BD` by
slices in `BD/Slicing/Converse.lean`.

## Main declarations

* `IsStrain.hasDirDeriv`, `InBD.hasDirDeriv`: `D_ξ (u·ξ) = ⟨σ ξ, ξ⟩ |Eu|`.
* `InBD.ae_memBV_slice`: almost every slice is in `BV`.
* `InBD.integral_slice_deriv`: `⟨Eu ξ, ξ⟩(B) = ∫ Du^ξ_y(B^ξ_y) dy`.
* `InBD.ae_sliceSign_eq`: the polar density of `Du^ξ_y` is the sign of `⟨σ ξ, ξ⟩`.
* `InBD.lintegral_sliceVar`: `|⟨Eu ξ, ξ⟩|(B) = ∫ |Du^ξ_y|(B^ξ_y) dy`.
* `InBD.lintegral_variation_slice`, `InBD.lintegral_variation_slice_le`:
  `∫ V(u^ξ_y, Ω^ξ_y) dy = |⟨Eu ξ, ξ⟩|(Ω) ≤ |ξ|² |Eu|(Ω)`.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter Topology BV Metric Module
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

theorem measurable_quad (hσ : Measurable σ) (ξ : E n) : Measurable fun x ↦ quad (σ x) ξ :=
  Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n × Fin n) (i, j)).continuous.measurable).comp
      hσ).const_mul _

/-- **`D_ξ (u·ξ) = ⟨σ ξ, ξ⟩ m`** for a field with `Eu = σ m`, `m` finite. -/
theorem IsStrain.hasDirDeriv (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ) (hu : IntegrableOn u Ω)
    [IsFiniteMeasure m] (ξ : E n) :
    HasDirDeriv ⟨Ω, hΩ⟩ (fun x ↦ ⟪u x, ξ⟫) ξ m (fun x ↦ quad (σ x) ξ) where
  integrableOn := hu.inner_const ξ
  compl_null := h.null_compl
  sFinite := inferInstance
  measurable := measurable_quad h.measurable ξ
  integrable := by
    refine Integrable.mono' (integrable_const (‖ξ‖ ^ 2))
      (measurable_quad h.measurable ξ).aestronglyMeasurable ?_
    filter_upwards [h.norm_eq_one] with x hx
    simpa [Real.norm_eq_abs, hx] using abs_quad_le (σ x) ξ
  integral_eq ψ := by
    have e : ∀ x, lineDeriv ℝ ψ x ξ = fderiv ℝ ψ x ξ := fun x ↦
      ((ψ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv
    simp only [e]
    exact h.integral_direction hu.locallyIntegrableOn ξ ψ.contDiff ψ.hasCompactSupport
      ψ.tsupport_subset

theorem InBD.isFiniteMeasure (hu : InBD Ω u) : IsFiniteMeasure (strainMeasure Ω u) := ⟨hu.2.2⟩


/-- **`D_ξ (u·ξ) = ⟨Eu ξ, ξ⟩`** for `u ∈ BD(Ω)`. -/
theorem InBD.hasDirDeriv (hΩ : IsOpen Ω) (hu : InBD Ω u) (ξ : E n) :
    HasDirDeriv ⟨Ω, hΩ⟩ (fun x ↦ ⟪u x, ξ⟫) ξ (strainMeasure Ω u)
      (fun x ↦ quad (strainPolar Ω u x) ξ) :=
  have := hu.isFiniteMeasure
  (hu.inBDloc.isStrain_strainPolar hΩ).hasDirDeriv hΩ hu.1 ξ

/-! ### The slicing theorem -/

section Slicing

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [SFinite (volume : Measure W)] {Φ : (W × ℝ) ≃L[ℝ] E n}
  (hΦ : MeasurePreserving Φ (volume : Measure (W × ℝ)) volume)

include hΦ

/-- **Almost every slice of a field of bounded deformation is a `BV` function of one variable.** -/
theorem InBD.ae_memBV_slice (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u) :
    ∀ᵐ y, MemBV (sliceOpens Φ ⟨Ω, hΩ⟩ y) (slice Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y) :=
  (hu.hasDirDeriv hΩ _).ae_memBV_slice hΦ (hum.inner measurable_const)

/-- **Disintegration of `⟨Eu ξ, ξ⟩`**: `⟨Eu ξ, ξ⟩(B) = ∫ Du^ξ_y(B^ξ_y) dy` for Borel sets `B`. -/
theorem InBD.integral_slice_deriv (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u)
    {B : Set (E n)} (hB : MeasurableSet B) :
    Integrable (fun y : W ↦ ∫ t in {t | Φ (y, t) ∈ B},
        sliceSign ⟨Ω, hΩ⟩ Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y t
          ∂(sliceVar ⟨Ω, hΩ⟩ Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y)) ∧
      ∫ y : W, ∫ t in {t | Φ (y, t) ∈ B}, sliceSign ⟨Ω, hΩ⟩ Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y t
          ∂(sliceVar ⟨Ω, hΩ⟩ Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y) =
        ∫ z in B, quad (strainPolar Ω u z) (sliceDir Φ) ∂(strainMeasure Ω u) :=
  (hu.hasDirDeriv hΩ _).integral_slice_deriv hΦ (hum.inner measurable_const) hB

/-- **The sign of the derivative of the slices**: for a.e. `y`, the polar density of `Du^ξ_y` is
the sign of `⟨σ ξ, ξ⟩` along the slice (with `sign 0 = 1`). -/
theorem InBD.ae_sliceSign_eq (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u) :
    ∀ᵐ y : W, ∀ᵐ t ∂(sliceVar ⟨Ω, hΩ⟩ Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y),
      sliceSign ⟨Ω, hΩ⟩ Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y t =
        if 0 ≤ quad (strainPolar Ω u (Φ (y, t))) (sliceDir Φ) then 1 else -1 :=
  HasDirDeriv.ae_sliceSign_eq (s := fun x ↦ quad (strainPolar Ω u x) (sliceDir Φ)) hΦ
    (hum.inner measurable_const) (hu.hasDirDeriv hΩ (sliceDir Φ))

/-- **Disintegration of `|⟨Eu ξ, ξ⟩|`**: `∫_B |⟨σ ξ, ξ⟩| d|Eu| = ∫ |Du^ξ_y|(B^ξ_y) dy`. -/
theorem InBD.lintegral_sliceVar (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u)
    {B : Set (E n)} (hB : MeasurableSet B) :
    AEMeasurable (fun y : W ↦
        sliceVar ⟨Ω, hΩ⟩ Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y {t | Φ (y, t) ∈ B}) ∧
      ∫⁻ y : W, sliceVar ⟨Ω, hΩ⟩ Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y {t | Φ (y, t) ∈ B} =
        ∫⁻ z in B, ‖quad (strainPolar Ω u z) (sliceDir Φ)‖ₑ ∂(strainMeasure Ω u) :=
  (hu.hasDirDeriv hΩ _).lintegral_sliceVar hΦ (hum.inner measurable_const) hB

/-- `∫ V(u^ξ_y, Ω^ξ_y) dy = |⟨Eu ξ, ξ⟩|(Ω)`. -/
theorem InBD.lintegral_variation_slice (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u) :
    ∫⁻ y : W, variation (sliceOpens Φ ⟨Ω, hΩ⟩ y) (slice Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y) =
      ∫⁻ z, ‖quad (strainPolar Ω u z) (sliceDir Φ)‖ₑ ∂(strainMeasure Ω u) :=
  (hu.hasDirDeriv hΩ _).lintegral_variation_slice hΦ (hum.inner measurable_const)

/-- `∫ V(u^ξ_y, Ω^ξ_y) dy ≤ |ξ|² |Eu|(Ω)`. -/
theorem InBD.lintegral_variation_slice_le (hΩ : IsOpen Ω) (hum : Measurable u) (hu : InBD Ω u) :
    ∫⁻ y : W, variation (sliceOpens Φ ⟨Ω, hΩ⟩ y) (slice Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y) ≤
      ENNReal.ofReal (‖sliceDir Φ‖ ^ 2) * strainMeasure Ω u univ := by
  rw [hu.lintegral_variation_slice hΦ hΩ hum, ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [(hu.inBDloc.isStrain_strainPolar hΩ).norm_eq_one] with z hz
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (by simpa [hz] using abs_quad_le (strainPolar Ω u z) (sliceDir Φ))

end Slicing

end BD
