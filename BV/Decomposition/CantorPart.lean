/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.ApproxLimit
import BV.Decomposition.W11

/-!
# The Cantor part of `Df` and the space `SBV`

For `f ∈ BV(Ω)` let `S_f ⊆ Ω` be the set of points where `f` has no approximate limit
(`approxDiscSet`, `f` extended by zero). We split the singular part `D^s f` into

* the *Cantor part* `D^c f := D^s f ⌊ (Ω \ S_f)`, and
* the part `D^d f := D^s f ⌊ S_f` living on the approximate discontinuity set. (By the
  Federer–Vol'pert theorem, proved in `BV/Fine` and `BV/Chain/FedererVolpert`, this is the jump
  part `D^j f = (f⁺ - f⁻) ν H^{n-1}⌊J_f`.)

`f` is a *special function of bounded variation* (`IsSBV`) if `D^c f = 0`.

## Main declarations

* `approxDiscSetIn Ω f : Set Ω`: the set `S_f`.
* `derivCantor Ω f`, `derivDisc Ω f`; `derivSing_eq_derivCantor_add_derivDisc`.
* `IsSBV Ω f`, `IsSBV.of_derivSing_eq_zero`, `IsW11.isSBV` (`W^{1,1} ⊆ SBV`).
-/

open MeasureTheory Distribution TopologicalSpace Set
open scoped Distributions ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

variable (Ω) in
/-- The approximate discontinuity set of `f` inside `Ω` (with `f` extended by zero). -/
def approxDiscSetIn (f : E → ℝ) : Set Ω :=
  Subtype.val ⁻¹' approxDiscSet ((Ω : Set E).indicator f)

theorem MemBV.measurableSet_approxDiscSetIn {f : E → ℝ} (hf : MemBV Ω f) :
    MeasurableSet (approxDiscSetIn Ω f) :=
  (measurableSet_approxDiscSet
    ((integrable_indicator_iff Ω.isOpen.measurableSet).2 hf.1)).preimage measurable_subtype_coe

variable (Ω) in
/-- The Cantor part `D^c f := D^s f ⌊ (Ω \ S_f)`. -/
def derivCantor (f : E → ℝ) : VectorMeasure Ω (E →L[ℝ] ℝ) :=
  (derivSing Ω f).restrict (approxDiscSetIn Ω f)ᶜ

variable (Ω) in
/-- The part `D^d f := D^s f ⌊ S_f` of the singular part on the approximate discontinuity
set (the jump part, by Federer–Vol'pert). -/
def derivDisc (f : E → ℝ) : VectorMeasure Ω (E →L[ℝ] ℝ) :=
  (derivSing Ω f).restrict (approxDiscSetIn Ω f)

theorem MemBV.derivSing_eq_derivCantor_add_derivDisc {f : E → ℝ} (hf : MemBV Ω f) :
    derivSing Ω f = derivCantor Ω f + derivDisc Ω f := by
  have := VectorMeasure.restrict_add_restrict_compl (v := derivSing Ω f)
    hf.measurableSet_approxDiscSetIn.compl
  rw [compl_compl] at this
  exact this.symm

variable (Ω) in
/-- **Special functions of bounded variation**: `f ∈ BV(Ω)` with vanishing Cantor part. -/
def IsSBV (f : E → ℝ) : Prop := MemBV Ω f ∧ derivCantor Ω f = 0

omit [(volume : Measure E).IsAddHaarMeasure] in
theorem IsSBV.memBV {f : E → ℝ} (hf : IsSBV Ω f) : MemBV Ω f := hf.1

omit [(volume : Measure E).IsAddHaarMeasure] in
theorem IsSBV.of_derivSing_eq_zero {f : E → ℝ} (hf : MemBV Ω f) (h : derivSing Ω f = 0) :
    IsSBV Ω f :=
  ⟨hf, by simp [derivCantor, h]⟩

theorem MemBV.isSBV_iff {f : E → ℝ} (hf : MemBV Ω f) :
    IsSBV Ω f ↔ (derivSing Ω f).variation (V := E →L[ℝ] ℝ) (approxDiscSetIn Ω f)ᶜ = 0 := by
  have hS := hf.measurableSet_approxDiscSetIn.compl
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hf, ?_⟩⟩
  · have := congrArg (fun m : VectorMeasure Ω (E →L[ℝ] ℝ) ↦ m.variation (V := E →L[ℝ] ℝ) univ) h
    simpa [derivCantor, VectorMeasure.variation_restrict hS] using this
  · rw [derivCantor, ← VectorMeasure.variation_eq_zero (V := E →L[ℝ] ℝ),
      VectorMeasure.variation_restrict hS]
    simpa using h

theorem MemBV.variation_derivCantor_compl {f : E → ℝ} (hf : MemBV Ω f) :
    (derivCantor Ω f).variation (V := E →L[ℝ] ℝ) (approxDiscSetIn Ω f) = 0 := by
  rw [derivCantor, VectorMeasure.variation_restrict hf.measurableSet_approxDiscSetIn.compl]
  simp [Measure.restrict_apply hf.measurableSet_approxDiscSetIn]

theorem MemBV.variation_derivDisc_compl {f : E → ℝ} (hf : MemBV Ω f) :
    (derivDisc Ω f).variation (V := E →L[ℝ] ℝ) (approxDiscSetIn Ω f)ᶜ = 0 := by
  rw [derivDisc, VectorMeasure.variation_restrict hf.measurableSet_approxDiscSetIn]
  simp [Measure.restrict_apply hf.measurableSet_approxDiscSetIn.compl]

/-- `|D^s f| = |D^c f| + |D^d f|`. -/
theorem MemBV.variation_derivSing_eq {f : E → ℝ} (hf : MemBV Ω f) :
    (derivSing Ω f).variation (V := E →L[ℝ] ℝ) =
      (derivCantor Ω f).variation (V := E →L[ℝ] ℝ) +
        (derivDisc Ω f).variation (V := E →L[ℝ] ℝ) := by
  conv_lhs => rw [hf.derivSing_eq_derivCantor_add_derivDisc]
  exact variation_add_of_null hf.measurableSet_approxDiscSetIn hf.variation_derivCantor_compl
    hf.variation_derivDisc_compl

/-- **Decomposition of the total variation**: `|Df| = |∇f| dx + |D^c f| + |D^d f|`. -/
theorem MemBV.totalVariation_eq_add_add {f : E → ℝ} (hf : MemBV Ω f) :
    totalVariation Ω f = (Opens.leb Ω).withDensity (fun x ↦ ‖derivDensity Ω f x‖ₑ) +
      (derivCantor Ω f).variation (V := E →L[ℝ] ℝ) +
        (derivDisc Ω f).variation (V := E →L[ℝ] ℝ) := by
  rw [totalVariation_eq_add, hf.variation_derivSing_eq, add_assoc]

/-- **`W^{1,1}(Ω) ⊆ SBV(Ω)`.** -/
theorem IsW11.isSBV {f : E → ℝ} (hf : IsW11 Ω f) : IsSBV Ω f :=
  IsSBV.of_derivSing_eq_zero hf.memBV hf.derivSing_eq_zero

end BV
