/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Decomposition.PolarDecomp
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Covering.Differentiation

/-!
# The reduced boundary

For `f ∈ BV(Ω)`, the *reduced boundary* `∂*f` consists of the points `x ∈ Ω` such that
`|Df|(B_r(x)) > 0` for all `r > 0` and `Df(B_r(x)) / |Df|(B_r(x))` converges, as `r → 0`, to a
dual vector `ν_f(x)` of norm one. (For `f = 1_E` the *outer* normal is `-ν_f`.)

By Besicovitch differentiation (Lebesgue points of `ν` with respect to `|Df|`), `|Df|`-a.e.
point lies in the reduced boundary.

## Main declarations

* `varMeasure Ω f`, `derivOn Ω f`, `varPush Ω f`: `|Df|(B)`, `Df(B)` and `|Df|` as a measure on `E`.
* `reducedBoundary Ω f`, `reducedNormal Ω f`: `∂*f` and the normal `ν_f`.
* `MemBV.ae_mem_reducedBoundary`: `|Df|`-a.e. point lies in `∂*f`.
* `MemBV.ae_reducedNormal_eq_polarDensity`: `ν_f` is the polar density of `Df`, `|Df|`-a.e.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

variable (Ω) in
/-- `|Df|(B)` for a set `B ⊆ E` (the part of `B` inside `Ω`). -/
def varMeasure (f : E → ℝ) (B : Set E) : ℝ≥0∞ := totalVariation Ω f (Subtype.val ⁻¹' B)

variable (Ω) in
/-- `Df(B)` for a set `B ⊆ E`. -/
def derivOn (f : E → ℝ) (B : Set E) : E →L[ℝ] ℝ := derivMeasure Ω f (Subtype.val ⁻¹' B)

variable (Ω) in
/-- The reduced boundary of a function of bounded variation. -/
def reducedBoundary (f : E → ℝ) : Set E :=
  {x | x ∈ Ω ∧ (∀ r > 0, 0 < varMeasure Ω f (ball x r)) ∧ ∃ ν : E →L[ℝ] ℝ, ‖ν‖ = 1 ∧
    Tendsto (fun r : ℝ ↦ (varMeasure Ω f (ball x r)).toReal⁻¹ • derivOn Ω f (ball x r))
      (𝓝[>] 0) (𝓝 ν)}

variable (Ω) in
/-- The generalized normal at a point of the reduced boundary (junk elsewhere). -/
def reducedNormal (f : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  open Classical in
  if h : x ∈ reducedBoundary Ω f then h.2.2.choose else 0

section Aux

variable (Ω) in
/-- The total variation measure `|Df|`, pushed forward to `E`. -/
def varPush (f : E → ℝ) : Measure E := (totalVariation Ω f).map Subtype.val

instance (f : E → ℝ) : IsFiniteMeasure (varPush Ω f) := by
  unfold varPush; infer_instance

theorem measurableEmbedding_val : MeasurableEmbedding (Subtype.val : Ω → E) :=
  MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet

theorem varMeasure_eq_varPush (f : E → ℝ) {B : Set E} (hB : MeasurableSet B) :
    varMeasure Ω f B = varPush Ω f B := by
  rw [varPush, Measure.map_apply measurable_subtype_coe hB]; rfl

variable (Ω) in
/-- The polar density extended by zero to `E`. -/
def polarExt (f : E → ℝ) : E → (E →L[ℝ] ℝ) := Function.extend Subtype.val (polarDensity Ω f) 0

theorem polarExt_coe (f : E → ℝ) (x : Ω) : polarExt Ω f x = polarDensity Ω f x :=
  Subtype.val_injective.extend_apply _ _ _

theorem MemBV.measurable_polarExt {f : E → ℝ} (hf : MemBV Ω f) : Measurable (polarExt Ω f) :=
  measurableEmbedding_val.measurable_extend hf.polarDensity_spec.1 measurable_const

theorem MemBV.ae_norm_polarExt {f : E → ℝ} (hf : MemBV Ω f) :
    ∀ᵐ y ∂(varPush Ω f), ‖polarExt Ω f y‖ = 1 := by
  refine (measurableEmbedding_val.ae_map_iff (p := fun y ↦ ‖polarExt Ω f y‖ = 1)).2 ?_
  filter_upwards [hf.polarDensity_spec.2.1] with x hx
  rwa [polarExt_coe]

theorem MemBV.integrable_polarExt {f : E → ℝ} (hf : MemBV Ω f) :
    Integrable (polarExt Ω f) (varPush Ω f) :=
  Integrable.of_bound hf.measurable_polarExt.aestronglyMeasurable 1
    (hf.ae_norm_polarExt.mono fun _ hy ↦ hy.le)

theorem MemBV.derivOn_eq_integral {f : E → ℝ} (hf : MemBV Ω f) {B : Set E} (hB : MeasurableSet B) :
    derivOn Ω f B = ∫ y in B, polarExt Ω f y ∂(varPush Ω f) := by
  ext v
  rw [ContinuousLinearMap.integral_apply hf.integrable_polarExt.restrict v]
  have h1 : derivOn Ω f B v = lineDerivMeasure Ω f v (Subtype.val ⁻¹' B) := rfl
  rw [h1, hf.polarDensity_spec.2.2 v (measurable_subtype_coe hB), varPush,
    measurableEmbedding_val.setIntegral_map (fun y ↦ polarExt Ω f y v) B]
  refine setIntegral_congr_fun (measurable_subtype_coe hB) fun x _ ↦ ?_
  simp [polarExt_coe]

theorem lintegral_ball_le_of_closedBall {ρ : Measure E} [IsFiniteMeasure ρ] (g : E → ℝ≥0∞)
    (_hg : Measurable g) {x : E} {r : ℝ} (hr : 0 < r) {c : ℝ≥0∞}
    (h : ∀ s, 0 < s → s < r → ∫⁻ y in closedBall x s, g y ∂ρ ≤ c * ρ (closedBall x s)) :
    ∫⁻ y in ball x r, g y ∂ρ ≤ c * ρ (ball x r) := by
  set s : ℕ → ℝ := fun n ↦ r * (1 - 1 / ((n : ℝ) + 2)) with hs
  have hs0 : ∀ n, 0 < s n := fun n ↦ by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hs]; exact mul_pos hr (by linarith)
  have hsr : ∀ n, s n < r := fun n ↦ by
    simp only [hs]
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hmono : Monotone fun n ↦ closedBall x (s n) := fun m n hmn ↦ by
    refine closedBall_subset_closedBall ?_
    simp only [hs]
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    nlinarith
  have hU : ⋃ n, closedBall x (s n) = ball x r := by
    refine subset_antisymm (iUnion_subset fun n ↦ closedBall_subset_ball (hsr n)) fun y hy ↦ ?_
    rw [mem_ball] at hy
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist y x))
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [mem_closedBall]
    have hd : 0 < r - dist y x := by linarith
    have h1 : r / (r - dist y x) < (n : ℝ) + 2 := by linarith
    rw [div_lt_iff₀ hd] at h1
    simp only [hs]
    have : r * (1 / ((n : ℝ) + 2)) < r - dist y x := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hm : ∀ n, MeasurableSet (closedBall x (s n)) := fun n ↦ measurableSet_closedBall
  have key : ∀ A : Set E, MeasurableSet A → ∫⁻ y in A, g y ∂ρ = (ρ.withDensity g) A :=
    fun A hA ↦ (withDensity_apply g hA).symm
  rw [key _ measurableSet_ball, ← hU, Monotone.measure_iUnion hmono]
  refine iSup_le fun n ↦ ?_
  rw [← key _ (hm n)]
  exact (h _ (hs0 n) (hsr n)).trans (by
    gcongr
    exact subset_iUnion (fun n ↦ closedBall x (s n)) n)

theorem tendsto_average_ball {ρ : Measure E} [IsFiniteMeasure ρ] {g : E → E →L[ℝ] ℝ}
    (hgm : Measurable g) (hg : Integrable g ρ) {x : E} (hpos : ∀ r > 0, 0 < ρ (ball x r))
    (hA : Tendsto (fun r ↦ (∫⁻ y in closedBall x r, ‖g y - g x‖ₑ ∂ρ) / ρ (closedBall x r))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ (ρ (ball x r)).toReal⁻¹ • ∫ y in ball x r, g y ∂ρ) (𝓝[>] 0)
      (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := ENNReal.tendsto_nhds_zero.1 hA (ENNReal.ofReal (ε / 2)) (by simpa using half_pos hε)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  filter_upwards [Ioo_mem_nhdsGT hu] with r hr
  have hr0 : 0 < r := hr.1
  have hK : ∀ s, 0 < s → s < r → ∫⁻ y in closedBall x s, ‖g y - g x‖ₑ ∂ρ ≤
      ENNReal.ofReal (ε / 2) * ρ (closedBall x s) := by
    intro s hs0 hsr
    have hmem : s ∈ {r | (∫⁻ y in closedBall x r, ‖g y - g x‖ₑ ∂ρ) / ρ (closedBall x r) ≤
        ENNReal.ofReal (ε / 2)} := hsub ⟨hs0, hsr.trans hr.2⟩
    have hpos' : ρ (closedBall x s) ≠ 0 :=
      (lt_of_lt_of_le (hpos s hs0) (measure_mono ball_subset_closedBall)).ne'
    exact (ENNReal.div_le_iff hpos' (measure_ne_top _ _)).1 hmem
  have hL := lintegral_ball_le_of_closedBall (ρ := ρ) (fun y ↦ ‖g y - g x‖ₑ)
    ((hgm.sub measurable_const).eNorm) hr0 hK
  set B := ball x r with hB
  have hBpos : 0 < (ρ B).toReal := ENNReal.toReal_pos (hpos r hr0).ne' (measure_ne_top _ _)
  have hint : Integrable (fun y ↦ g y - g x) (ρ.restrict B) :=
    hg.restrict.sub (integrable_const _)
  have e : (ρ B).toReal⁻¹ • (∫ y in B, g y ∂ρ) - g x =
      (ρ B).toReal⁻¹ • ∫ y in B, (g y - g x) ∂ρ := by
    rw [integral_sub hg.restrict (integrable_const _), setIntegral_const, smul_sub,
      measureReal_def, inv_smul_smul₀ hBpos.ne']
  rw [dist_eq_norm, e, norm_smul, norm_inv, Real.norm_of_nonneg hBpos.le]
  have h2 : ‖∫ y in B, (g y - g x) ∂ρ‖ ≤ ε / 2 * (ρ B).toReal := by
    calc ‖∫ y in B, (g y - g x) ∂ρ‖ ≤ ∫ y in B, ‖g y - g x‖ ∂ρ := norm_integral_le_integral_norm _
      _ = (∫⁻ y in B, ‖g y - g x‖ₑ ∂ρ).toReal :=
          integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable
      _ ≤ (ENNReal.ofReal (ε / 2) * ρ B).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hL
      _ = ε / 2 * (ρ B).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  calc (ρ B).toReal⁻¹ * ‖∫ y in B, (g y - g x) ∂ρ‖ ≤ (ρ B).toReal⁻¹ * (ε / 2 * (ρ B).toReal) := by
        gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end Aux

theorem tendsto_reducedNormal {f : E → ℝ} {x : E} (hx : x ∈ reducedBoundary Ω f) :
    Tendsto (fun r : ℝ ↦ (varMeasure Ω f (ball x r)).toReal⁻¹ • derivOn Ω f (ball x r))
      (𝓝[>] 0) (𝓝 (reducedNormal Ω f x)) := by
  have h : x ∈ reducedBoundary Ω f := hx
  unfold reducedNormal
  rw [dite_eq_left h]
  exact h.2.2.choose_spec.2

theorem norm_reducedNormal {f : E → ℝ} {x : E} (hx : x ∈ reducedBoundary Ω f) :
    ‖reducedNormal Ω f x‖ = 1 := by
  have h : x ∈ reducedBoundary Ω f := hx
  unfold reducedNormal
  rw [dite_eq_left h]
  exact h.2.2.choose_spec.1

/-- The pointwise statement behind the a.e. results, on `E`. -/
theorem MemBV.ae_mem_reducedBoundary_varPush {f : E → ℝ} (hf : MemBV Ω f) :
    ∀ᵐ y ∂(varPush Ω f), y ∈ reducedBoundary Ω f ∧ reducedNormal Ω f y = polarExt Ω f y := by
  set ρ := varPush Ω f with hρ
  have hloc : LocallyIntegrable (polarExt Ω f) ρ := hf.integrable_polarExt.locallyIntegrable
  have hA := (Besicovitch.vitaliFamily ρ).ae_tendsto_lintegral_eNorm_sub_div hloc
  have hΩ : ∀ᵐ y ∂ρ, y ∈ (Ω : Set E) :=
    measurableEmbedding_val.ae_map_iff (p := fun y ↦ y ∈ (Ω : Set E)) |>.2
      (ae_of_all _ fun x ↦ x.2)
  filter_upwards [hA, Measure.support_mem_ae (μ := ρ), hΩ, hf.ae_norm_polarExt] with y hy hs hyΩ hn
  have hpos : ∀ r > 0, 0 < ρ (ball y r) := fun r hr ↦
    (Measure.mem_support_iff_forall y).1 hs _ (ball_mem_nhds y hr)
  have hy' := hy.comp (Besicovitch.tendsto_filterAt ρ y)
  have hT := tendsto_average_ball hf.measurable_polarExt hf.integrable_polarExt hpos hy'
  have hT' : Tendsto (fun r : ℝ ↦ (varMeasure Ω f (ball y r)).toReal⁻¹ • derivOn Ω f (ball y r))
      (𝓝[>] 0) (𝓝 (polarExt Ω f y)) := by
    refine hT.congr fun r ↦ ?_
    rw [varMeasure_eq_varPush f measurableSet_ball, hf.derivOn_eq_integral measurableSet_ball]
  have hmem : y ∈ reducedBoundary Ω f :=
    ⟨hyΩ, fun r hr ↦ by rw [varMeasure_eq_varPush f measurableSet_ball]; exact hpos r hr,
      polarExt Ω f y, hn, hT'⟩
  exact ⟨hmem, tendsto_nhds_unique (tendsto_reducedNormal hmem) hT'⟩

/-- `|Df|`-almost every point lies in the reduced boundary. -/
theorem MemBV.ae_mem_reducedBoundary {f : E → ℝ} (hf : MemBV Ω f) :
    ∀ᵐ x : Ω ∂(totalVariation Ω f), (x : E) ∈ reducedBoundary Ω f :=
  (measurableEmbedding_val.ae_map_iff (p := fun y ↦ y ∈ reducedBoundary Ω f)).1
    (hf.ae_mem_reducedBoundary_varPush.mono fun _ h ↦ h.1)

/-- Along the reduced boundary the normal is the polar density `|Df|`-a.e. -/
theorem MemBV.ae_reducedNormal_eq_polarDensity {f : E → ℝ} (hf : MemBV Ω f) :
    ∀ᵐ x : Ω ∂(totalVariation Ω f), reducedNormal Ω f x = polarDensity Ω f x := by
  have := (measurableEmbedding_val.ae_map_iff
    (p := fun y ↦ reducedNormal Ω f y = polarExt Ω f y)).1
    (hf.ae_mem_reducedBoundary_varPush.mono fun _ h ↦ h.2)
  filter_upwards [this] with x hx
  rwa [polarExt_coe] at hx

end BV
