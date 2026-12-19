/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.BesicovitchFederer.Directions
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Measurability of the cone densities

Mattila leaves the measurability questions in Lemma 18.7 to the reader. Here: for `ℋ^m(A) < ∞` the
cone density `(a, w) ↦ upperConeDensity m A a (dirVec J e w) δ` is Borel (as `⨅ₖ` of lower
semicontinuous functions).

## Main declarations

* `lowerSemicontinuous_measure_of_isOpen`: `x ↦ μ (U x)` is lower semicontinuous if
  `{(x, y) | y ∈ U x}` is open and `μ` is finite.
* `lowerSemicontinuous_coneDensity`: the cone density at a fixed scale is lower semicontinuous.
* `measurable_upperConeDensity`.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

namespace BV

/-- The measure of an open set depending openly on a parameter is lower semicontinuous. -/
theorem lowerSemicontinuous_measure_of_isOpen {X : Type*} [TopologicalSpace X] (μ : Measure E)
    [IsFiniteMeasure μ] {U : X → Set E} (hU : IsOpen {p : X × E | p.2 ∈ U p.1}) :
    LowerSemicontinuous fun x ↦ μ (U x) := by
  intro x y hy
  have hUx : IsOpen (U x) := hU.preimage (Continuous.prodMk_right x)
  obtain ⟨K, hKU, hK, hyK⟩ :=
    hUx.measurableSet.exists_lt_isCompact_of_ne_top (measure_ne_top μ _) hy
  obtain ⟨u, V, hu, -, hxu, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hU
    (fun p hp ↦ by
      rcases p with ⟨x', z⟩
      obtain ⟨hx', hz⟩ := hp
      obtain rfl : x' = x := hx'
      exact hKU hz)
  filter_upwards [hu.mem_nhds (hxu rfl)] with x' hx'
  refine hyK.trans_le (measure_mono fun z hz ↦ ?_)
  have : (x', z) ∈ {p : X × E | p.2 ∈ U p.1} := huv (mk_mem_prod hx' (hKv hz))
  exact this

variable {J : W →ₗᵢ[ℝ] E} {e : E} (hJ : range J = ((ℝ ∙ e)ᗮ : Set E)) (he : ‖e‖ = 1)
include hJ he

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W] [BorelSpace W] in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem continuous_projOrth_dirVec :
    Continuous fun p : W × E ↦ projOrth (dirVec J e p.1) p.2 := by
  have hd : Continuous fun p : W × E ↦ dirVec J e p.1 :=
    (J.continuous.comp continuous_fst).add continuous_const
  have heq : (fun p : W × E ↦ projOrth (dirVec J e p.1) p.2) = fun p ↦
      p.2 - (⟪dirVec J e p.1, p.2⟫ / ‖dirVec J e p.1‖ ^ 2) • dirVec J e p.1 :=
    funext fun p ↦ projOrth_apply _ _
  have hi : Continuous fun p : W × E ↦ ⟪dirVec J e p.1, p.2⟫ := hd.inner continuous_snd
  have hn : Continuous fun p : W × E ↦ ‖dirVec J e p.1‖ ^ 2 := hd.norm.pow 2
  have hq : Continuous fun p : W × E ↦ ⟪dirVec J e p.1, p.2⟫ / ‖dirVec J e p.1‖ ^ 2 :=
    hi.div hn fun p ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (dirVec_ne_zero hJ he p.1))
  rw [heq]
  exact continuous_snd.sub (hq.smul hd)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W] [BorelSpace W] in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem isOpen_setOf_mem_cone (r s : ℝ) :
    IsOpen {p : (E × W) × E | p.2 ∈ cone p.1.1 r (dirVec J e p.1.2) s} := by
  have hd : Continuous fun p : (E × W) × E ↦ p.2 - p.1.1 :=
    continuous_snd.sub continuous_fst.fst
  have h1 : Continuous fun p : (E × W) × E ↦ ‖p.2 - p.1.1‖ := continuous_norm.comp hd
  have h2 : Continuous fun p : (E × W) × E ↦ projOrth (dirVec J e p.1.2) (p.2 - p.1.1) :=
    (continuous_projOrth_dirVec hJ he).comp (f := fun p : (E × W) × E ↦ (p.1.2, p.2 - p.1.1))
      (continuous_fst.snd.prodMk hd)
  change IsOpen ({p : (E × W) × E | ‖p.2 - p.1.1‖ < r} ∩
    {p | ‖projOrth (dirVec J e p.1.2) (p.2 - p.1.1)‖ < s * ‖p.2 - p.1.1‖})
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2.norm (continuous_const.mul h1))

variable {m : ℕ} {A : Set E} (hfin : μH[(m : ℝ)] A ≠ ⊤)
include hfin

omit [MeasurableSpace W] [BorelSpace W] in
omit [FiniteDimensional ℝ W] in
theorem lowerSemicontinuous_measure_cone (r s : ℝ) :
    LowerSemicontinuous fun p : E × W ↦ μH[(m : ℝ)] (A ∩ cone p.1 r (dirVec J e p.2) s) := by
  have : IsFiniteMeasure ((μH[(m : ℝ)] : Measure E).restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have h := lowerSemicontinuous_measure_of_isOpen ((μH[(m : ℝ)] : Measure E).restrict A)
    (U := fun p : E × W ↦ cone p.1 r (dirVec J e p.2) s) (isOpen_setOf_mem_cone hJ he r s)
  have heq : (fun p : E × W ↦ μH[(m : ℝ)] (A ∩ cone p.1 r (dirVec J e p.2) s)) =
      fun p ↦ ((μH[(m : ℝ)] : Measure E).restrict A) (cone p.1 r (dirVec J e p.2) s) := by
    ext p
    rw [Measure.restrict_apply (isOpen_cone _ _ _ _).measurableSet, inter_comm]
  rw [heq]
  exact h

omit [MeasurableSpace W] [BorelSpace W] in
omit [FiniteDimensional ℝ W] in
theorem lowerSemicontinuous_coneDensity (δ : ℝ) {s : ℝ} (hs : 0 < s) :
    LowerSemicontinuous fun p : E × W ↦ coneDensity m A p.1 (dirVec J e p.2) δ s := by
  unfold coneDensity
  refine lowerSemicontinuous_biSup fun r hr ↦ ?_
  have hc : (ENNReal.ofReal (r * s) ^ m)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (pow_ne_zero _ (ENNReal.ofReal_pos.2 (mul_pos hr.1 hs)).ne')
  simp only [div_eq_mul_inv]
  exact (ENNReal.continuous_mul_const hc).comp_lowerSemicontinuous
    (lowerSemicontinuous_measure_cone hJ he hfin r s) fun a b hab ↦ mul_le_mul_left hab _

/-- The cone density is a Borel function of the point and of the direction. -/
theorem measurable_upperConeDensity (δ : ℝ) :
    Measurable fun p : E × W ↦ upperConeDensity m A p.1 (dirVec J e p.2) δ := by
  have hb : (𝓝[>] (0 : ℝ)).HasBasis (fun _ : ℕ ↦ True) fun k ↦ Ioo 0 (1 / ((k : ℝ) + 1)) :=
    (nhdsGT_basis (0 : ℝ)).to_hasBasis
      (fun ε hε ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt hε
        ⟨k, trivial, Ioo_subset_Ioo_right hk.le⟩)
      fun k _ ↦ ⟨1 / ((k : ℝ) + 1), by positivity, subset_rfl⟩
  have : (fun p : E × W ↦ upperConeDensity m A p.1 (dirVec J e p.2) δ) = fun p ↦
      ⨅ k : ℕ, ⨆ s ∈ Ioo 0 (1 / ((k : ℝ) + 1)), coneDensity m A p.1 (dirVec J e p.2) δ s := by
    ext p
    rw [upperConeDensity, hb.limsup_eq_iInf_iSup]
    simp
  rw [this]
  exact Measurable.iInf fun k ↦ (lowerSemicontinuous_biSup fun s hs ↦
    lowerSemicontinuous_coneDensity hJ he hfin δ hs.1).measurable

end BV
