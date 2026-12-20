/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Trace.Directional

/-!
# Traces of `BD_loc` fields on a Lipschitz graph

Let `Γ = lipGraph e g`, `U⁺ = {h > 0}`, `U⁻ = {h < 0}` (`h = graphHeight e g`), and let
`u ∈ BD_loc(Ω)`. The one-sided traces `γ^± = sideTrace u U^±` are the limits of the averages of `u`
over `B_{1/k}(x) ∩ U^±`; on `Ω` they agree with strongly measurable functions. At `ℋ^{n-1}`-a.e.
`x ∈ Γ ∩ Ω`, `γ^±(x)` are the limits in mean of `u` on the two sides (`SideLimit`) and on the half
balls with normals `±ν_Γ(x)` (`MeanLimit`), where `ν_Γ = graphNormal e g`.

## Proof

For a transversal unit vector `ξ`, `u·ξ` has one-sided limits `ℋ^{n-1}`-a.e. on `Γ ∩ Ω`
(`IsStrain.sideLimit_inner`). A countable set of transversal directions contains a basis
(`exists_transversal_directions`), so the vector limits exist
(`exists_sideLimit_of_linearIndependent`); they are limits of averages, since both sides have
positive lower density (`exists_lowerDensity_side`). At differentiability points of `h`, which are
`ℋ^{n-1}`-almost all, `Γ` is flat and the side limits are limits on half balls
(`SideLimit.meanLimit_halfBall`).

## Main declarations

* `exists_transversal_directions`: a countable set of transversal unit vectors containing a basis,
  on which symmetric quadratic forms are determined.
* `volume_lipGraph`: Lipschitz graphs are Lebesgue null.
* `sideTrace u S x`: the limit of the averages of `u` over `B_{1/(k+1)}(x) ∩ S`.
* `SideLimit.tendsto_setAverage`, `SideLimit.sideTrace_eq`: limits in mean are limits of averages.
* `stronglyMeasurable_sideTrace`, `exists_stronglyMeasurable_sideTrace`: measurability.
* `exists_lowerDensity_side`: the sides of `Γ` have positive lower density on `Γ`.
* `IsStrain.ae_sideLimit_sideTrace`, `InBDloc.ae_sideLimit_sideTrace`: the traces `γ^±` are
  one-sided limits and limits on half balls `ℋ^{n-1}`-a.e. on `Γ ∩ Ω`.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n}

/-! ### Transversal directions -/

theorem isOpen_setOf_isTransversal (e : E n) (L : ℝ≥0) :
    IsOpen {ξ : E n | BV.IsTransversal e L ξ} :=
  isOpen_lt (continuous_const.mul (BV.projOrth e).continuous.norm)
    (continuous_const.inner continuous_id)

theorem isTransversal_smul {e : E n} {L : ℝ≥0} {ξ : E n} (h : BV.IsTransversal e L ξ) {c : ℝ}
    (hc : 0 < c) : BV.IsTransversal e L (c • ξ) := by
  unfold BV.IsTransversal at *
  rw [map_smul, norm_smul, inner_smul_right, Real.norm_of_nonneg hc.le]
  nlinarith

theorem IsTransversal.ne_zero {e : E n} {L : ℝ≥0} {ξ : E n} (h : BV.IsTransversal e L ξ) :
    ξ ≠ 0 := by
  rintro rfl
  simp [BV.IsTransversal] at h

/-- A spanning set contains `n` linearly independent vectors. -/
theorem exists_linearIndependent_fin_subset {D : Set (E n)}
    (hD : Submodule.span ℝ D = ⊤) : ∃ b : Fin n → E n, LinearIndependent ℝ b ∧ ∀ i, b i ∈ D := by
  obtain ⟨B, hBD, hspan, hli⟩ := exists_linearIndependent ℝ D
  let bs : Basis B ℝ (E n) := Basis.mk hli (by rw [Subtype.range_coe, hspan, hD])
  let : Fintype B := FiniteDimensional.fintypeBasisIndex bs
  have hcard : Fintype.card B = n := by
    rw [← Module.finrank_eq_card_basis bs, finrank_euclideanSpace_fin]
  let eqv := Fintype.equivFinOfCardEq hcard
  exact ⟨fun i ↦ (eqv.symm i : E n), hli.comp _ eqv.symm.injective, fun i ↦ hBD (eqv.symm i).2⟩

/-- A set whose closure contains a nonempty open set spans. -/
theorem span_eq_top_of_subset_closure {D U : Set (E n)} (hU : IsOpen U) (hne : U.Nonempty)
    (hDU : U ⊆ closure D) : Submodule.span ℝ D = ⊤ := by
  refine Submodule.eq_top_of_nonempty_interior' _ (hne.mono (interior_maximal ?_ hU))
  exact hDU.trans (closure_minimal Submodule.subset_span
    (Submodule.span ℝ D).isClosed_of_finiteDimensional)

/-- A Lipschitz graph is Lebesgue null. -/
theorem volume_lipGraph (hn : 1 ≤ n) {e : E n} (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) : volume (BV.lipGraph e g) = 0 := by
  obtain ⟨J, hJ⟩ := BV.exists_isometry_orthogonal he (m := n - 1)
    (by rw [finrank_euclideanSpace_fin]; omega)
  have htr : BV.IsTransversal e L e := by
    simp [BV.IsTransversal, BV.projOrth_self, he]
  obtain ⟨Ψ, C, -, hΨ, -, hsign, -⟩ := BV.exists_graphChart he hg he htr J hJ
    (by rw [finrank_euclideanSpace, Fintype.card_fin, finrank_euclideanSpace_fin]; omega)
  rw [← hΨ.measure_preimage (BV.isClosed_lipGraph e hg.continuous).measurableSet.nullMeasurableSet]
  refine measure_mono_null (t := univ ×ˢ {0}) (fun p hp ↦ ?_) ?_
  · have h0 : BV.graphHeight e g (Ψ p) = 0 := hp
    have h1 := hsign p
    refine ⟨mem_univ _, ?_⟩
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact absurd (h1.2.2 h) (by rw [h0]; exact lt_irrefl 0)
    · exact h
    · exact absurd (h1.1.2 h) (by rw [h0]; exact lt_irrefl 0)
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- **Transversal directions**: a countable set `D` of transversal unit vectors that contains a
basis and on which symmetric matrices are determined by their quadratic forms. -/
theorem exists_transversal_directions {e : E n} (he : ‖e‖ = 1) (L : ℝ≥0) :
    ∃ D : Set (E n), D.Countable ∧ (∀ ξ ∈ D, ‖ξ‖ = 1 ∧ BV.IsTransversal e L ξ) ∧
      (∃ b : Fin n → E n, LinearIndependent ℝ b ∧ ∀ i, b i ∈ D) ∧
      ∀ M : Mat n, (∀ i j, M (i, j) = M (j, i)) → (∀ ξ ∈ D, quad M ξ = 0) → M = 0 := by
  set C := {ξ : E n | BV.IsTransversal e L ξ}
  have hC : IsOpen C := isOpen_setOf_isTransversal e L
  have heC : e ∈ C := by
    simp [C, BV.IsTransversal, BV.projOrth_self, he]
  set D := C ∩ range (TopologicalSpace.denseSeq (E n))
  have hCD : C ⊆ closure D :=
    (TopologicalSpace.denseRange_denseSeq (E n)).open_subset_closure_inter hC
  set Du := (fun ξ : E n ↦ ‖ξ‖⁻¹ • ξ) '' D
  have hDuc : Du.Countable := ((countable_range _).mono inter_subset_right).image _
  have hDu : ∀ ξ ∈ Du, ‖ξ‖ = 1 ∧ BV.IsTransversal e L ξ := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have h0 : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 (IsTransversal.ne_zero hξ.1)
    refine ⟨?_, isTransversal_smul hξ.1 (by positivity)⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have hDDu : ∀ ξ ∈ D, ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ) := fun ξ hξ ↦ by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (IsTransversal.ne_zero hξ.1)), one_smul]
  have hspan : Submodule.span ℝ Du = ⊤ := by
    refine eq_top_iff.2 ((span_eq_top_of_subset_closure hC ⟨e, heC⟩ hCD).symm.le.trans ?_)
    refine Submodule.span_le.2 fun ξ hξ ↦ ?_
    rw [hDDu ξ hξ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ξ, hξ, rfl⟩)
  refine ⟨Du, hDuc, hDu, exists_linearIndependent_fin_subset hspan, fun M hM hq ↦ ?_⟩
  have hD0 : D ⊆ {ξ | quad M ξ = 0} := fun ξ hξ ↦ by
    have := hq _ ⟨ξ, hξ, rfl⟩
    rw [mem_ofPred_eq, hDDu ξ hξ, quad_smul, this, mul_zero]
  exact quad_eq_zero_of_isOpen hM hC ⟨e, heC⟩ fun ξ hξ ↦
    closure_minimal hD0 (isClosed_eq (continuous_quad _) continuous_const) (hCD hξ)

/-! ### The traces -/

/-- The one-sided trace of `u` on the side `S` at `x`: the limit of the averages of `u` over
`B_{1/(k+1)}(x) ∩ S` (an arbitrary value if they do not converge). -/
def sideTrace (u : E n → E n) (S : Set (E n)) (x : E n) : E n :=
  limUnder atTop fun k : ℕ ↦ ⨍ y in ball x ((k : ℝ) + 1)⁻¹ ∩ S, u y

/-- **Limits in mean are limits of averages**, if `S` has positive lower density at `x`. -/
theorem SideLimit.tendsto_setAverage {S : Set (E n)} {x a : E n}
    (hf : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable u (volume.restrict (ball x r ∩ S)))
    (ha : SideLimit u S x a)
    (hS : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0,
      c * ENNReal.ofReal (r ^ n) ≤ volume (ball x r ∩ S)) :
    Tendsto (fun r ↦ ⨍ y in ball x r ∩ S, u y) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨c, hc, hS⟩ := hS
  rw [tendsto_iff_edist_tendsto_0]
  have hlim : Tendsto (fun r : ℝ ↦ c⁻¹ * ((∫⁻ y in ball x r ∩ S, ‖u y - a‖ₑ) /
      ENNReal.ofReal (r ^ n))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ha (Or.inr (ENNReal.inv_ne_top.2 hc.ne'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  have hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∫⁻ y in ball x r ∩ S, ‖u y - a‖ₑ) / ENNReal.ofReal (r ^ n) < 1 :=
    ha (Iio_mem_nhds zero_lt_one)
  filter_upwards [hS, hf, hfin, self_mem_nhdsWithin] with r hr hfr hr1 (hr0 : 0 < r)
  set s := ball x r ∩ S
  have hrn : ENNReal.ofReal (r ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hr0 n)).ne'
  have hs0 : volume s ≠ 0 := (lt_of_lt_of_le (ENNReal.mul_pos hc.ne' hrn) hr).ne'
  have hst : volume s ≠ ∞ := (measure_mono inter_subset_left).trans_lt measure_ball_lt_top |>.ne
  have hlt : ∫⁻ y in s, ‖u y - a‖ₑ < ∞ := by
    have := (ENNReal.div_lt_iff (Or.inl hrn) (Or.inl ENNReal.ofReal_ne_top)).1 hr1
    rw [one_mul] at this
    exact this.trans ENNReal.ofReal_lt_top
  have hca : IntegrableOn (fun _ ↦ a) s := integrableOn_const hst
  have hi : IntegrableOn (fun y ↦ u y - a) s := ⟨hfr.sub aestronglyMeasurable_const, hlt⟩
  have hu : IntegrableOn u s := by
    convert hi.add hca using 1
    ext y
    simp
  have e : (⨍ y in s, u y) - a = ⨍ y in s, (u y - a) := by
    change _ = ⨍ y in s, (u - fun _ ↦ a : E n → E n) y
    rw [setAverage_sub hu hca, setAverage_const hs0 hst]
  rw [eDist_eq_eNorm_sub, e, setAverage_eq, eNorm_smul]
  calc ‖(volume.real s)⁻¹‖ₑ * ‖∫ y in s, (u y - a)‖ₑ
      ≤ (volume s)⁻¹ * ∫⁻ y in s, ‖u y - a‖ₑ := by
        gcongr
        · rw [Real.eNorm_eq_ofReal (inv_nonneg.2 measureReal_nonneg), measureReal_def,
            ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hs0 hst), ENNReal.ofReal_toReal hst]
        · exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ (c * ENNReal.ofReal (r ^ n))⁻¹ * ∫⁻ y in s, ‖u y - a‖ₑ :=
        mul_le_mul_left (ENNReal.inv_le_inv.2 hr) _
    _ = c⁻¹ * ((∫⁻ y in s, ‖u y - a‖ₑ) / ENNReal.ofReal (r ^ n)) := by
        rw [ENNReal.mul_inv (Or.inl hc.ne') (Or.inr hrn), div_eq_mul_inv]
        ring

theorem tendsto_inv_add_one_nhdsGT :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ mem_Ioi.2 (by positivity)⟩
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- At a point where `u` has a limit in mean on `S`, and `S` has positive lower density, the
one-sided trace is this limit. -/
theorem SideLimit.sideTrace_eq {S : Set (E n)} {x a : E n}
    (hf : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable u (volume.restrict (ball x r ∩ S)))
    (ha : SideLimit u S x a)
    (hS : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0,
      c * ENNReal.ofReal (r ^ n) ≤ volume (ball x r ∩ S)) :
    sideTrace u S x = a :=
  ((ha.tendsto_setAverage hf hS).comp tendsto_inv_add_one_nhdsGT).limUnder_eq

/-- The one-sided trace only depends on `u` near `x`. -/
theorem sideTrace_congr {v : E n → E n} (hΩ : IsOpen Ω) (h : u =ᵐ[volume.restrict Ω] v)
    (S : Set (E n)) {x : E n} (hx : x ∈ Ω) : sideTrace u S x = sideTrace v S x := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hev : (fun k : ℕ ↦ ⨍ y in ball x ((k : ℝ) + 1)⁻¹ ∩ S, u y) =ᶠ[atTop]
      fun k : ℕ ↦ ⨍ y in ball x ((k : ℝ) + 1)⁻¹ ∩ S, v y := by
    filter_upwards [(tendsto_nhdsWithin_iff.1 tendsto_inv_add_one_nhdsGT).1
      (Iio_mem_nhds hε)] with k hk
    replace hk : ((k : ℝ) + 1)⁻¹ < ε := hk
    have hsub : ball x ((k : ℝ) + 1)⁻¹ ∩ S ⊆ Ω :=
      inter_subset_left.trans ((ball_subset_ball hk.le).trans hεΩ)
    rw [setAverage_eq, setAverage_eq,
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub h)]
  simp only [sideTrace, limUnder, Filter.map_congr hev]

/-- The one-sided trace of a strongly measurable function on a measurable side is strongly
measurable. -/
theorem stronglyMeasurable_sideTrace (hu : StronglyMeasurable u) {S : Set (E n)}
    (hS : MeasurableSet S) : StronglyMeasurable (sideTrace u S) := by
  refine StronglyMeasurable.limUnder fun k ↦ ?_
  set r : ℝ := ((k : ℝ) + 1)⁻¹
  set s : Set (E n × E n) := {p | dist p.2 p.1 < r} ∩ Prod.snd ⁻¹' S
  have hs : MeasurableSet s :=
    (measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const).inter
      (measurable_snd hS)
  have hsec : ∀ x, Prod.mk x ⁻¹' s = ball x r ∩ S := fun x ↦ rfl
  have h1 : Measurable fun x ↦ volume (ball x r ∩ S) := by
    simpa only [hsec] using measurable_measure_prodMk_left hs
  have h2 : StronglyMeasurable fun x ↦ ∫ y in ball x r ∩ S, u y := by
    have : StronglyMeasurable (Function.uncurry fun x y ↦ s.indicator (fun p ↦ u p.2) (x, y)) :=
      (hu.comp_measurable measurable_snd).indicator hs
    convert this.integral_prod_right (ν := volume) using 2 with x
    rw [← integral_indicator (measurableSet_ball.inter hS)]
    rfl
  simp_rw [setAverage_eq, measureReal_def]
  exact ((h1.ennreal_toReal.inv).stronglyMeasurable).smul h2

/-- On `Ω`, the one-sided trace of `u ∈ L¹_loc(Ω)` is a strongly measurable function. -/
theorem exists_stronglyMeasurable_sideTrace (hΩ : IsOpen Ω)
    (hu : AEStronglyMeasurable u (volume.restrict Ω)) {S : Set (E n)} (hS : MeasurableSet S) :
    ∃ F : E n → E n, StronglyMeasurable F ∧ EqOn (sideTrace u S) F Ω :=
  ⟨_, stronglyMeasurable_sideTrace hu.stronglyMeasurable_mk hS,
    fun _ hx ↦ sideTrace_congr hΩ hu.ae_eq_mk S hx⟩

variable {m : Measure (E n)} {σ : E n → Mat n}

/-- The two sides of a Lipschitz graph have positive lower density at every point of the graph. -/
theorem exists_lowerDensity_side (hn : 1 ≤ n) {e : E n} (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {x : E n} (hx : x ∈ BV.lipGraph e g) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0,
      c * ENNReal.ofReal (r ^ n) ≤ volume (ball x r ∩ {y | 0 < BV.graphHeight e g y})) ∧
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0,
      c * ENNReal.ofReal (r ^ n) ≤ volume (ball x r ∩ {y | BV.graphHeight e g y < 0})) := by
  let W := EuclideanSpace ℝ (Fin (n - 1))
  have hW : finrank ℝ W + 1 = n := by simp only [W, finrank_euclideanSpace_fin]; omega
  obtain ⟨J, hJ⟩ := BV.exists_isometry_orthogonal (v := e) he (m := n - 1) (by simp; omega)
  have htr : BV.IsTransversal e L e := by simp [BV.IsTransversal, BV.projOrth_self, he]
  obtain ⟨Ψ, C, hC1, hmp, -, hsign, -, hball', -⟩ :=
    BV.exists_graphChart he hg he htr J hJ (by rw [hW, finrank_euclideanSpace_fin])
  have hC : 0 < C := by linarith
  set p := Ψ.symm x
  have hx' : Ψ p = x := Ψ.apply_symm_apply x
  have hp2 : p.2 = 0 := by
    have h0 : BV.graphHeight e g (Ψ p) = 0 := hx' ▸ hx
    rcases lt_trichotomy p.2 0 with h' | h' | h'
    · exact absurd ((hsign p).2.2 h') (by rw [h0]; exact lt_irrefl 0)
    · exact h'
    · exact absurd ((hsign p).1.2 h') (by rw [h0]; exact lt_irrefl 0)
  have hpx : Ψ (p.1, 0) = x := by rw [← hp2, Prod.mk.eta, hx']
  rw [← hpx]
  constructor
  · refine exists_lowerDensity_of_chart hmp hW hC (I := fun r ↦ Ioo 0 r) ?_ fun s hs ↦ by simp
    rintro r hr _ ⟨q, hq, rfl⟩
    have := hball' p.1 (r / C) ⟨q, ⟨hq.1, by linarith [hq.2.1, div_pos hr hC], hq.2.2⟩, rfl⟩
    rw [mul_div_cancel₀ _ hC.ne'] at this
    exact ⟨this, (hsign q).1.2 hq.2.1⟩
  · refine exists_lowerDensity_of_chart hmp hW hC (I := fun r ↦ Ioo (-r) 0) ?_ fun s hs ↦ by simp
    rintro r hr _ ⟨q, hq, rfl⟩
    have := hball' p.1 (r / C) ⟨q, ⟨hq.1, hq.2.1, by linarith [hq.2.2, div_pos hr hC]⟩, rfl⟩
    rw [mul_div_cancel₀ _ hC.ne'] at this
    exact ⟨this, (hsign q).2.2 hq.2.2⟩

/-- **Traces on a Lipschitz graph**: at `ℋ^{n-1}`-a.e. `x ∈ Γ ∩ Ω`, `u` has the limits
`γ^± = sideTrace u U^±` on the two sides of `Γ`, and on the half balls with normals `±ν_Γ(x)`. -/
theorem IsStrain.ae_sideLimit_sideTrace (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {e : E n} (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g → x ∈ Ω →
      SideLimit u {y | 0 < BV.graphHeight e g y} x
        (sideTrace u {y | 0 < BV.graphHeight e g y} x) ∧
      SideLimit u {y | BV.graphHeight e g y < 0} x
        (sideTrace u {y | BV.graphHeight e g y < 0} x) ∧
      MeanLimit u (halfBall x (BV.graphNormal e g x))
        (sideTrace u {y | 0 < BV.graphHeight e g y} x) ∧
      MeanLimit u (halfBall x (-BV.graphNormal e g x))
        (sideTrace u {y | BV.graphHeight e g y < 0} x) := by
  set Γ := BV.lipGraph e g
  set Sp : Set (E n) := {x | 0 < BV.graphHeight e g x}
  set Sm : Set (E n) := {x | BV.graphHeight e g x < 0}
  obtain ⟨D, hDc, hD, ⟨b, hbli, hbD⟩, -⟩ := exists_transversal_directions (n := n) he L
  have hdir := fun ξ (hξ : ξ ∈ D) ↦ h.sideLimit_inner hn hΩ hu he hg (hD ξ hξ).1 (hD ξ hξ).2
  set N₀ := ⋃ ξ ∈ D, {x₀ ∈ Γ ∩ Ω | ¬ ∃ a b : ℝ,
      SideLimit (fun x ↦ ⟪u x, ξ⟫) Sp x₀ a ∧ SideLimit (fun x ↦ ⟪u x, ξ⟫) Sm x₀ b}
  have hN₀ : μH[(n : ℝ) - 1] N₀ = 0 := (measure_biUnion_null_iff hDc).2 fun ξ hξ ↦ (hdir ξ hξ).1
  set N₁ := {x ∈ Γ | ¬ DifferentiableAt ℝ (BV.graphHeight e g) x}
  have hN₁ : μH[(n : ℝ) - 1] N₁ = 0 := by
    have := BV.hausdorffMeasure_lipGraph_not_differentiableAt (m := n - 1)
      (by rw [finrank_euclideanSpace_fin]; omega) he hg
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  have hnullΓ : volume (Sp ∪ Sm)ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (volume_lipGraph (by omega) he hg)
    simp only [Sp, Sm, compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
    exact le_antisymm hx.1 hx.2
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hN₀ hN₁)
  simp only [mem_ofPred_eq, not_imp] at hx
  obtain ⟨hxΓ, hxΩ, hP⟩ := hx
  by_contra hx
  simp only [mem_union, not_or] at hx
  obtain ⟨hx0, hx1⟩ := hx
  have hsc : ∀ ξ ∈ D, ∃ a b : ℝ,
      SideLimit (fun x ↦ ⟪u x, ξ⟫) Sp x a ∧ SideLimit (fun x ↦ ⟪u x, ξ⟫) Sm x b := by
    intro ξ hξ
    by_contra hc
    exact hx0 (mem_biUnion hξ ⟨⟨hxΓ, hxΩ⟩, hc⟩)
  choose! ap bm hap hbm using hsc
  have hmeas : ∀ S : Set (E n), ∀ᶠ r in 𝓝[>] 0,
      AEStronglyMeasurable u (volume.restrict (ball x r ∩ S)) := fun S ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact hu.aestronglyMeasurable.mono_measure (Measure.restrict_mono
      (inter_subset_left.trans ((ball_subset_ball hr.2.le).trans hball)) le_rfl)
  obtain ⟨ap', ha⟩ :=
    exists_sideLimit_of_linearIndependent (hmeas Sp) hbli fun i ↦ hap (b i) (hbD i)
  obtain ⟨bm', hb⟩ :=
    exists_sideLimit_of_linearIndependent (hmeas Sm) hbli fun i ↦ hbm (b i) (hbD i)
  have hd : DifferentiableAt ℝ (BV.graphHeight e g) x := by
    by_contra hd
    exact hx1 ⟨hxΓ, hd⟩
  obtain ⟨hlp, hlm⟩ := exists_lowerDensity_side (by omega) he hg hxΓ
  have ha' : SideLimit u Sp x (sideTrace u Sp x) := by rwa [ha.sideTrace_eq (hmeas Sp) hlp]
  have hb' : SideLimit u Sm x (sideTrace u Sm x) := by rwa [hb.sideTrace_eq (hmeas Sm) hlm]
  have hmean := SideLimit.meanLimit_halfBall (BV.norm_graphNormal he hd) hnullΓ
    (BV.flat_graphNormal he hd hxΓ) ha' hb'
  exact hP ⟨ha', hb', hmean.1, hmean.2⟩

/-- **Traces on a Lipschitz graph** for `u ∈ BD_loc(Ω)`. -/
theorem InBDloc.ae_sideLimit_sideTrace (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    {e : E n} (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g → x ∈ Ω →
      SideLimit u {y | 0 < BV.graphHeight e g y} x
        (sideTrace u {y | 0 < BV.graphHeight e g y} x) ∧
      SideLimit u {y | BV.graphHeight e g y < 0} x
        (sideTrace u {y | BV.graphHeight e g y < 0} x) ∧
      MeanLimit u (halfBall x (BV.graphNormal e g x))
        (sideTrace u {y | 0 < BV.graphHeight e g y} x) ∧
      MeanLimit u (halfBall x (-BV.graphNormal e g x))
        (sideTrace u {y | BV.graphHeight e g y < 0} x) := by
  obtain ⟨hl, m, σ, h⟩ := hu
  exact h.ae_sideLimit_sideTrace hn hΩ hl he hg

end BD
