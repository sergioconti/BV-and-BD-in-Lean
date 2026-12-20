/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Trace
import BD.Basic.TwoValued

/-!
# The jump formula on a Lipschitz graph

Let `u ∈ BD_loc(Ω)` with `IsStrain Ω u m σ`, `Γ = lipGraph e g` a Lipschitz graph, `γ^±` the traces
of `u` on the two sides of `Γ` (`sideTrace`), and `ν_Γ = graphNormal e g`. Then, with
`c = gaussGreenConst` (so that `c ℋ^{n-1}` is the normalized Hausdorff measure),

    m ⌞ (Γ ∩ Ω) = |(γ⁺ - γ⁻) ⊙ ν_Γ| c ℋ^{n-1} ⌞ (Γ ∩ Ω),
    σ = (γ⁺ - γ⁻) ⊙ ν_Γ / |(γ⁺ - γ⁻) ⊙ ν_Γ|   m-a.e. on Γ,

and `∫_B σ dm = c ∫_B (γ⁺ - γ⁻) ⊙ ν_Γ dℋ^{n-1}` for Borel `B ⊆ Γ ∩ Ω`.

## Proof

Fix a transversal unit vector `ξ` and the chart `Ψ` of `exists_graphChart`. On a box, the jump
part of `∂_t ((u·ξ) ∘ Ψ) = ⟨σ ξ, ξ⟩ m` is `(γ⁺_ξ - γ⁻_ξ) dy`
(`HasVertDeriv.setIntegral_trace_sub_eq`), the chart traces are `⟨γ^±(Ψ(y, 0)), ξ⟩` (uniqueness
of one-sided limits), and the area formula `map_graphChart` turns `dy` into
`c ⟨ν_Γ, ξ⟩ ℋ^{n-1} ⌞ Γ`. With `m ⌞ Γ = a ℋ^{n-1} ⌞ Γ`
(`m` does not charge `ℋ^{n-1}`-null sets) this gives `a ⟨σ ξ, ξ⟩ = c ⟨γ⁺ - γ⁻, ξ⟩ ⟨ν_Γ, ξ⟩`
a.e. on `Γ ∩ Ω` (`IsStrain.rnDeriv_mul_quad_eq`). Both sides are quadratic forms in `ξ`; equality on
a countable set of transversal directions gives `a σ = c (γ⁺ - γ⁻) ⊙ ν_Γ`
(`IsStrain.rnDeriv_smul_eq`).

## Main declarations

* `graphJump u e g`: the jump `(γ⁺ - γ⁻) ⊙ ν_Γ` across `Γ = lipGraph e g`.
* `quad_symProd`, `norm_sq_symProd`, `norm_le_symProd`: `a ⊙ ν`.
* `IsStrain.exists_box_jump`: the jump part in a box of the chart.
* `IsStrain.rnDeriv_mul_quad_eq`: the identity in one transversal direction.
* `IsStrain.rnDeriv_smul_eq`: `a σ = c (γ⁺ - γ⁻) ⊙ ν_Γ` a.e. on `Γ ∩ Ω`.
* `IsStrain.restrict_lipGraph`: the measure form.
* `IsStrain.ae_eq_jump`: the polar form.
* `IsStrain.setIntegral_lipGraph`: the integral form.
* `IsStrain.integrableOn_graphJump`, `IsStrain.integrableOn_sideTrace_sub`: local integrability.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-! ### Symmetrized products -/

theorem quad_symProd (a b ξ : E n) : quad (symProd a b) ξ = ⟪a, ξ⟫ * ⟪b, ξ⟫ := by
  have h1 : ⟪a, ξ⟫ * ⟪b, ξ⟫ = ∑ i, ∑ j, ξ i * ξ j * (a i * b j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i, ∑ j, ξ i * ξ j * (a i * b j) = ∑ i, ∑ j, ξ i * ξ j * (a j * b i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  have : quad (symProd a b) ξ = (∑ i, ∑ j, ξ i * ξ j * (a i * b j) +
      ∑ i, ∑ j, ξ i * ξ j * (a j * b i)) / 2 := by
    simp only [quad, symProd, PiLp.toLp_apply, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, ← h2]
  ring

theorem quad_sub (M N : Mat n) (ξ : E n) : quad (M - N) ξ = quad M ξ - quad N ξ := by
  simp only [quad, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem quad_smul_left (c : ℝ) (M : Mat n) (ξ : E n) : quad (c • M) ξ = c * quad M ξ := by
  simp only [quad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem symProd_symm (a b : E n) (i j : Fin n) : symProd a b (i, j) = symProd a b (j, i) := by
  simp only [symProd, PiLp.toLp_apply]
  ring

/-- `|a ⊙ b|² = (|a|² |b|² + ⟨a, b⟩²) / 2`. -/
theorem norm_sq_symProd (a b : E n) :
    ‖symProd a b‖ ^ 2 = (‖a‖ ^ 2 * ‖b‖ ^ 2 + ⟪a, b⟫ ^ 2) / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  have h1 : (∑ i, a i ^ 2) * ∑ j, b j ^ 2 = ∑ i, ∑ j, (a i * b j) ^ 2 := by
    rw [Finset.sum_mul_sum]; simp only [mul_pow]
  have h2 : ⟪a, b⟫ ^ 2 = ∑ i, ∑ j, a i * b i * (a j * b j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ i, ∑ j, (a j * b i) ^ 2 = ∑ i, ∑ j, (a i * b j) ^ 2 := Finset.sum_comm
  have h4 : ∑ i, ∑ j, a j * b i * (a i * b j) = ∑ i, ∑ j, a i * b i * (a j * b j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [symProd, PiLp.toLp_apply]
  rw [h1, h2]
  have : ∑ i, ∑ j, ((a i * b j + a j * b i) / 2) ^ 2 =
      (∑ i, ∑ j, (a i * b j) ^ 2 + ∑ i, ∑ j, (a j * b i) ^ 2 +
        2 * ∑ i, ∑ j, a j * b i * (a i * b j)) / 4 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, h3, h4]
  ring

/-- `|a| ≤ √2 |a ⊙ ν|` for a unit vector `ν`. -/
theorem norm_le_symProd {a ν : E n} (hν : ‖ν‖ = 1) : ‖a‖ ≤ √2 * ‖symProd a ν‖ := by
  have h := norm_sq_symProd a ν
  rw [hν, one_pow, mul_one] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt zero_le_two, h]
  nlinarith [sq_nonneg ⟪a, ν⟫]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-! ### One box -/

/-- **The jump part in one box.** In a box `B_δ(c) × (-δ, δ)` of the chart `Ψ`, `u·ξ` has one-sided
limits `γ^±_ξ(y)` at a.e. `Ψ(y, 0)`, and `∫_A (γ⁺_ξ - γ⁻_ξ) dy = ∫_{Ψ(A × {0})} ⟨σ ξ, ξ⟩ dm`. -/
theorem IsStrain.exists_box_jump (h : IsStrain Ω u m σ) (hΩ : IsOpen Ω)
    (hu : LocallyIntegrableOn u Ω) {ξ : E n} (hξ : ‖ξ‖ = 1) {e : E n} {g : E n → ℝ}
    {Ψ : W × ℝ ≃ₜ E n} {C : ℝ} {K₀ : ℝ≥0} (hW : finrank ℝ W + 1 = n) (hC : 0 < C)
    (hmp : MeasurePreserving Ψ volume volume) (hadd : ∀ y t s, Ψ (y, t) + s • ξ = Ψ (y, t + s))
    (hsign : ∀ p, (0 < BV.graphHeight e g (Ψ p) ↔ 0 < p.2) ∧
      (BV.graphHeight e g (Ψ p) < 0 ↔ p.2 < 0))
    (hball : ∀ y₀ (r : ℝ), ball (Ψ (y₀, 0)) r ⊆ Ψ '' (ball y₀ (C * r) ×ˢ Ioo (-(C * r)) (C * r)))
    (hlip : LipschitzWith K₀ Ψ.symm) {c : W} {δ : ℝ} (hδ : 0 < δ)
    (hsub : Ψ '' (closedBall c δ ×ˢ Icc (-δ) δ) ⊆ Ω) :
    ∃ γp γm : W → ℝ, IntegrableOn γp (ball c δ) ∧ IntegrableOn γm (ball c δ) ∧
      (∀ᵐ y, y ∈ ball c δ →
        SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | 0 < BV.graphHeight e g x} (Ψ (y, 0)) (γp y) ∧
        SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | BV.graphHeight e g x < 0} (Ψ (y, 0)) (γm y)) ∧
      ∀ A : Set W, MeasurableSet A → A ⊆ ball c δ →
        ∫ y in A, (γp y - γm y) = ∫ x in Ψ.symm ⁻¹' (A ×ˢ {0}), quad (σ x) ξ ∂m := by
  have hv := h.hasVertDeriv hΩ hu hξ hmp hadd hlip hδ hsub
  obtain ⟨γp, hγp, h1p, h2p⟩ := hv.exists_trace
  obtain ⟨γm, hγm, h1m, h2m⟩ := hv.exists_trace_neg
  have hbp := ae_tendsto_box_of_trace isOpen_ball hδ hv.integrableOn hv.finite hγp h1p h2p
  have hbm := ae_tendsto_box_neg_of_trace isOpen_ball hδ hv.integrableOn hv.finite hγm h1m h2m
  have k1p := h1p _ isOpen_ball subset_rfl
  have k1m := h1m _ isOpen_ball subset_rfl
  obtain ⟨hip, him, -⟩ := hv.integral_trace_sub_eq hγp hγm k1p k1m
  refine ⟨γp, γm, hip, him, ?_, fun A hA hAU ↦ ?_⟩
  · filter_upwards [hbp, hbm] with y₀ hyp hym hy₀
    have hsp : ∀ r, 0 < r → ball (Ψ (y₀, 0)) r ∩ {x | 0 < BV.graphHeight e g x} ⊆
        Ψ '' (ball y₀ (C * r) ×ˢ Ioo 0 (C * r)) := by
      rintro r - x ⟨hx, hxS⟩
      obtain ⟨p, hp, rfl⟩ := hball y₀ r hx
      exact ⟨p, ⟨hp.1, (hsign p).1.1 hxS, hp.2.2⟩, rfl⟩
    have hsm : ∀ r, 0 < r → ball (Ψ (y₀, 0)) r ∩ {x | BV.graphHeight e g x < 0} ⊆
        Ψ '' (ball y₀ (C * r) ×ˢ Ioo (-(C * r)) 0) := by
      rintro r - x ⟨hx, hxS⟩
      obtain ⟨p, hp, rfl⟩ := hball y₀ r hx
      exact ⟨p, ⟨hp.1, hp.2.1, (hsign p).2.1 hxS⟩, rfl⟩
    exact ⟨sideLimit_of_tendsto_box hmp hW hC (I := fun r ↦ Ioo 0 r) hsp (hyp hy₀),
      sideLimit_of_tendsto_box hmp hW hC (I := fun r ↦ Ioo (-r) 0) hsm (hym hy₀)⟩
  · rw [hv.setIntegral_trace_sub_eq hγp hγm k1p k1m hA hAU,
      Ψ.symm.measurableEmbedding.setIntegral_map]
    refine setIntegral_congr_ae (Ψ.symm.continuous.measurable
      (hA.prod (measurableSet_singleton 0))) ?_
    filter_upwards [h.ae_quadCut_eq ξ] with x hx _
    simpa using hx

/-! ### One direction -/

/-- The jump of `u` across the Lipschitz graph `Γ = lipGraph e g`: `(γ⁺ - γ⁻) ⊙ ν_Γ`, with the
one-sided traces `γ^± = sideTrace u U^±` on `U⁺ = {h > 0}`, `U⁻ = {h < 0}`. -/
def graphJump (u : E n → E n) (e : E n) (g : E n → ℝ) (x : E n) : Mat n :=
  symProd (sideTrace u {y | 0 < BV.graphHeight e g y} x -
    sideTrace u {y | BV.graphHeight e g y < 0} x) (BV.graphNormal e g x)


section Graph

variable {e : E n} {g : E n → ℝ} {L : ℝ≥0}

theorem isFiniteMeasureOnCompacts_lipGraph (hn : 2 ≤ n) (he : ‖e‖ = 1)
    (hg : LipschitzWith L g) :
    IsFiniteMeasureOnCompacts (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g)) := by
  have := BV.isFiniteMeasureOnCompacts_restrict_lipGraph (m := n - 1)
    (by rw [finrank_euclideanSpace_fin]; omega) he hg
  rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this

theorem sigmaFinite_lipGraph (hn : 2 ≤ n) (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    SigmaFinite (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g)) := by
  have := isFiniteMeasureOnCompacts_lipGraph hn he hg
  infer_instance

/-- `m ⌞ Γ ≪ ℋ^{n-1} ⌞ Γ`. -/
theorem IsStrain.restrict_lipGraph_ac (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (hg : LipschitzWith L g) :
    m.restrict (BV.lipGraph e g) ≪ μH[(n : ℝ) - 1].restrict (BV.lipGraph e g) := by
  have hΓ : MeasurableSet (BV.lipGraph e g) :=
    (BV.isClosed_lipGraph e hg.continuous).measurableSet
  intro s hs
  rw [Measure.restrict_apply' hΓ] at hs ⊢
  rw [← strainMeasure_eq hΩ h]
  exact InBDloc.strainMeasure_eq_zero_of_hausdorff hn hΩ ⟨hu, m, σ, h⟩ hs

/-- **The jump formula in one direction**: with `a = d(m ⌞ Γ)/d(ℋ^{n-1} ⌞ Γ)`,
`a ⟨σ ξ, ξ⟩ = c ⟨γ⁺ - γ⁻, ξ⟩ ⟨ν_Γ, ξ⟩` `ℋ^{n-1}`-a.e. on `Γ ∩ Ω`, for a transversal unit `ξ`. -/
theorem IsStrain.rnDeriv_mul_quad_eq (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {ξ : E n}
    (hξ : ‖ξ‖ = 1) (htr : BV.IsTransversal e L ξ) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g → x ∈ Ω →
      ((m.restrict (BV.lipGraph e g)).rnDeriv (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g))
        x).toReal * quadCut σ ξ x =
      BV.gaussGreenConst (E n) * (⟪sideTrace u {y | 0 < BV.graphHeight e g y} x -
        sideTrace u {y | BV.graphHeight e g y < 0} x, ξ⟫ * ⟪BV.graphNormal e g x, ξ⟫) := by
  set μ : Measure (E n) := μH[(n : ℝ) - 1]
  set Γ := BV.lipGraph e g
  set Sp : Set (E n) := {y | 0 < BV.graphHeight e g y}
  set Sm : Set (E n) := {y | BV.graphHeight e g y < 0}
  set c := BV.gaussGreenConst (E n)
  have : NeZero n := ⟨by omega⟩
  have hc0 : 0 < c := BV.gaussGreenConst_pos
  have hΓ : MeasurableSet Γ := (BV.isClosed_lipGraph e hg.continuous).measurableSet
  have := sigmaFinite_lipGraph hn he hg
  have := h.sigmaFinite hΩ
  have hac := h.restrict_lipGraph_ac hn hΩ hu hg (e := e)
  set a := (m.restrict Γ).rnDeriv (μ.restrict Γ)
  have hwd : (μ.restrict Γ).withDensity a = m.restrict Γ := Measure.withDensity_rnDeriv_eq _ _ hac
  have ham : Measurable a := Measure.measurable_rnDeriv _ _
  have halt : ∀ᵐ x ∂μ.restrict Γ, a x < ∞ := Measure.rnDeriv_lt_top _ _
  -- measurable versions of the traces
  have hcont := (BV.lipschitzWith_graphHeight he hg).continuous
  obtain ⟨Fp, hFp, hFpΩ⟩ := exists_stronglyMeasurable_sideTrace hΩ hu.aestronglyMeasurable
    (S := Sp) (measurableSet_lt measurable_const hcont.measurable)
  obtain ⟨Fm, hFm, hFmΩ⟩ := exists_stronglyMeasurable_sideTrace hΩ hu.aestronglyMeasurable
    (S := Sm) (measurableSet_lt hcont.measurable measurable_const)
  set G : E n → ℝ := fun x ↦ ⟪Fp x - Fm x, ξ⟫
  have hG : StronglyMeasurable G := (hFp.sub hFm).inner stronglyMeasurable_const
  set ρ : E n → ℝ := fun x ↦ c * ⟪BV.graphNormal e g x, ξ⟫
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x ↦ mul_nonneg hc0.le (BV.inner_graphNormal_nonneg hg htr x)
  have hρm : Measurable ρ :=
    measurable_const.mul ((BV.measurable_graphNormal e g).inner measurable_const)
  have hW3 := h.ae_sideLimit_sideTrace hn hΩ hu he hg
  -- the chart
  let W := EuclideanSpace ℝ (Fin (n - 1))
  have hW : finrank ℝ W + 1 = n := by simp only [W, finrank_euclideanSpace_fin]; omega
  obtain ⟨J, hJ⟩ := BV.exists_isometry_orthogonal (v := ξ) hξ (m := n - 1) (by simp; omega)
  obtain ⟨Ψ, C, hC1, hmp, hadd, hsign, hball, hball', hlip0, -, hlips⟩ :=
    BV.exists_graphChart he hg hξ htr J hJ (by rw [hW, finrank_euclideanSpace_fin])
  have hC : 0 < C := by linarith
  set φ0 : W → E n := fun y ↦ Ψ (y, 0)
  have hφ0 : Measurable φ0 := (Ψ.continuous.comp (continuous_id.prodMk continuous_const)).measurable
  have hmap := BV.map_graphChart (BV.Euclidean.holderConjugate hn) he hg hξ htr Ψ hmp hadd
    (fun q ↦ (hsign q).1)
  rw [finrank_sub_one_cast hn] at hmap
  change volume.map φ0 = (μ.restrict Γ).withDensity fun x ↦ ENNReal.ofReal (ρ x) at hmap
  have hφΓ : ∀ y, φ0 y ∈ Γ := fun y ↦ le_antisymm
    (not_lt.1 fun h' ↦ lt_irrefl _ ((hsign (y, 0)).1.1 h'))
    (not_lt.1 fun h' ↦ lt_irrefl _ ((hsign (y, 0)).2.1 h'))
  have hpull : ∀ {P : E n → Prop}, (∀ᵐ x ∂μ, P x) → ∀ᵐ y : W, P (φ0 y) := by
    intro P hP
    have h2 : ∀ᵐ x ∂(volume : Measure W).map φ0, P x := by
      rw [hmap]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae hP)
    exact ae_of_ae_map hφ0.aemeasurable h2
  -- change of variables
  have hchg : ∀ f : E n → ℝ, StronglyMeasurable f →
      ∫ y, f (φ0 y) = ∫ x in Γ, ρ x * f x ∂μ := by
    intro f hf
    rw [← integral_map hφ0.aemeasurable hf.aestronglyMeasurable, hmap,
      integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hρ0 _), smul_eq_mul]
  have hchgl : ∀ f : E n → ℝ≥0∞, Measurable f →
      ∫⁻ y, f (φ0 y) = ∫⁻ x in Γ, ENNReal.ofReal (ρ x) * f x ∂μ := by
    intro f hf
    rw [← lintegral_map hf hφ0, hmap,
      lintegral_withDensity_eq_lintegral_mul _ hρm.ennreal_ofReal hf]
    rfl
  -- local boxes
  have hloc : ∀ y : {y : W // Ψ (y, 0) ∈ Ω}, ∃ δ, 0 < δ ∧
      Ψ '' (closedBall y.1 δ ×ˢ Icc (-δ) δ) ⊆ Ω := by
    rintro ⟨y, hy⟩
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 (hΩ.preimage Ψ.continuous) (y, 0) hy
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine hεΩ ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨(mem_closedBall.1 hp1).trans_lt (half_lt_self hε),
      (abs_le.2 hp2).trans_lt (half_lt_self hε)⟩
  choose δ hδ hδΩ using hloc
  obtain ⟨T, hTc, hTU⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun y ↦ ball y.1 (δ y)) fun _ ↦ isOpen_ball
  have hbox : ∀ i : {y : W // Ψ (y, 0) ∈ Ω}, ∀ᵐ x ∂μ,
      x ∈ Ψ.symm ⁻¹' (ball i.1 (δ i) ×ˢ ({0} : Set ℝ)) →
        (a x).toReal * quadCut σ ξ x = ρ x * G x := by
    intro i
    set U := ball i.1 (δ i)
    set P := Ψ.symm ⁻¹' (U ×ˢ ({0} : Set ℝ))
    have hPm : MeasurableSet P :=
      Ψ.symm.continuous.measurable (measurableSet_ball.prod (measurableSet_singleton 0))
    have hPx : ∀ x ∈ P, φ0 (Ψ.symm x).1 = x := fun x hx ↦ by
      have h2 : (Ψ.symm x).2 = 0 := hx.2
      simp only [φ0]
      rw [← h2, Prod.mk.eta, Ψ.apply_symm_apply]
    have hPΓ : P ⊆ Γ := fun x hx ↦ hPx x hx ▸ hφΓ _
    have hφP : φ0 ⁻¹' P = U := by ext y; simp [P, φ0]
    have hPK : P ⊆ Ψ '' (closedBall i.1 (δ i) ×ˢ Icc (-δ i) (δ i)) := fun x hx ↦
      ⟨Ψ.symm x, ⟨ball_subset_closedBall hx.1, by
        rw [mem_singleton_iff.1 hx.2]; simp [(hδ i).le]⟩, Ψ.apply_symm_apply x⟩
    have hmP : m P < ∞ := (measure_mono hPK).trans_lt (h.finite_on_compacts _ (hδΩ i)
      (((isCompact_closedBall _ _).prod isCompact_Icc).image Ψ.continuous))
    obtain ⟨γp, γm, hip, him, hsl, hint⟩ :=
      h.exists_box_jump hΩ hu hξ hW hC hmp hadd hsign hball hlips (hδ i) (hδΩ i)
    have hγ : ∀ᵐ y : W, y ∈ U → γp y - γm y = G (φ0 y) := by
      filter_upwards [hsl, hpull hW3] with y hy1 hy2 hyU
      have hxΩ : φ0 y ∈ Ω :=
        hδΩ i ⟨(y, 0), ⟨ball_subset_closedBall hyU, by simp [(hδ i).le]⟩, rfl⟩
      obtain ⟨A1, A2, -, -⟩ := hy2 (hφΓ y) hxΩ
      obtain ⟨B1, B2⟩ := hy1 hyU
      have hl := exists_lowerDensity_side (by omega) he hg (hφΓ y)
      rw [B1.unique (eventually_aestronglyMeasurable_inner hΩ hu hxΩ ξ _) (A1.inner ξ) hl.1,
        B2.unique (eventually_aestronglyMeasurable_inner hΩ hu hxΩ ξ _) (A2.inner ξ) hl.2,
        ← inner_sub_left, hFpΩ hxΩ, hFmΩ hxΩ]
    have hres : ∀ (ν : Measure (E n)) (f : E n → ℝ) (s : Set (E n)), MeasurableSet s →
        s ⊆ P → ∫ x in s, f x ∂ν.restrict Γ = ∫ x in s, f x ∂ν := fun ν f s hs hsP ↦ by
      rw [Measure.restrict_restrict hs, inter_eq_left.2 (hsP.trans hPΓ)]
    -- the set integrals
    have hset : ∀ s, MeasurableSet s → ∫ x in s ∩ P, (a x).toReal * quadCut σ ξ x ∂μ =
        ∫ x in s ∩ P, ρ x * G x ∂μ := by
      intro s hs
      have hsP : MeasurableSet (s ∩ P) := hs.inter hPm
      set A := φ0 ⁻¹' s ∩ U
      have hA : MeasurableSet A := (hφ0 hs).inter measurableSet_ball
      have hAP : Ψ.symm ⁻¹' (A ×ˢ {0}) = s ∩ P := by
        ext x
        constructor
        · rintro ⟨h1, h2⟩
          have hxP : x ∈ P := ⟨h1.2, h2⟩
          exact ⟨hPx x hxP ▸ h1.1, hxP⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨by rw [mem_preimage, hPx x h2]; exact h1, h2.1⟩, h2.2⟩
      have hφA : φ0 ⁻¹' (s ∩ P) = A := by rw [preimage_inter, hφP]
      calc ∫ x in s ∩ P, (a x).toReal * quadCut σ ξ x ∂μ
          = ∫ x in s ∩ P, quadCut σ ξ x ∂m := by
            rw [← hres m _ _ hsP inter_subset_right, ← hwd,
              setIntegral_withDensity_eq_setIntegral_toReal_smul ham (ae_restrict_of_ae halt) _ hsP,
              hres μ _ _ hsP inter_subset_right]
            rfl
        _ = ∫ x in s ∩ P, quad (σ x) ξ ∂m :=
            setIntegral_congr_ae hsP ((h.ae_quadCut_eq ξ).mono fun x hx _ ↦ hx)
        _ = ∫ y in A, (γp y - γm y) := by rw [← hAP, hint A hA inter_subset_right]
        _ = ∫ y in A, G (φ0 y) := setIntegral_congr_ae hA (hγ.mono fun y hy hyA ↦ hy hyA.2)
        _ = ∫ y, (s ∩ P).indicator G (φ0 y) := by
            rw [← integral_indicator hA]
            congr 1
            ext y
            rw [← hφA]
            exact indicator_comp_right (g := G) φ0
        _ = ∫ x in Γ, ρ x * (s ∩ P).indicator G x ∂μ := hchg _ (hG.indicator hsP)
        _ = ∫ x in s ∩ P, ρ x * G x ∂μ := by
            simp_rw [← indicator_mul_right]
            rw [integral_indicator hsP, hres μ _ _ hsP inter_subset_right]
    -- integrability
    have hPa : ∫⁻ x in P, a x ∂μ < ∞ := by
      have e0 : ∫⁻ x in P, a x ∂μ = ∫⁻ x in P, a x ∂μ.restrict Γ := by
        rw [Measure.restrict_restrict hPm, inter_eq_left.2 hPΓ]
      rw [e0, ← withDensity_apply _ hPm, hwd, Measure.restrict_apply hPm]
      exact (measure_mono inter_subset_left).trans_lt hmP
    have hi1 : IntegrableOn (fun x ↦ (a x).toReal * quadCut σ ξ x) P μ :=
      (integrable_toReal_of_lintegral_ne_top ham.aemeasurable hPa.ne).mul_bdd
        (measurable_quadCut h.measurable ξ).aestronglyMeasurable
        (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (abs_quadCut_le σ hξ x))
    have hi2 : IntegrableOn (fun x ↦ ρ x * G x) P μ := by
      refine ⟨(hρm.stronglyMeasurable.mul hG).aestronglyMeasurable, ?_⟩
      have e1 : ∫⁻ x in P, ‖ρ x * G x‖ₑ ∂μ =
          ∫⁻ x in Γ, ENNReal.ofReal (ρ x) * P.indicator (fun x ↦ ‖G x‖ₑ) x ∂μ := by
        have : ∀ x, ENNReal.ofReal (ρ x) * P.indicator (fun x ↦ ‖G x‖ₑ) x =
            P.indicator (fun x ↦ ENNReal.ofReal (ρ x) * ‖G x‖ₑ) x :=
          fun x ↦ (indicator_mul_right P (fun x ↦ ENNReal.ofReal (ρ x)) (fun x ↦ ‖G x‖ₑ)).symm
        simp_rw [this]
        rw [lintegral_indicator hPm, Measure.restrict_restrict hPm, inter_eq_left.2 hPΓ]
        refine lintegral_congr fun x ↦ ?_
        rw [eNorm_mul, Real.eNorm_eq_ofReal (hρ0 x)]
      have e2 : ∫⁻ y, P.indicator (fun x ↦ ‖G x‖ₑ) (φ0 y) = ∫⁻ y in U, ‖γp y - γm y‖ₑ := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr_ae ?_
        filter_upwards [hγ] with y hy
        by_cases hyU : y ∈ U
        · have hyP : φ0 y ∈ P := by rw [← mem_preimage, hφP]; exact hyU
          rw [indicator_of_mem hyP, indicator_of_mem hyU, hy hyU]
        · have hyP : φ0 y ∉ P := by rw [← mem_preimage, hφP]; exact hyU
          rw [indicator_of_notMem hyP, indicator_of_notMem hyU]
      rw [HasFiniteIntegral, e1, ← hchgl _ (hG.measurable.eNorm.indicator hPm), e2]
      exact (hip.sub him).2
    have := Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi1 hi2 fun s hs _ ↦ by
      rw [Measure.restrict_restrict hs]
      exact hset s hs
    exact (ae_restrict_iff' hPm).1 this
  -- every point of `Γ ∩ Ω` lies in one of the boxes
  have hcov : ∀ x ∈ Γ ∩ Ω, ∃ i ∈ T, ∃ y₀ ∈ ball i.1 (δ i), Ψ (y₀, 0) = x := by
    rintro x ⟨hxΓ, hxΩ⟩
    set p := Ψ.symm x
    have hx : Ψ p = x := Ψ.apply_symm_apply x
    have hp2 : p.2 = 0 := by
      have h0 : BV.graphHeight e g (Ψ p) = 0 := hx ▸ hxΓ
      rcases lt_trichotomy p.2 0 with h' | h' | h'
      · exact absurd ((hsign p).2.2 h') (by rw [h0]; exact lt_irrefl 0)
      · exact h'
      · exact absurd ((hsign p).1.2 h') (by rw [h0]; exact lt_irrefl 0)
    have hpx : Ψ (p.1, 0) = x := by rw [← hp2, Prod.mk.eta, hx]
    have : p.1 ∈ ⋃ i ∈ T, ball i.1 (δ i) := by
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨p.1, hpx ▸ hxΩ⟩, mem_ball_self (hδ _)⟩
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 this
    exact ⟨i, hi, p.1, hpi, hpx⟩
  filter_upwards [(ae_ball_iff hTc).2 fun i _ ↦ hbox i] with x hx hxΓ hxΩ
  obtain ⟨i, hi, y₀, hy₀, hx₀⟩ := hcov x ⟨hxΓ, hxΩ⟩
  rw [hFpΩ hxΩ, hFmΩ hxΩ, hx i hi (by rw [← hx₀]; simp [hy₀])]
  simp only [ρ, G]
  ring

/-! ### All directions -/

/-- Facts on `a = d(m ⌞ Γ)/d(ℋ^{n-1} ⌞ Γ)` inherited from `m`. -/
theorem IsStrain.ae_rnDeriv_lipGraph (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g →
      (m.restrict (BV.lipGraph e g)).rnDeriv (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g)) x
        < ∞ ∧
      ((m.restrict (BV.lipGraph e g)).rnDeriv (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g)) x
        ≠ 0 → ‖σ x‖ = 1 ∧ x ∈ Ω ∧ ∀ i j, σ x (i, j) = σ x (j, i)) := by
  set μ : Measure (E n) := μH[(n : ℝ) - 1]
  set Γ := BV.lipGraph e g
  have hΓ : MeasurableSet Γ := (BV.isClosed_lipGraph e hg.continuous).measurableSet
  have := sigmaFinite_lipGraph hn he hg
  have := h.sigmaFinite hΩ
  have hwd : (μ.restrict Γ).withDensity ((m.restrict Γ).rnDeriv (μ.restrict Γ)) = m.restrict Γ :=
    Measure.withDensity_rnDeriv_eq _ _ (h.restrict_lipGraph_ac hn hΩ hu hg)
  have hP : ∀ᵐ x ∂m, ‖σ x‖ = 1 ∧ x ∈ Ω ∧ ∀ i j, σ x (i, j) = σ x (j, i) := by
    have hΩ' : ∀ᵐ x ∂m, x ∈ Ω := ae_iff.2 h.null_compl
    have hs : ∀ᵐ x ∂m, ∀ i j, x ∈ Ω → σ x (i, j) = σ x (j, i) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ h.symm hΩ i j
    filter_upwards [h.norm_eq_one, hΩ', hs] with x h1 h2 h3
    exact ⟨h1, h2, fun i j ↦ h3 i j h2⟩
  have h1 := ae_restrict_of_ae (s := Γ) hP
  rw [← hwd, ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at h1
  have h2 := (ae_restrict_iff' hΓ).1 (h1.and (Measure.rnDeriv_lt_top (m.restrict Γ) (μ.restrict Γ)))
  filter_upwards [h2] with x hx hxΓ
  exact ⟨(hx hxΓ).2, (hx hxΓ).1⟩

/-- **The jump formula, pointwise**: `a σ = c (γ⁺ - γ⁻) ⊙ ν_Γ` `ℋ^{n-1}`-a.e. on `Γ ∩ Ω`, where
`a = d(m ⌞ Γ)/d(ℋ^{n-1} ⌞ Γ)`. -/
theorem IsStrain.rnDeriv_smul_eq (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g → x ∈ Ω →
      ((m.restrict (BV.lipGraph e g)).rnDeriv (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g))
        x).toReal • σ x = BV.gaussGreenConst (E n) • graphJump u e g x := by
  obtain ⟨D, hDc, hD, -, hpol⟩ := exists_transversal_directions (n := n) he L
  have hdir := (ae_ball_iff hDc).2 fun ξ hξ ↦
    h.rnDeriv_mul_quad_eq hn hΩ hu he hg (hD ξ hξ).1 (hD ξ hξ).2
  filter_upwards [hdir, h.ae_rnDeriv_lipGraph hn hΩ hu he hg] with x hx h1 hxΓ hxΩ
  set a := (m.restrict (BV.lipGraph e g)).rnDeriv (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g)) x
  set M := a.toReal • σ x - BV.gaussGreenConst (E n) • graphJump u e g x
  have hJ : ∀ i j, graphJump u e g x (i, j) = graphJump u e g x (j, i) := fun i j ↦
    symProd_symm _ _ i j
  have hsym : ∀ i j, M (i, j) = M (j, i) := by
    intro i j
    by_cases ha : a = 0
    · simp only [M, ha, ENNReal.toReal_zero, zero_smul, zero_sub, PiLp.neg_apply,
        PiLp.smul_apply, hJ i j]
    · simp only [M, PiLp.sub_apply, PiLp.smul_apply, ((h1 hxΓ).2 ha).2.2 i j, hJ i j]
  refine sub_eq_zero.1 (hpol M hsym fun ξ hξ ↦ ?_)
  have hq := hx ξ hξ hxΓ hxΩ
  rw [quad_sub, quad_smul_left, quad_smul_left, graphJump, quad_symProd]
  by_cases ha : a = 0
  · simp only [ha, ENNReal.toReal_zero, zero_mul] at hq ⊢
    linarith
  · have : quadCut σ ξ x = quad (σ x) ξ := by simp [quadCut, ((h1 hxΓ).2 ha).1]
    rw [← this]
    linarith

/-- The density: `a = c |(γ⁺ - γ⁻) ⊙ ν_Γ|` on `Γ ∩ Ω` and `a = 0` on `Γ \ Ω`, `ℋ^{n-1}`-a.e. -/
theorem IsStrain.rnDeriv_lipGraph_eq (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g →
      (m.restrict (BV.lipGraph e g)).rnDeriv (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g)) x =
        Ω.indicator (fun x ↦ ENNReal.ofReal (BV.gaussGreenConst (E n) * ‖graphJump u e g x‖))
          x := by
  have : NeZero n := ⟨by omega⟩
  have hc0 : 0 < BV.gaussGreenConst (E n) := BV.gaussGreenConst_pos
  filter_upwards [h.rnDeriv_smul_eq hn hΩ hu he hg, h.ae_rnDeriv_lipGraph hn hΩ hu he hg]
    with x h1 h2 hxΓ
  set a := (m.restrict (BV.lipGraph e g)).rnDeriv (μH[(n : ℝ) - 1].restrict (BV.lipGraph e g)) x
  obtain ⟨hlt, h2⟩ := h2 hxΓ
  by_cases hxΩ : x ∈ Ω
  · rw [indicator_of_mem hxΩ]
    have hn1 := congrArg norm (h1 hxΓ hxΩ)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg hc0.le] at hn1
    by_cases ha : a = 0
    · rw [ha, ENNReal.toReal_zero, zero_mul] at hn1
      rw [ha, ← hn1, ENNReal.ofReal_zero]
    · rw [(h2 ha).1, mul_one] at hn1
      rw [← hn1, ENNReal.ofReal_toReal hlt.ne]
  · rw [indicator_of_notMem hxΩ]
    by_contra ha
    exact hxΩ (h2 ha).2.1

/-- **The jump formula, measure form**:
`m ⌞ (Γ ∩ Ω) = |(γ⁺ - γ⁻) ⊙ ν_Γ| c ℋ^{n-1} ⌞ (Γ ∩ Ω)`. -/
theorem IsStrain.restrict_lipGraph (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    m.restrict (BV.lipGraph e g ∩ Ω) =
      (ENNReal.ofReal (BV.gaussGreenConst (E n)) •
        μH[(n : ℝ) - 1].restrict (BV.lipGraph e g ∩ Ω)).withDensity
          fun x ↦ ‖graphJump u e g x‖ₑ := by
  set μ : Measure (E n) := μH[(n : ℝ) - 1]
  set Γ := BV.lipGraph e g
  have : NeZero n := ⟨by omega⟩
  have hΓ : MeasurableSet Γ := (BV.isClosed_lipGraph e hg.continuous).measurableSet
  have := sigmaFinite_lipGraph hn he hg
  have := h.sigmaFinite hΩ
  have hwd : (μ.restrict Γ).withDensity ((m.restrict Γ).rnDeriv (μ.restrict Γ)) = m.restrict Γ :=
    Measure.withDensity_rnDeriv_eq _ _ (h.restrict_lipGraph_ac hn hΩ hu hg)
  have e1 : m.restrict (Γ ∩ Ω) = m.restrict Γ := by
    rw [inter_comm, ← Measure.restrict_restrict hΩ.measurableSet,
      Measure.restrict_eq_self_of_ae_mem]
    exact ae_restrict_of_ae (ae_iff.2 h.null_compl)
  rw [e1, ← hwd, withDensity_congr_ae ((ae_restrict_iff' hΓ).2
      (h.rnDeriv_lipGraph_eq hn hΩ hu he hg)), withDensity_indicator hΩ.measurableSet,
    Measure.restrict_restrict hΩ.measurableSet, inter_comm Ω Γ, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  ext x
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_mul BV.gaussGreenConst_pos.le, ofReal_norm]

/-- **The jump formula, polar form**: `σ = (γ⁺ - γ⁻) ⊙ ν_Γ / |(γ⁺ - γ⁻) ⊙ ν_Γ|` `m`-a.e. on `Γ`. -/
theorem IsStrain.ae_eq_jump (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    ∀ᵐ x ∂m, x ∈ BV.lipGraph e g → σ x = ‖graphJump u e g x‖⁻¹ • graphJump u e g x := by
  set μ : Measure (E n) := μH[(n : ℝ) - 1]
  set Γ := BV.lipGraph e g
  have : NeZero n := ⟨by omega⟩
  have hc0 : 0 < BV.gaussGreenConst (E n) := BV.gaussGreenConst_pos
  have hΓ : MeasurableSet Γ := (BV.isClosed_lipGraph e hg.continuous).measurableSet
  have := sigmaFinite_lipGraph hn he hg
  have := h.sigmaFinite hΩ
  have hwd : (μ.restrict Γ).withDensity ((m.restrict Γ).rnDeriv (μ.restrict Γ)) = m.restrict Γ :=
    Measure.withDensity_rnDeriv_eq _ _ (h.restrict_lipGraph_ac hn hΩ hu hg)
  refine (ae_restrict_iff' hΓ).1 ?_
  rw [← hwd, ae_withDensity_iff (Measure.measurable_rnDeriv _ _)]
  refine (ae_restrict_iff' hΓ).2 ?_
  filter_upwards [h.rnDeriv_smul_eq hn hΩ hu he hg, h.ae_rnDeriv_lipGraph hn hΩ hu he hg,
    h.rnDeriv_lipGraph_eq hn hΩ hu he hg] with x h1 h2 h3 hxΓ ha
  obtain ⟨hlt, h2⟩ := h2 hxΓ
  obtain ⟨-, hxΩ, -⟩ := h2 ha
  have h3 := h3 hxΓ
  rw [indicator_of_mem hxΩ] at h3
  set a := (m.restrict Γ).rnDeriv (μ.restrict Γ) x
  have hapos : 0 < a.toReal := ENNReal.toReal_pos ha hlt.ne
  have haJ : a.toReal = BV.gaussGreenConst (E n) * ‖graphJump u e g x‖ := by
    rw [h3, ENNReal.toReal_ofReal (by positivity)]
  have h1 := h1 hxΓ hxΩ
  have hJ0 : 0 < ‖graphJump u e g x‖ := by
    rw [haJ] at hapos
    exact pos_of_mul_pos_right hapos hc0.le
  calc σ x = a.toReal⁻¹ • (a.toReal • σ x) := by rw [smul_smul, inv_mul_cancel₀ hapos.ne', one_smul]
    _ = ‖graphJump u e g x‖⁻¹ • graphJump u e g x := by
      rw [h1, smul_smul, haJ]
      congr 1
      field_simp

/-- **The jump formula, integral form**: `∫_B σ dm = c ∫_B (γ⁺ - γ⁻) ⊙ ν_Γ dℋ^{n-1}` for
measurable `B ⊆ Γ ∩ Ω`. -/
theorem IsStrain.setIntegral_lipGraph (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {B : Set (E n)}
    (hB : MeasurableSet B) (hBΓ : B ⊆ BV.lipGraph e g ∩ Ω) :
    ∫ x in B, σ x ∂m =
      BV.gaussGreenConst (E n) • ∫ x in B, graphJump u e g x ∂μH[(n : ℝ) - 1] := by
  set μ : Measure (E n) := μH[(n : ℝ) - 1]
  set Γ := BV.lipGraph e g
  have hΓ : MeasurableSet Γ := (BV.isClosed_lipGraph e hg.continuous).measurableSet
  have := sigmaFinite_lipGraph hn he hg
  have := h.sigmaFinite hΩ
  have hwd : (μ.restrict Γ).withDensity ((m.restrict Γ).rnDeriv (μ.restrict Γ)) = m.restrict Γ :=
    Measure.withDensity_rnDeriv_eq _ _ (h.restrict_lipGraph_ac hn hΩ hu hg)
  have hres : ∀ ν : Measure (E n), (ν.restrict Γ).restrict B = ν.restrict B := fun ν ↦ by
    rw [Measure.restrict_restrict hB, inter_eq_left.2 (hBΓ.trans inter_subset_left)]
  rw [← hres m, ← hwd, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (Measure.measurable_rnDeriv _ _) (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _)) _ hB,
    ← integral_smul, hres μ]
  refine setIntegral_congr_ae hB ?_
  filter_upwards [h.rnDeriv_smul_eq hn hΩ hu he hg] with x hx hxB
  exact hx (hBΓ hxB).1 (hBΓ hxB).2

/-- **Integrability of the jump**: `(γ⁺ - γ⁻) ⊙ ν_Γ` is `ℋ^{n-1}`-integrable on measurable
`B ⊆ Γ ∩ Ω` with `m(B) < ∞` (for instance `B = Γ ∩ K`, `K ⊆ Ω` compact). -/
theorem IsStrain.integrableOn_graphJump (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {B : Set (E n)}
    (hB : MeasurableSet B) (hBΓ : B ⊆ BV.lipGraph e g ∩ Ω) (hmB : m B ≠ ∞) :
    IntegrableOn (graphJump u e g) B μH[(n : ℝ) - 1] := by
  set μ : Measure (E n) := μH[(n : ℝ) - 1]
  set Γ := BV.lipGraph e g
  have : NeZero n := ⟨by omega⟩
  have hc0 : 0 < BV.gaussGreenConst (E n) := BV.gaussGreenConst_pos
  set a := (m.restrict Γ).rnDeriv (μ.restrict Γ)
  have hae : ∀ᵐ x ∂μ.restrict B, graphJump u e g x =
      ((a x).toReal / BV.gaussGreenConst (E n)) • σ x := by
    refine (ae_restrict_iff' hB).2 ?_
    filter_upwards [h.rnDeriv_smul_eq hn hΩ hu he hg] with x hx hxB
    rw [div_eq_inv_mul, ← smul_smul, hx (hBΓ hxB).1 (hBΓ hxB).2, smul_smul,
      inv_mul_cancel₀ hc0.ne', one_smul]
  refine ⟨((((Measure.measurable_rnDeriv _ _).ennreal_toReal.div_const _).stronglyMeasurable.smul
    h.measurable.stronglyMeasurable).aestronglyMeasurable).congr (hae.mono fun x hx ↦ hx.symm), ?_⟩
  have hm := congrArg (fun ν : Measure (E n) ↦ ν B) (h.restrict_lipGraph hn hΩ hu he hg)
  rw [Measure.restrict_apply hB, inter_eq_left.2 hBΓ, withDensity_apply _ hB,
    Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_restrict hB,
    inter_eq_left.2 hBΓ, smul_eq_mul] at hm
  have hlt : ENNReal.ofReal (BV.gaussGreenConst (E n)) * ∫⁻ x in B, ‖graphJump u e g x‖ₑ ∂μ < ∞ :=
    hm ▸ hmB.lt_top
  exact ENNReal.lt_top_of_mul_ne_top_right hlt.ne (by simp [hc0])

/-- **Integrability of `γ⁺ - γ⁻`** on measurable `B ⊆ Γ ∩ Ω` with `m(B) < ∞`. -/
theorem IsStrain.integrableOn_sideTrace_sub (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {B : Set (E n)}
    (hB : MeasurableSet B) (hBΓ : B ⊆ BV.lipGraph e g ∩ Ω) (hmB : m B ≠ ∞) :
    IntegrableOn (fun x ↦ sideTrace u {y | 0 < BV.graphHeight e g y} x -
      sideTrace u {y | BV.graphHeight e g y < 0} x) B μH[(n : ℝ) - 1] := by
  have hcont := (BV.lipschitzWith_graphHeight he hg).continuous
  obtain ⟨Fp, hFp, hFpΩ⟩ := exists_stronglyMeasurable_sideTrace hΩ hu.aestronglyMeasurable
    (S := {y | 0 < BV.graphHeight e g y}) (measurableSet_lt measurable_const hcont.measurable)
  obtain ⟨Fm, hFm, hFmΩ⟩ := exists_stronglyMeasurable_sideTrace hΩ hu.aestronglyMeasurable
    (S := {y | BV.graphHeight e g y < 0}) (measurableSet_lt hcont.measurable measurable_const)
  have hN₁ : μH[(n : ℝ) - 1] {x ∈ BV.lipGraph e g |
      ¬ DifferentiableAt ℝ (BV.graphHeight e g) x} = 0 := by
    have := BV.hausdorffMeasure_lipGraph_not_differentiableAt (m := n - 1)
      (by rw [finrank_euclideanSpace_fin]; omega) he hg
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  refine Integrable.mono' ((h.integrableOn_graphJump hn hΩ hu he hg hB hBΓ hmB).norm.const_mul
    √2) ((hFp.sub hFm).aestronglyMeasurable.congr ?_) ?_
  · refine (ae_restrict_iff' hB).2 (ae_of_all _ fun x hx ↦ ?_)
    simp only [Pi.sub_apply]
    rw [hFpΩ (hBΓ hx).2, hFmΩ (hBΓ hx).2]
  · refine (ae_restrict_iff' hB).2 ?_
    filter_upwards [compl_mem_ae_iff.2 hN₁] with x hx hxB
    have hd : DifferentiableAt ℝ (BV.graphHeight e g) x := by
      by_contra hd
      exact hx ⟨(hBΓ hxB).1, hd⟩
    exact norm_le_symProd (BV.norm_graphNormal he hd)

end Graph

end BD
