/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Jump.Formula
import BV.GMT.GraphDifferentiation

/-!
# Flatness of the strain at jump points

Let `u ∈ BD_loc(Ω)` with `IsStrain Ω u m σ`, `Γ = lipGraph e g` a Lipschitz graph with normal
`ν_Γ = graphNormal e g`, `γ^±` the traces of `u` on the two sides of `Γ`, and
`w = twoValued e g a b` the field equal to `a` above and to `b` below `Γ`. The strain of `u - w`
is `Eu - Ew`, with cancellation on `Γ`: with `c = gaussGreenConst` (so that `c ℋ^{n-1}` is the
normalized Hausdorff measure),

    |E(u - w)| = |Eu| ⌞ (Ω ∖ Γ) + |(γ⁺ - γ⁻ - (a - b)) ⊙ ν_Γ| c ℋ^{n-1} ⌞ (Γ ∩ Ω).

Consequently, at `ℋ^{n-1}`-a.e. jump point `x ∈ J_u`, for every jump triple `(ν, a, b)` at `x`
there is a Lipschitz graph `Γ` through `x` with `ν_Γ(x) = ν` such that
`r^{1-n} |E(u - twoValued e g a b)|(B_r(x)) → 0`: the strain is flat at jump points.

## Proof

The distributional identity follows from `Eu = σ m`, the jump formula on `Γ`
(`IsStrain.rnDeriv_smul_eq`) and `Ew = c (a - b) ⊙ ν_Γ ℋ^{n-1} ⌞ Γ` (`integral_twoValued`); the
measure `|E(u - w)|` is computed with `isStrain_withDensity` for the measure
`m ⌞ (Ω ∖ Γ) + c ℋ^{n-1} ⌞ (Γ ∩ Ω)`. For the flatness, cover `J_u` by Lipschitz graphs; at
`ℋ^{n-1}`-a.e. `x ∈ Γ ∩ J_u` the density of `|Eu| ⌞ (Ω ∖ Γ)` vanishes and `x` is a Lebesgue point of
`γ⁺ - γ⁻` on `Γ` (`BV.ae_tendsto_measure_ball_lipGraph_of_isOpen`,
`BV.ae_tendsto_lintegral_lipGraph_of_isOpen`), and the jump triple is `(ν_Γ, γ⁺, γ⁻)` or
`(-ν_Γ, γ⁻, γ⁺)` (`InBDloc.ae_jump_triple_eq`); in the second case the orientation of `Γ` is
reversed (`BV.graphNormal_neg`).

## Main declarations

* `IsStrain.congr_ae`, `InBDloc.congr_ae`: the strain depends only on the class of `u`.
* `IsStrain.setIntegral_mul_lipGraph`: `∫_B φ σ dm = c ∫_B φ (γ⁺ - γ⁻) ⊙ ν_Γ dℋ^{n-1}`.
* `IsStrain.isStrain_sub_twoValued`, `IsStrain.strainMeasure_sub_twoValued`: the strain of `u - w`.
* `InBDloc.ae_tendsto_strain_sub_twoValued`: flatness on a given graph, with `a = γ⁺(x)`,
  `b = γ⁻(x)`.
* `InBDloc.ae_flat_jump`: flatness at jump points, for every jump triple.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-! ### The strain depends only on the class of `u` -/

theorem IsStrain.congr_ae {v : E n → E n} (h : IsStrain Ω u m σ) (huv : u =ᵐ[volume] v) :
    IsStrain Ω v m σ := by
  refine ⟨h.finite_on_compacts, h.null_compl, h.measurable, h.norm_eq_one,
    fun φ hφ hs hsupp i j ↦ ?_⟩
  rw [← h.integral_eq φ hφ hs hsupp i j]
  exact integral_congr_ae (huv.mono fun x hx ↦ by simp only [hx])

theorem InBDloc.congr_ae {v : E n → E n} (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    (huv : u =ᵐ[volume] v) : InBDloc Ω v ∧ strainMeasure Ω v = strainMeasure Ω u := by
  obtain ⟨σ, hσ⟩ := hu.exists_density hΩ
  have h := hσ.congr_ae huv
  exact ⟨⟨LocallyIntegrableOn.congr (ae_restrict_of_ae huv) hu.1, _, _, h⟩, strainMeasure_eq hΩ h⟩

theorem IsStrain.restrict_inter (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ) (S : Set (E n)) :
    m.restrict (Ω ∩ S) = m.restrict S := by
  rw [← Measure.restrict_restrict hΩ.measurableSet, Measure.restrict_eq_self_of_ae_mem]
  exact ae_restrict_of_ae (ae_iff.2 h.null_compl)

theorem symProd_sub_left (a a' b : E n) : symProd a b - symProd a' b = symProd (a - a') b := by
  ext p
  simp only [symProd, PiLp.sub_apply]
  ring

/-! ### The strain of `u` minus a two-valued field -/

section Graph

variable {e : E n} {g : E n → ℝ} {L : ℝ≥0}

/-- **The jump formula with a weight**: `∫_B φ σ_p dm = c ∫_B φ ((γ⁺ - γ⁻) ⊙ ν_Γ)_p dℋ^{n-1}` for
measurable `B ⊆ Γ ∩ Ω`. -/
theorem IsStrain.setIntegral_mul_lipGraph (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) {B : Set (E n)}
    (hB : MeasurableSet B) (hBΓ : B ⊆ BV.lipGraph e g ∩ Ω) (f : E n → ℝ) (p : Fin n × Fin n) :
    ∫ x in B, f x * σ x p ∂m =
      BV.gaussGreenConst (E n) * ∫ x in B, f x * graphJump u e g x p ∂μH[(n : ℝ) - 1] := by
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
    ← integral_const_mul, hres μ]
  refine setIntegral_congr_ae hB ?_
  filter_upwards [h.rnDeriv_smul_eq hn hΩ hu he hg] with x hx hxB
  have := congrArg (fun M : Mat n ↦ f x * M p) (hx (hBΓ hxB).1 (hBΓ hxB).2)
  simp only [PiLp.smul_apply, smul_eq_mul] at this ⊢
  linear_combination this

/-- **The strain of `u - w`**, `w = twoValued e g a b`: `E(u - w)` is
`Eu ⌞ (Ω ∖ Γ) + ((γ⁺ - γ⁻) ⊙ ν_Γ - (a - b) ⊙ ν_Γ) c ℋ^{n-1} ⌞ (Γ ∩ Ω)`, so that
`|E(u - w)| = |Eu| ⌞ (Ω ∖ Γ) + |(γ⁺ - γ⁻ - (a - b)) ⊙ ν_Γ| c ℋ^{n-1} ⌞ (Γ ∩ Ω)`. -/
theorem IsStrain.isStrain_sub_twoValued (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) (a b : E n) :
    ∃ τ : E n → Mat n, IsStrain Ω (fun x ↦ u x - twoValued e g a b x)
      (m.restrict (Ω \ BV.lipGraph e g) +
        (ENNReal.ofReal (BV.gaussGreenConst (E n)) •
          μH[(n : ℝ) - 1].restrict (BV.lipGraph e g ∩ Ω)).withDensity
            fun x ↦ ‖graphJump u e g x - symProd (a - b) (BV.graphNormal e g x)‖ₑ) τ := by
  set μ : Measure (E n) := μH[(n : ℝ) - 1]
  set Γ := BV.lipGraph e g
  set c := BV.gaussGreenConst (E n)
  have : NeZero n := ⟨by omega⟩
  have hc0 : 0 < c := BV.gaussGreenConst_pos
  have hΓ : MeasurableSet Γ := (BV.isClosed_lipGraph e hg.continuous).measurableSet
  have hΓΩ : MeasurableSet (Γ ∩ Ω) := hΓ.inter hΩ.measurableSet
  have hΩΓ : MeasurableSet (Ω \ Γ) := hΩ.measurableSet.diff hΓ
  have hfin := isFiniteMeasureOnCompacts_lipGraph hn he hg
  obtain ⟨F, hF, hFΩ⟩ := exists_stronglyMeasurable_graphJump hΩ hu he hg
  set D : E n → Mat n := fun x ↦ symProd (a - b) (BV.graphNormal e g x) with hD_def
  have hD : Measurable D :=
    (continuous_symProd.comp (continuous_const.prodMk continuous_id)).measurable.comp
      (BV.measurable_graphNormal e g)
  have hDle : ∀ x, ‖D x‖ ≤ ‖a - b‖ := fun x ↦ (norm_symProd_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (BV.norm_graphNormal_le e g x))
  set κ₁ := m.restrict (Ω \ Γ)
  set κ₂ := ENNReal.ofReal c • μ.restrict (Γ ∩ Ω) with hκ₂
  set H : E n → Mat n := Γ.indicator (fun x ↦ F x - D x) + Γᶜ.indicator σ with hH
  have hHm : Measurable H :=
    ((hF.measurable.sub hD).indicator hΓ).add (h.measurable.indicator hΓ.compl)
  have hH₁ : ∀ x ∈ Ω \ Γ, H x = σ x := fun x hx ↦ by
    simp [hH, indicator_of_notMem hx.2, indicator_of_mem (show x ∈ Γᶜ from hx.2)]
  have hH₂ : ∀ x ∈ Γ ∩ Ω, H x = graphJump u e g x - D x := fun x hx ↦ by
    simp [hH, indicator_of_mem hx.1, indicator_of_notMem (show x ∉ Γᶜ from not_not.2 hx.1),
      hFΩ hx.2]
  -- integrability on compact subsets of `Ω`
  have hJi : ∀ K ⊆ Ω, IsCompact K → IntegrableOn (graphJump u e g) (Γ ∩ K) μ := fun K hK hKc ↦
    h.integrableOn_graphJump hn hΩ hu he hg (hΓ.inter hKc.measurableSet)
      (fun x hx ↦ ⟨hx.1, hK hx.2⟩)
      ((measure_mono inter_subset_right).trans_lt (h.finite_on_compacts K hK hKc)).ne
  have hDi : ∀ K : Set (E n), IsCompact K → IntegrableOn D (Γ ∩ K) μ := fun K hKc ↦ by
    refine IntegrableOn.of_bound ?_ hD.aestronglyMeasurable ‖a - b‖ (ae_of_all _ hDle)
    have := hfin.lt_top_of_isCompact hKc
    rwa [Measure.restrict_apply hKc.measurableSet, inter_comm] at this
  have hf₁ : ∀ K ⊆ Ω, IsCompact K → IntegrableOn H K κ₁ := fun K hK hKc ↦ by
    have h1 : IntegrableOn σ K κ₁ := (h.integrableOn K hK hKc).mono_measure
      Measure.restrict_le_self
    refine h1.congr ?_
    refine ae_restrict_of_ae ((ae_restrict_iff' hΩΓ).2 (ae_of_all _ fun x hx ↦ (hH₁ x hx).symm))
  have hf₂ : ∀ K ⊆ Ω, IsCompact K → IntegrableOn H K κ₂ := fun K hK hKc ↦ by
    rw [IntegrableOn, Measure.restrict_smul]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [Measure.restrict_restrict hKc.measurableSet]
    have h1 : IntegrableOn (fun x ↦ graphJump u e g x - D x) (Γ ∩ K) μ :=
      (hJi K hK hKc).sub (hDi K hKc)
    refine (h1.mono_set (show K ∩ (Γ ∩ Ω) ⊆ Γ ∩ K from fun x hx ↦ ⟨hx.2.1, hx.1⟩)).congr ?_
    refine (ae_restrict_iff' (hKc.measurableSet.inter hΓΩ)).2
      (ae_of_all _ fun x hx ↦ (hH₂ x hx.2).symm)
  have hκΩ : (κ₁ + κ₂) Ωᶜ = 0 := by
    rw [add_apply, smul_apply, Measure.restrict_apply hΩ.measurableSet.compl,
      Measure.restrict_apply hΩ.measurableSet.compl]
    have h1 : Ωᶜ ∩ (Ω \ Γ) = ∅ := by ext x; simp +contextual
    have h2 : Ωᶜ ∩ (Γ ∩ Ω) = ∅ := by ext x; simp +contextual
    simp [h1, h2]
  have hw : LocallyIntegrableOn (twoValued e g a b) Ω :=
    (inBDloc_twoValued hn he hg a b).1.mono_set (subset_univ Ω)
  have key := isStrain_withDensity (Ω := Ω) (u := fun x ↦ u x - twoValued e g a b x)
    (κ := κ₁ + κ₂) hHm hκΩ
    (fun K hK hKc ↦ integrableOn_add_measure.2 ⟨hf₁ K hK hKc, hf₂ K hK hKc⟩)
    fun φ hφ hs hsupp i j ↦ by
      have hφ0 : ∀ x ∉ Ω, φ x = 0 := fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hsupp h')
      -- the left-hand side
      have hsplit : (fun x ↦ ((u x - twoValued e g a b x) i * pderiv j φ x +
          (u x - twoValued e g a b x) j * pderiv i φ x) / 2) =
          fun x ↦ (u x i * pderiv j φ x + u x j * pderiv i φ x) / 2 -
            (twoValued e g a b x i * pderiv j φ x + twoValued e g a b x j * pderiv i φ x) / 2 := by
        funext x; simp only [PiLp.sub_apply]; ring
      rw [hsplit, integral_sub (integrable_strain_pairing hu hφ hs hsupp i j)
        (integrable_strain_pairing hw hφ hs hsupp i j), h.integral_eq φ hφ hs hsupp i j,
        integral_twoValued hn he hg a b hφ hs i j]
      -- the right-hand side
      rw [integral_add_measure (integrable_entry_mul hf₁ hφ.continuous hs hsupp _)
        (integrable_entry_mul hf₂ hφ.continuous hs hsupp _)]
      have e0 : ∫ x, φ x * H x (i, j) ∂κ₂ = c * ∫ x in Γ ∩ Ω, φ x * H x (i, j) ∂μ := by
        rw [hκ₂, integral_smul_measure, ENNReal.toReal_ofReal hc0.le, smul_eq_mul]
      have e1 : ∫ x, φ x * H x (i, j) ∂κ₁ = ∫ x in Ω \ Γ, φ x * σ x (i, j) ∂m :=
        setIntegral_congr_fun hΩΓ fun x hx ↦ by simp only [hH₁ x hx]
      have hJφ : Integrable (fun x ↦ φ x * graphJump u e g x (i, j)) (μ.restrict (Γ ∩ Ω)) := by
        have := integrable_entry_mul (Ω := Ω) (κ := μ.restrict (Γ ∩ Ω)) (a := graphJump u e g)
          (fun K hK hKc ↦ by
            rw [IntegrableOn, Measure.restrict_restrict hKc.measurableSet]
            exact (hJi K hK hKc).mono_set fun x hx ↦ ⟨hx.2.1, hx.1⟩) hφ.continuous hs hsupp (i, j)
        exact this
      have hDφ : Integrable (fun x ↦ φ x * D x (i, j)) (μ.restrict (Γ ∩ Ω)) := by
        have := integrable_entry_mul (Ω := Ω) (κ := μ.restrict (Γ ∩ Ω)) (a := D)
          (fun K hK hKc ↦ by
            rw [IntegrableOn, Measure.restrict_restrict hKc.measurableSet]
            exact (hDi K hKc).mono_set fun x hx ↦ ⟨hx.2.1, hx.1⟩) hφ.continuous hs hsupp (i, j)
        exact this
      have e2 : ∫ x, φ x * H x (i, j) ∂μ.restrict (Γ ∩ Ω) =
          ∫ x in Γ ∩ Ω, φ x * graphJump u e g x (i, j) ∂μ -
            ∫ x in Γ ∩ Ω, φ x * D x (i, j) ∂μ := by
        rw [← integral_sub hJφ hDφ]
        refine setIntegral_congr_fun hΓΩ fun x hx ↦ ?_
        simp only [hH₂ x hx, PiLp.sub_apply]; ring
      have e3 := h.setIntegral_mul_lipGraph hn hΩ hu he hg hΓΩ subset_rfl φ (i, j)
      have e4 : ∫ x, φ x * σ x (i, j) ∂m = ∫ x in Ω \ Γ, φ x * σ x (i, j) ∂m +
          ∫ x in Γ ∩ Ω, φ x * σ x (i, j) ∂m := by
        have hσi := integrable_entry_mul h.integrableOn hφ.continuous hs hsupp (i, j)
        rw [← integral_add_compl hΓ hσi, add_comm, ← h.restrict_inter hΩ Γᶜ,
          ← h.restrict_inter hΩ Γ, inter_comm Ω Γ]
        rfl
      have e5 : ∫ x, φ x * symProd (a - b) (BV.graphNormal e g x) (i, j) ∂graphMeasure e g =
          c * ∫ x in Γ ∩ Ω, φ x * D x (i, j) ∂μ := by
        rw [graphMeasure, integral_smul_measure, ENNReal.toReal_ofReal hc0.le, smul_eq_mul]
        congr 1
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΓ inter_subset_left
          fun x hx ↦ by simp [hφ0 x fun h' ↦ hx.2 ⟨hx.1, h'⟩]
      rw [e0, e1, e2, e4, e3, e5]
      ring
  have hmeq : (κ₁ + κ₂).withDensity (fun x ↦ ‖H x‖ₑ) = κ₁ + κ₂.withDensity
      fun x ↦ ‖graphJump u e g x - symProd (a - b) (BV.graphNormal e g x)‖ₑ := by
    rw [withDensity_add_measure]
    refine congrArg₂ (· + ·) ?_ ?_
    · conv_rhs => rw [← withDensity_one (μ := κ₁)]
      refine withDensity_congr_ae ?_
      have h1 : ∀ᵐ x ∂κ₁, ‖σ x‖ = 1 := ae_restrict_of_ae h.norm_eq_one
      filter_upwards [h1, ae_restrict_mem hΩΓ] with x hx hxm
      simp only [Pi.one_apply, hH₁ x hxm]
      rw [← ofReal_norm, hx, ENNReal.ofReal_one]
    · refine withDensity_congr_ae (Measure.ae_smul_measure ?_ _)
      filter_upwards [ae_restrict_mem hΓΩ] with x hx
      rw [hH₂ x hx]
  rw [hmeq] at key
  exact ⟨_, key⟩

/-- **The strain of `u - w`**, `w = twoValued e g a b`: `u - w ∈ BD_loc(Ω)` and
`|E(u - w)| = |Eu| ⌞ (Ω ∖ Γ) + |(γ⁺ - γ⁻ - (a - b)) ⊙ ν_Γ| c ℋ^{n-1} ⌞ (Γ ∩ Ω)`. -/
theorem IsStrain.strainMeasure_sub_twoValued (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) (he : ‖e‖ = 1) (hg : LipschitzWith L g) (a b : E n) :
    InBDloc Ω (fun x ↦ u x - twoValued e g a b x) ∧
      strainMeasure Ω (fun x ↦ u x - twoValued e g a b x) =
        m.restrict (Ω \ BV.lipGraph e g) +
          (ENNReal.ofReal (BV.gaussGreenConst (E n)) •
            μH[(n : ℝ) - 1].restrict (BV.lipGraph e g ∩ Ω)).withDensity
              fun x ↦ ‖graphJump u e g x - symProd (a - b) (BV.graphNormal e g x)‖ₑ := by
  obtain ⟨τ, hτ⟩ := h.isStrain_sub_twoValued hn hΩ hu he hg a b
  exact ⟨⟨hu.sub ((inBDloc_twoValued hn he hg a b).1.mono_set (subset_univ Ω)), _, _, hτ⟩,
    strainMeasure_eq hΩ hτ⟩

/-! ### Flatness at jump points -/

/-- **Flatness of the strain on a Lipschitz graph**: at `ℋ^{n-1}`-a.e. `x ∈ Γ ∩ Ω`,
`r^{1-n} |E(u - twoValued e g γ⁺(x) γ⁻(x))|(B_r(x)) → 0`. -/
theorem InBDloc.ae_tendsto_strain_sub_twoValued (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    (he : ‖e‖ = 1) (hg : LipschitzWith L g) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph e g → x ∈ Ω →
      Tendsto (fun r ↦ strainMeasure Ω (fun y ↦ u y - twoValued e g
          (sideTrace u {y | 0 < BV.graphHeight e g y} x)
          (sideTrace u {y | BV.graphHeight e g y < 0} x) y) (ball x r) /
        ENNReal.ofReal (r ^ (n - 1))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨σ, hσ⟩ := hu.exists_density hΩ
  set m := strainMeasure Ω u
  set Γ := BV.lipGraph e g
  set μ : Measure (E n) := μH[(n : ℝ) - 1]
  have hΓ : MeasurableSet Γ := (BV.isClosed_lipGraph e hg.continuous).measurableSet
  have hcont := (BV.lipschitzWith_graphHeight he hg).continuous
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdim : n - 1 + 1 = finrank ℝ (E n) := by rw [finrank_euclideanSpace_fin]; omega
  -- the density of `|Eu|` off `Γ` vanishes
  have h1 := BV.ae_tendsto_measure_ball_lipGraph_of_isOpen hdim he hg hΩ (m.restrict (Ω \ Γ))
    (fun K hK hKc ↦ (Measure.restrict_apply_le _ _).trans_lt (hσ.finite_on_compacts K hK hKc))
    (by
      rw [Measure.restrict_apply (hΓ.inter hΩ.measurableSet)]
      have : Γ ∩ Ω ∩ (Ω \ Γ) = ∅ := by ext x; simp +contextual
      rw [this, measure_empty])
  rw [hcast] at h1
  -- Lebesgue points of `γ⁺ - γ⁻` on `Γ`
  obtain ⟨Fp, hFp, hFpΩ⟩ := exists_stronglyMeasurable_sideTrace hΩ hu.1.aestronglyMeasurable
    (S := {y | 0 < BV.graphHeight e g y}) (measurableSet_lt measurable_const hcont.measurable)
  obtain ⟨Fm, hFm, hFmΩ⟩ := exists_stronglyMeasurable_sideTrace hΩ hu.1.aestronglyMeasurable
    (S := {y | BV.graphHeight e g y < 0}) (measurableSet_lt hcont.measurable measurable_const)
  have h2 := BV.ae_tendsto_lintegral_lipGraph_of_isOpen hdim he hg hΩ (f := fun y ↦ Fp y - Fm y)
    fun K hK hKc ↦ by
      rw [hcast]
      refine (hσ.integrableOn_sideTrace_sub hn hΩ hu.1 he hg (hΓ.inter hKc.measurableSet)
        (fun x hx ↦ ⟨hx.1, hK hx.2⟩) ((measure_mono inter_subset_right).trans_lt
          (hσ.finite_on_compacts K hK hKc)).ne).congr_fun (fun x hx ↦ ?_)
        (hΓ.inter hKc.measurableSet)
      simp only [hFpΩ (hK hx.2), hFmΩ (hK hx.2)]
  rw [hcast] at h2
  filter_upwards [h1, h2] with x k1 k2 hxΓ hxΩ
  set a := sideTrace u {y | 0 < BV.graphHeight e g y} x
  set b := sideTrace u {y | BV.graphHeight e g y < 0} x
  have hfx : Fp x - Fm x = a - b := by rw [← hFpΩ hxΩ, ← hFmΩ hxΩ]
  have k1 := k1 hxΓ hxΩ
  have k2 := k2 hxΓ hxΩ
  rw [hfx] at k2
  obtain ⟨-, hmeq⟩ := hσ.strainMeasure_sub_twoValued hn hΩ hu.1 he hg a b
  set c := ENNReal.ofReal (BV.gaussGreenConst (E n))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using k1.add (ENNReal.Tendsto.const_mul (a := c) k2 (Or.inr ENNReal.ofReal_ne_top)))
    (fun _ ↦ bot_le) fun r ↦ ?_
  have hpt : ∀ y ∈ ball x r ∩ (Γ ∩ Ω),
      ‖graphJump u e g y - symProd (a - b) (BV.graphNormal e g y)‖ₑ ≤ ‖Fp y - Fm y - (a - b)‖ₑ := by
    intro y hy
    rw [graphJump, symProd_sub_left, hFpΩ hy.2.2, hFmΩ hy.2.2, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_symProd_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (BV.norm_graphNormal_le e g y)))
  have hI : ∫⁻ y in ball x r ∩ (Γ ∩ Ω),
      ‖graphJump u e g y - symProd (a - b) (BV.graphNormal e g y)‖ₑ ∂μ ≤
        ∫⁻ y in Γ ∩ ball x r, ‖Fp y - Fm y - (a - b)‖ₑ ∂μ :=
    (setLIntegral_mono' (measurableSet_ball.inter (hΓ.inter hΩ.measurableSet)) hpt).trans
      (lintegral_mono_set fun y hy ↦ ⟨hy.2.1, hy.1⟩)
  dsimp only
  rw [hmeq, add_apply, withDensity_apply _ measurableSet_ball, Measure.restrict_smul,
    lintegral_smul_measure, Measure.restrict_restrict measurableSet_ball, smul_eq_mul,
    ← mul_div_assoc, ← ENNReal.add_div]
  gcongr

/-- **Flatness of the strain at jump points**: at `ℋ^{n-1}`-a.e. `x ∈ J_u`, for every jump triple
`(ν, a, b)` at `x` there is a Lipschitz graph `Γ = lipGraph e g` through `x`, differentiable at `x`
with normal `ν_Γ(x) = ν`, such that `r^{1-n} |E(u - twoValued e g a b)|(B_r(x)) → 0`. -/
theorem InBDloc.ae_flat_jump (hn : 2 ≤ n) (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ jumpSetL1 Ω u → ∀ ν a b : E n, ‖ν‖ = 1 → a ≠ b →
      MeanLimit u (halfBall x ν) a → MeanLimit u (halfBall x (-ν)) b →
      ∃ (e : E n) (g : E n → ℝ) (L : ℝ≥0), ‖e‖ = 1 ∧ LipschitzWith L g ∧
        x ∈ BV.lipGraph e g ∧ DifferentiableAt ℝ (BV.graphHeight e g) x ∧
        BV.graphNormal e g x = ν ∧
        Tendsto (fun r ↦ strainMeasure Ω (fun y ↦ u y - twoValued e g a b y) (ball x r) /
          ENNReal.ofReal (r ^ (n - 1))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨σ, hσ⟩ := hu.exists_density hΩ
  obtain ⟨T, ⟨E', G, L', hE', hG', hT⟩, h0⟩ := hu.exists_isGraphRectifiable_jumpSetL1 hn hΩ
  have hi : ∀ i, ∀ᵐ x ∂μH[(n : ℝ) - 1], x ∈ BV.lipGraph (E' i) (G i) → x ∈ Ω →
      DifferentiableAt ℝ (BV.graphHeight (E' i) (G i)) x ∧
      (∀ ν a b : E n, ‖ν‖ = 1 → a ≠ b →
        MeanLimit u (halfBall x ν) a → MeanLimit u (halfBall x (-ν)) b →
        (sideTrace u {y | 0 < BV.graphHeight (E' i) (G i) y} x = a ∧
          sideTrace u {y | BV.graphHeight (E' i) (G i) y < 0} x = b ∧
          BV.graphNormal (E' i) (G i) x = ν) ∨
        (sideTrace u {y | 0 < BV.graphHeight (E' i) (G i) y} x = b ∧
          sideTrace u {y | BV.graphHeight (E' i) (G i) y < 0} x = a ∧
          BV.graphNormal (E' i) (G i) x = -ν)) ∧
      Tendsto (fun r ↦ strainMeasure Ω (fun y ↦ u y - twoValued (E' i) (G i)
          (sideTrace u {y | 0 < BV.graphHeight (E' i) (G i) y} x)
          (sideTrace u {y | BV.graphHeight (E' i) (G i) y < 0} x) y) (ball x r) /
        ENNReal.ofReal (r ^ (n - 1))) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    filter_upwards [compl_mem_ae_iff.2
      (hausdorffMeasure_lipGraph_not_differentiableAt hn (hE' i) (hG' i)),
      hu.ae_jump_triple_eq hn hΩ (hE' i) (hG' i),
      hu.ae_tendsto_strain_sub_twoValued hn hΩ (hE' i) (hG' i)] with x hd h1 h2 hxΓ hxΩ
    refine ⟨?_, h1 hxΓ hxΩ, h2 hxΓ hxΩ⟩
    by_contra hc
    exact hd ⟨hxΓ, hc⟩
  filter_upwards [ae_all_iff.2 hi, compl_mem_ae_iff.2 h0] with x hx hx0 hxJ ν a b hν hab ha hb
  have hxT : x ∈ T := by
    by_contra h'
    exact hx0 ⟨hxJ, h'⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (hT hxT)
  obtain ⟨hd, htr, hlim⟩ := hx i hxi hxJ.1
  rcases htr ν a b hν hab ha hb with ⟨hp, hm, hν'⟩ | ⟨hp, hm, hν'⟩
  · refine ⟨E' i, G i, L' i, hE' i, hG' i, hxi, hd, hν', ?_⟩
    rwa [hp, hm] at hlim
  · -- reverse the orientation of the graph
    refine ⟨-E' i, fun y ↦ -G i y, L' i, by rw [norm_neg, hE' i], (hG' i).neg,
      by rwa [BV.lipGraph_neg], ?_, by rw [BV.graphNormal_neg, hν', neg_neg], ?_⟩
    · rw [BV.graphHeight_neg]
      exact hd.neg
    rw [hp, hm] at hlim
    have hae : (fun y ↦ u y - twoValued (E' i) (G i) b a y) =ᵐ[volume]
        fun y ↦ u y - twoValued (-E' i) (fun y ↦ -G i y) a b y := by
      filter_upwards [compl_mem_ae_iff.2 (volume_lipGraph (by omega) (hE' i) (hG' i))] with y hy
      have hy' : BV.graphHeight (E' i) (G i) y ≠ 0 := hy
      simp only [twoValued, BV.graphHeight_neg]
      rcases lt_or_gt_of_ne hy' with h' | h'
      · simp [h', not_lt.2 h'.le]
      · simp [h', not_lt.2 h'.le]
    obtain ⟨hinb, -⟩ := hσ.strainMeasure_sub_twoValued hn hΩ hu.1 (hE' i) (hG' i) b a
    rw [(hinb.congr_ae hΩ hae).2]
    exact hlim

end Graph

end BD
