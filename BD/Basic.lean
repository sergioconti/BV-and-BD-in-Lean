/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Defs

/-!
# Functions of bounded deformation: the definitions are the intended ones

## Main declarations

* `IsStrain.measure_unique`, `strainMeasure_eq`: `|Eu|` is determined by `u`.
* `IsStrain.density_unique`: so is the density `dEu/d|Eu|`.
* `InBD.exists_vectorMeasure`: for `u ∈ BD(Ω)`, `Eu` is a matrix-valued measure in the sense of
  Mathlib (`VectorMeasure`), and `|Eu|` is its total variation.
* `isStrain_of_contDiff`, `strainMeasure_of_contDiff`: for `v ∈ C¹`, `|Ev|` has density
  `|(Dv + Dvᵀ)/2|`.
* `meanOsc_eq_zero_iff`: `ω_u(x) = 0` if and only if `u` has a limit in mean at `x`.
* `jumpSetL1_subset`: the jump set of Ambrosio, Coscia and Dal Maso is contained in the one
  defined with limits in measure.
* `discontinuitySet_eq_iUnion`, `mem_discontinuitySet_iff`: `D(u) = ⋃ₖ D_{1/k}(u)` is the set of
  points without limit in mean.
* `approxDiscSetMeas_subset_discontinuitySet`: a point without approximate limit (in measure) has
  no limit in mean.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n}

/-! ## Uniqueness -/

/-- A measure that is finite on compact subsets of an open set and vanishes outside is
σ-finite. -/
theorem IsStrain.sigmaFinite {m : Measure (E n)} {σ : E n → Mat n} (hΩ : IsOpen Ω)
    (h : IsStrain Ω u m σ) : SigmaFinite m := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let K : ℕ → Set (E n) := fun k => Subtype.val '' (compactCovering Ω k)
  have hK : ∀ k, m (K k) < ⊤ := fun k =>
    h.finite_on_compacts _ (by rintro _ ⟨x, _, rfl⟩; exact x.2)
      ((isCompact_compactCovering Ω k).image continuous_subtype_val)
  refine ⟨⟨⟨fun k => K k ∪ Ωᶜ, fun _ => trivial, fun k => ?_, ?_⟩⟩⟩
  · exact (measure_union_le _ _).trans_lt (by rw [h.null_compl, add_zero]; exact hK k)
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ Ω
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (iUnion_compactCovering Ω ▸ mem_univ (⟨x, hx⟩ : Ω))
      exact mem_iUnion.mpr ⟨k, Or.inl ⟨_, hk, rfl⟩⟩
    · exact mem_iUnion.mpr ⟨0, Or.inr hx⟩

/-- The two strains of one field have the same densities with respect to their sum. -/
theorem IsStrain.ae_eq {m₁ m₂ : Measure (E n)} {σ₁ σ₂ : E n → Mat n} (hΩ : IsOpen Ω)
    (h₁ : IsStrain Ω u m₁ σ₁) (h₂ : IsStrain Ω u m₂ σ₂) :
    ∀ᵐ x ∂(m₁ + m₂), (m₁.rnDeriv (m₁ + m₂) x).toReal • σ₁ x =
      (m₂.rnDeriv (m₁ + m₂) x).toReal • σ₂ x := by
  have := h₁.sigmaFinite hΩ
  have := h₂.sigmaFinite hΩ
  set κ := m₁ + m₂ with hκ
  have ac₁ : m₁ ≪ κ := Measure.AbsolutelyContinuous.rfl.add_right _
  have ac₂ : m₂ ≪ κ := by rw [hκ, add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right _
  -- bounded on compacts
  have fin : ∀ {m : Measure (E n)} {σ : E n → Mat n}, IsStrain Ω u m σ → ∀ K ⊆ Ω, IsCompact K →
      ∀ {φ : E n → ℝ} (_ : Continuous φ), IntegrableOn (fun x => φ x • σ x) K m := by
    intro m σ h K hK hKc φ hφ
    have hm : IsFiniteMeasure (m.restrict K) := ⟨by simpa using h.finite_on_compacts K hK hKc⟩
    obtain ⟨c, hc⟩ := hKc.exists_bound_of_continuousOn hφ.continuousOn
    refine Integrable.of_bound (hφ.aestronglyMeasurable.smul h.measurable.aestronglyMeasurable) c ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet, ae_restrict_of_ae h.norm_eq_one] with x hx h1
    rw [norm_smul, h1, mul_one]; exact hc x hx
  have key : ∀ᵐ x ∂κ, x ∈ Ω →
      (m₁.rnDeriv κ x).toReal • σ₁ x - (m₂.rnDeriv κ x).toReal • σ₂ x = 0 := by
    have loc : ∀ {m : Measure (E n)} {σ : E n → Mat n}, SigmaFinite m → m ≪ κ → IsStrain Ω u m σ →
        LocallyIntegrableOn (fun x => (m.rnDeriv κ x).toReal • σ x) Ω κ := by
      intro m σ _ ac h
      rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
      intro K hK hKc
      have := fin h K hK hKc (φ := fun _ => 1) continuous_const
      simp only [one_smul] at this
      rw [← integrable_indicator_iff hKc.measurableSet] at this ⊢
      have e : K.indicator (fun x => (m.rnDeriv κ x).toReal • σ x) =
          fun x => (m.rnDeriv κ x).toReal • K.indicator σ x := by
        funext x; by_cases hx : x ∈ K <;> simp [hx]
      rw [e]
      exact (integrable_rnDeriv_smul_iff ac).mpr this
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((loc inferInstance ac₁ h₁).sub (loc inferInstance ac₂ h₂)) fun φ hφ hs hsupp => ?_
    have int : ∀ {m : Measure (E n)} {σ : E n → Mat n}, IsStrain Ω u m σ →
        Integrable (fun x => φ x • σ x) m := by
      intro m σ h
      refine (integrableOn_iff_integrable_of_support_subset ?_).mp
        (fin h _ hsupp hs.isCompact hφ.continuous)
      exact fun x hx => subset_tsupport φ (fun h0 => hx (by simp [h0]))
    have e : ∀ {m : Measure (E n)} {σ : E n → Mat n}, SigmaFinite m → m ≪ κ → IsStrain Ω u m σ →
        Integrable (fun x => φ x • (m.rnDeriv κ x).toReal • σ x) κ ∧
        ∫ x, φ x • (m.rnDeriv κ x).toReal • σ x ∂κ = ∫ x, φ x • σ x ∂m := by
      intro m σ _ ac h
      have c : (fun x => φ x • (m.rnDeriv κ x).toReal • σ x) =
          fun x => (m.rnDeriv κ x).toReal • (φ x • σ x) := by funext x; rw [smul_comm]
      rw [c]
      exact ⟨(integrable_rnDeriv_smul_iff ac).mpr (int h), integral_rnDeriv_smul ac⟩
    obtain ⟨i₁, e₁⟩ := e inferInstance ac₁ h₁
    obtain ⟨i₂, e₂⟩ := e inferInstance ac₂ h₂
    simp only [smul_sub]
    rw [integral_sub i₁ i₂, e₁, e₂, sub_eq_zero]
    ext ⟨i, j⟩
    have pr : ∀ {m : Measure (E n)} {σ : E n → Mat n}, IsStrain Ω u m σ →
        (∫ x, φ x • σ x ∂m) (i, j) = ∫ x, φ x * σ x (i, j) ∂m := by
      intro m σ h
      have := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n × Fin n) (i, j)).integral_comp_comm (int h)
      simpa using this.symm
    rw [pr h₁, pr h₂]
    have a := h₁.integral_eq φ hφ hs hsupp i j
    have b := h₂.integral_eq φ hφ hs hsupp i j
    linarith
  have hout : ∀ᵐ x ∂κ, x ∈ Ω := by
    rw [ae_iff]
    change κ Ωᶜ = 0
    rw [hκ, add_apply, h₁.null_compl, h₂.null_compl, add_zero]
  filter_upwards [key, hout] with x h hx
  exact sub_eq_zero.mp (h hx)

/-- **`|Eu|` is determined by `u`.** -/
theorem IsStrain.measure_unique {m₁ m₂ : Measure (E n)} {σ₁ σ₂ : E n → Mat n} (hΩ : IsOpen Ω)
    (h₁ : IsStrain Ω u m₁ σ₁) (h₂ : IsStrain Ω u m₂ σ₂) : m₁ = m₂ := by
  have := h₁.sigmaFinite hΩ
  have := h₂.sigmaFinite hΩ
  have key := h₁.ae_eq hΩ h₂
  set κ := m₁ + m₂ with hκ
  have ac₁ : m₁ ≪ κ := Measure.AbsolutelyContinuous.rfl.add_right _
  have ac₂ : m₂ ≪ κ := by rw [hκ, add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right _
  -- `|σ| = 1` wherever the density is not zero
  have one : ∀ {m : Measure (E n)} {σ : E n → Mat n}, SigmaFinite m → m ≪ κ → IsStrain Ω u m σ →
      ∀ᵐ x ∂κ, ‖(m.rnDeriv κ x).toReal • σ x‖ = (m.rnDeriv κ x).toReal := by
    intro m σ _ ac h
    have h1 := h.norm_eq_one
    rw [← Measure.withDensity_rnDeriv_eq m κ ac,
      ae_withDensity_iff (Measure.measurable_rnDeriv m κ)] at h1
    filter_upwards [h1] with x hx
    by_cases h0 : m.rnDeriv κ x = 0
    · simp [h0]
    · rw [norm_smul, hx h0, mul_one, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  rw [← Measure.withDensity_rnDeriv_eq m₁ κ ac₁, ← Measure.withDensity_rnDeriv_eq m₂ κ ac₂]
  refine withDensity_congr_ae ?_
  filter_upwards [key, one inferInstance ac₁ h₁, one inferInstance ac₂ h₂,
    Measure.rnDeriv_lt_top m₁ κ, Measure.rnDeriv_lt_top m₂ κ] with x hx n₁ n₂ t₁ t₂
  rw [← ENNReal.toReal_eq_toReal_iff' t₁.ne t₂.ne, ← n₁, ← n₂, hx]

/-- The density `dEu/d|Eu|` is determined by `u`. -/
theorem IsStrain.density_unique {m : Measure (E n)} {σ₁ σ₂ : E n → Mat n} (hΩ : IsOpen Ω)
    (h₁ : IsStrain Ω u m σ₁) (h₂ : IsStrain Ω u m σ₂) : σ₁ =ᵐ[m] σ₂ := by
  have := h₁.sigmaFinite hΩ
  have key := h₁.ae_eq hΩ h₂
  have ac : m ≪ m + m := Measure.AbsolutelyContinuous.rfl.add_right _
  filter_upwards [ac.ae_le key, Measure.rnDeriv_pos ac,
    ac.ae_le (Measure.rnDeriv_lt_top m (m + m))] with x hx hp ht
  exact smul_right_injective _ (ENNReal.toReal_pos hp.ne' ht.ne).ne' hx

/-- `strainMeasure Ω u` is the measure `m` of any representation of `Eu`. -/
theorem strainMeasure_eq {m : Measure (E n)} {σ : E n → Mat n} (hΩ : IsOpen Ω)
    (h : IsStrain Ω u m σ) : strainMeasure Ω u = m := by
  have hex : ∃ m σ, IsStrain Ω u m σ := ⟨m, σ, h⟩
  rw [strainMeasure, dite_eq_left hex]
  obtain ⟨τ, hτ⟩ := hex.choose_spec
  exact hτ.measure_unique hΩ h

/-- For `u ∈ BD_loc(Ω)`, `Eu = σ |Eu|` with `|σ| = 1`. -/
theorem InBDloc.exists_density (hΩ : IsOpen Ω) (hu : InBDloc Ω u) :
    ∃ σ, IsStrain Ω u (strainMeasure Ω u) σ := by
  obtain ⟨m, σ, h⟩ := hu.2
  exact ⟨σ, by rwa [strainMeasure_eq hΩ h]⟩

theorem InBD.inBDloc (hu : InBD Ω u) : InBDloc Ω u := ⟨hu.1.locallyIntegrableOn, hu.2.1⟩

/-- **`|Eu|` is a total variation.** For `u ∈ BD(Ω)` the symmetric gradient is a matrix-valued
measure in the sense of Mathlib, and `|Eu|` is its variation. -/
theorem InBD.exists_vectorMeasure (hΩ : IsOpen Ω) (hu : InBD Ω u) :
    ∃ (σ : E n → Mat n) (μ : VectorMeasure (E n) (Mat n)), IsStrain Ω u (strainMeasure Ω u) σ ∧
      (∀ A, MeasurableSet A → μ A = ∫ x in A, σ x ∂(strainMeasure Ω u)) ∧
      μ.variation = strainMeasure Ω u := by
  obtain ⟨σ, h⟩ := hu.inBDloc.exists_density hΩ
  have : IsFiniteMeasure (strainMeasure Ω u) := ⟨hu.2.2⟩
  have hi : Integrable σ (strainMeasure Ω u) :=
    Integrable.of_bound h.measurable.aestronglyMeasurable 1 (h.norm_eq_one.mono fun x hx => hx.le)
  refine ⟨σ, (strainMeasure Ω u).withDensityᵥ σ, h, fun A hA => withDensityᵥ_apply hi hA, ?_⟩
  rw [Measure.variation_withDensityᵥ hi]
  conv_rhs => rw [← withDensity_one (μ := strainMeasure Ω u)]
  refine withDensity_congr_ae (h.norm_eq_one.mono fun x hx => ?_)
  simp only [Pi.one_apply]
  rw [← ofReal_norm, hx, ENNReal.ofReal_one]

/-! ## Smooth fields -/

theorem continuous_pderiv {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (j : Fin n) :
    Continuous (pderiv j φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem contDiff_coord {v : E n → E n} {k : ℕ∞ω} (hv : ContDiff ℝ k v) (i : Fin n) :
    ContDiff ℝ k fun x => v x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp hv

theorem continuous_symGrad {v : E n → E n} (hv : ContDiff ℝ 1 v) : Continuous (symGrad v) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  exact ((continuous_pderiv (contDiff_coord hv p.1) p.2).add
    (continuous_pderiv (contDiff_coord hv p.2) p.1)).div_const 2

/-- A `C¹` field has the strain measure `|(Dv + Dvᵀ)/2| dx`. -/
theorem isStrain_of_contDiff {v : E n → E n} (hv : ContDiff ℝ 1 v) :
    IsStrain univ v (volume.withDensity fun x => ‖symGrad v x‖ₑ)
      (fun x => ‖symGrad v x‖⁻¹ • symGrad v x) := by
  have hc := continuous_symGrad hv
  have hm : Measurable fun x => ‖symGrad v x‖ₑ := hc.measurable.eNorm
  refine ⟨fun K _ hK => ?_, by simp, ?_, ?_, ?_⟩
  · rw [withDensity_apply _ hK.measurableSet]
    exact (hc.continuousOn.integrableOn_compact hK).2
  · exact hc.measurable.norm.inv.smul hc.measurable
  · rw [ae_withDensity_iff hm]
    refine Eventually.of_forall fun x hx => ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    simpa using hx
  · intro φ hφ hs _ i j
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have ibp : ∀ i j : Fin n, Integrable (fun x => v x i * pderiv j φ x) ∧
        Integrable (fun x => φ x * pderiv j (fun y => v y i) x) ∧
        ∫ x, v x i * pderiv j φ x = - ∫ x, φ x * pderiv j (fun y => v y i) x := by
      intro i j
      have hvi := contDiff_coord hv i
      have s1 : HasCompactSupport (pderiv j φ) :=
        (hs.fderiv (𝕜 := ℝ)).comp_left
          (g := fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) rfl
      have i1 : Integrable (fun x => v x i * pderiv j φ x) :=
        (hvi.continuous.mul (continuous_pderiv hφ1 j)).integrable_of_hasCompactSupport s1.mul_left
      have i2 : Integrable (fun x => pderiv j (fun y => v y i) x * φ x) :=
        ((continuous_pderiv hvi j).mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
      have i3 : Integrable (fun x => v x i * φ x) :=
        (hvi.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun y => v y i) (g := φ) (v := EuclideanSpace.single j 1) i2 i1 i3
        (fun x _ => hvi.differentiable one_ne_zero x) (fun x _ => hφ1.differentiable one_ne_zero x)
      refine ⟨i1, by simpa only [mul_comm] using i2, ?_⟩
      simp only [mul_comm (φ _)]
      exact this
    obtain ⟨a1, b1, e1⟩ := ibp i j
    obtain ⟨a2, b2, e2⟩ := ibp j i
    have l : ∫ x, (v x i * pderiv j φ x + v x j * pderiv i φ x) / 2 =
        - ∫ x, φ x * symGrad v x (i, j) := by
      have : (fun x => φ x * symGrad v x (i, j)) = fun x =>
          (φ x * pderiv j (fun y => v y i) x + φ x * pderiv i (fun y => v y j) x) / 2 := by
        funext x; simp only [symGrad]; ring
      rw [this, integral_div, integral_div, integral_add a1 a2, integral_add b1 b2, e1, e2]
      ring
    rw [l]
    congr 1
    have hfin : ∀ᵐ x : E n, ‖symGrad v x‖ₑ < ⊤ := Eventually.of_forall fun x => eNorm_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [toReal_eNorm, PiLp.smul_apply, smul_eq_mul]
    by_cases h0 : ‖symGrad v x‖ = 0
    · rw [norm_eq_zero.mp h0]; simp
    · field_simp

/-- For `v ∈ C¹`: `|Ev| = |(Dv + Dvᵀ)/2| dx`. -/
theorem strainMeasure_of_contDiff {v : E n → E n} (hv : ContDiff ℝ 1 v) :
    strainMeasure univ v = volume.withDensity fun x => ‖symGrad v x‖ₑ :=
  strainMeasure_eq isOpen_univ (isStrain_of_contDiff hv)

/-- `C¹` fields with compact support belong to `BD(ℝⁿ)`. -/
theorem inBD_of_contDiff {v : E n → E n} (hv : ContDiff ℝ 1 v) (hs : HasCompactSupport v) :
    InBD univ v := by
  refine ⟨(hv.continuous.integrable_of_hasCompactSupport hs).integrableOn,
    ⟨_, _, isStrain_of_contDiff hv⟩, ?_⟩
  rw [strainMeasure_of_contDiff hv, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine ((continuous_symGrad hv).integrable_of_hasCompactSupport ?_).2
  refine hs.mono' fun x hx => ?_
  by_contra hxs
  apply hx
  have h0 : ∀ i j, pderiv j (fun y => v y i) x = 0 := by
    intro i j
    have : (fun y => v y i) =ᶠ[𝓝 x] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hxs).mono fun y hy => by simp [hy]
    rw [pderiv, this.fderiv_eq]; simp
  ext p; simp [symGrad, h0]

/-! ## Limits -/

/-- Limits in `L¹` are limits in measure. -/
theorem MeanLimit.approxLimit {A : ℝ → Set (E n)} {a : E n} (hu : AEStronglyMeasurable u)
    (h : MeanLimit u A a) : ApproxLimit u A a := by
  intro ε hε
  have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  have lim := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal ε)⁻¹) h
    (Or.inr (ENNReal.inv_ne_top.mpr hε'))
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le) ?_
  intro r
  simp only
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  have hm : AEMeasurable (fun y => ‖u y - a‖ₑ) (volume.restrict (A r)) :=
    (hu.sub aestronglyMeasurable_const).eNorm.restrict
  have := meas_ge_le_lintegral_div hm hε' ENNReal.ofReal_ne_top
  rw [ENNReal.div_eq_inv_mul] at this
  refine le_trans (le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _)) this
  rintro y ⟨hy, hy'⟩
  refine ⟨?_, hy⟩
  change ENNReal.ofReal ε ≤ ‖u y - a‖ₑ
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy'

/-- The jump set of [ACD] (limits in `L¹`) is contained in the jump set with limits in measure. -/
theorem jumpSetL1_subset (hu : AEStronglyMeasurable u) : jumpSetL1 Ω u ⊆ jumpSetMeas Ω u := by
  rintro x ⟨hx, ν, a, b, hν, hab, ha, hb⟩
  exact ⟨hx, ν, a, b, hν, hab, ha.approxLimit hu, hb.approxLimit hu⟩

/-- `ω_u(x) = 0` if and only if `u` has a limit in mean at `x`. -/
theorem meanOsc_eq_zero_iff (hu : AEStronglyMeasurable u) (x : E n) :
    meanOsc u x = 0 ↔
      ∃ a, Tendsto (fun r : ℝ => ⨍⁻ y in ball x r, ‖u y - a‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  set f : E n → ℝ → ℝ≥0∞ := fun a r => ⨍⁻ y in ball x r, ‖u y - a‖ₑ with hf
  have tri : ∀ a b r, f a r ≤ f b r + ‖a - b‖ₑ := by
    intro a b r
    have h1 : ∀ y, ‖u y - a‖ₑ ≤ ‖u y - b‖ₑ + ‖a - b‖ₑ := fun y => by
      have := eNorm_sub_le (a := u y - b) (b := a - b)
      rwa [sub_sub_sub_cancel_right] at this
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const]
    have h1 : (((volume.restrict (ball x r)) univ)⁻¹ • volume.restrict (ball x r)) univ ≤ 1 := by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_le_one _
    exact add_le_add le_rfl ((mul_le_mul_right h1 ‖a - b‖ₑ).trans (mul_one _).le)
  have dist : ∀ a b r, 0 < r → ‖a - b‖ₑ ≤ f a r + f b r := by
    intro a b r hr
    have h0 : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr).ne'
    have ht : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have e : ⨍⁻ _ in ball x r, ‖a - b‖ₑ = ‖a - b‖ₑ := by rw [setLAverage_const h0 ht]
    rw [← e, hf]
    simp only [laverage]
    have hm : AEMeasurable (fun y => ‖u y - a‖ₑ)
        (((volume.restrict (ball x r)) univ)⁻¹ • volume.restrict (ball x r)) :=
      ((hu.sub aestronglyMeasurable_const).eNorm.restrict).smul_measure _
    rw [← lintegral_add_left' hm]
    refine lintegral_mono fun y => ?_
    have := eNorm_sub_le (a := u y - b) (b := u y - a)
    rw [sub_sub_sub_cancel_left] at this
    rwa [add_comm]
  constructor
  · intro h0
    have ex : ∀ k : ℕ, ∃ a, limsup (f a) (𝓝[>] 0) < ((k : ℝ≥0∞) + 1)⁻¹ := fun k => by
      have : meanOsc u x < ((k : ℝ≥0∞) + 1)⁻¹ := by
        rw [h0]; exact ENNReal.inv_pos.mpr (by finiteness)
      exact iInf_lt_iff.mp this
    choose a ha using ex
    have ev : ∀ k, ∀ᶠ r in 𝓝[>] (0 : ℝ), f (a k) r < ((k : ℝ≥0∞) + 1)⁻¹ := fun k =>
      eventually_lt_of_limsup_lt (ha k)
    have inv0 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => by simp
    have close : ∀ k l, ‖a k - a l‖ₑ ≤ ((k : ℝ≥0∞) + 1)⁻¹ + ((l : ℝ≥0∞) + 1)⁻¹ := fun k l => by
      obtain ⟨r, ⟨h1, h2⟩, hr⟩ := (((ev k).and (ev l)).and self_mem_nhdsWithin).exists
      exact (dist _ _ r hr).trans (add_le_add h1.le h2.le)
    have cau : CauchySeq a := by
      rw [EMetric.cauchySeq_iff]
      intro ε hε
      have h2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
      obtain ⟨N, hN⟩ := eventually_atTop.mp (inv0.eventually (gt_mem_nhds h2))
      refine ⟨N, fun k hk l hl => ?_⟩
      rw [eDist_eq_eNorm_sub]
      calc _ ≤ _ := close k l
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN k hk) (hN l hl)
        _ = ε := ENNReal.add_halves ε
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete cau
    refine ⟨b, ?_⟩
    have hba : Tendsto (fun k => ‖b - a k‖ₑ) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := b)).sub hb
      rw [sub_self] at this
      simpa using this.eNorm
    have hs : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹ + ‖b - a k‖ₑ) atTop (𝓝 0) := by
      simpa using inv0.add hba
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨k, hk⟩ := (hs.eventually (gt_mem_nhds hε)).exists
    filter_upwards [ev k] with r hr
    exact (tri b (a k) r).trans ((add_le_add hr.le le_rfl).trans hk.le)
  · rintro ⟨a, ha⟩
    exact le_antisymm ((iInf_le _ a).trans ha.limsup_eq.le) bot_le

/-! ## Discontinuity sets -/

theorem defectSet_subset (l : ℝ≥0∞) : defectSet Ω u l ⊆ Ω := fun _ hx => hx.1

/-- `D_λ(u)` decreases as `λ` increases. -/
theorem defectSet_anti {l l' : ℝ≥0∞} (h : l ≤ l') : defectSet Ω u l' ⊆ defectSet Ω u l :=
  fun _ ⟨hx, h'⟩ => ⟨hx, h.trans_lt h'⟩

/-- `D(u) = ⋃ₖ D_{1/k}(u)`. -/
theorem discontinuitySet_eq_iUnion :
    discontinuitySet Ω u = ⋃ k : ℕ, defectSet Ω u (k : ℝ≥0∞)⁻¹ := by
  ext x
  simp only [discontinuitySet, defectSet, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt h.ne'
    exact ⟨k, hx, hk⟩
  · rintro ⟨k, hx, hk⟩
    exact ⟨hx, lt_of_le_of_lt bot_le hk⟩

/-- `D(u)` is the set of points of `Ω` where `u` has no limit in mean. -/
theorem mem_discontinuitySet_iff (hu : AEStronglyMeasurable u) {x : E n} :
    x ∈ discontinuitySet Ω u ↔
      x ∈ Ω ∧ ¬ ∃ a, Tendsto (fun r : ℝ => ⨍⁻ y in ball x r, ‖u y - a‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  simp only [discontinuitySet, defectSet, mem_ofPred_eq, pos_iff_ne_zero, ne_eq,
    meanOsc_eq_zero_iff hu]

/-- If the averages of `|u - a|` on `B_r(x)` tend to `0`, then `u → a` in `L¹` on these balls. -/
theorem meanLimit_ball_of_tendsto {x a : E n}
    (h : Tendsto (fun r : ℝ => ⨍⁻ y in ball x r, ‖u y - a‖ₑ) (𝓝[>] 0) (𝓝 0)) :
    MeanLimit u (ball x) a := by
  have hc : volume (ball (0 : E n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have key : ∀ r : ℝ, 0 < r → (∫⁻ y in ball x r, ‖u y - a‖ₑ) / ENNReal.ofReal (r ^ n) =
      volume (ball (0 : E n) 1) * ⨍⁻ y in ball x r, ‖u y - a‖ₑ := by
    intro r hr
    have hb := Measure.addHaar_ball_of_pos volume x hr
    rw [finrank_euclideanSpace_fin] at hb
    have hr0 : ENNReal.ofReal (r ^ n) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact pow_pos hr n
    have hc0 : volume (ball (0 : E n) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
    rw [setLAverage_eq, hb, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hr0) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, ← mul_assoc,
      mul_comm (volume (ball (0 : E n) 1)), mul_assoc (ENNReal.ofReal (r ^ n))⁻¹,
      ENNReal.mul_inv_cancel hc0 hc, mul_one]
  have := ENNReal.Tendsto.const_mul h (Or.inr hc)
  rw [mul_zero] at this
  exact this.congr' (eventually_nhdsWithin_of_forall fun r hr => (key r hr).symm)

/-- A point without approximate limit has no limit in mean: `approxDiscSetMeas ⊆ D(u)`. -/
theorem approxDiscSetMeas_subset_discontinuitySet (hu : AEStronglyMeasurable u) :
    approxDiscSetMeas Ω u ⊆ discontinuitySet Ω u := by
  rintro x ⟨hx, hno⟩
  refine ⟨hx, pos_iff_ne_zero.mpr fun h0 => hno ?_⟩
  obtain ⟨a, ha⟩ := (meanOsc_eq_zero_iff hu x).mp h0
  exact ⟨a, (meanLimit_ball_of_tendsto ha).approxLimit hu⟩

end BD
