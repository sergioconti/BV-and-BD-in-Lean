/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.Basic

/-!
# Operations on functions of bounded deformation

Restriction to smaller open sets, infinitesimal rigid motions, sums, multiples, and multiplication
with a cutoff function.

## Main declarations

* `exists_isStrain_of_add`: if `Eu = a κ₁ + b κ₂` then `Eu` has a polar decomposition and
  `|Eu| ≤ |a| κ₁ + |b| κ₂`.
* `InBDloc.inBD_ball`: `BD_loc(Ω) ⊆ BD(B)` for balls `B` with closure in `Ω`.
* `InBDloc.densitySet_inter_subset`: `Θ_u` is defined locally.
* `InBDloc.restrict`, `inBDloc_of_contDiff`, `IsRigid.inBDloc`, `InBDloc.add`, `InBDloc.sub`,
  `InBDloc.cutoff`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u v : E n → E n}

/-! ## Integrability -/

theorem continuous_pderiv_test {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin n) :
    Continuous (pderiv j φ) := continuous_pderiv (hφ.of_le (by simp)) j

theorem tsupport_pderiv_subset (φ : E n → ℝ) (j : Fin n) : tsupport (pderiv j φ) ⊆ tsupport φ := by
  refine (closure_mono fun x hx ↦ ?_).trans (tsupport_fderiv_subset ℝ (f := φ))
  intro h0
  exact hx (by simp [pderiv, h0])

theorem hasCompactSupport_pderiv {φ : E n → ℝ} (hs : HasCompactSupport φ) (j : Fin n) :
    HasCompactSupport (pderiv j φ) :=
  hs.of_isClosed_subset (isClosed_tsupport _) (tsupport_pderiv_subset φ j)

/-- A continuous function with compact support in `Ω`, times a function which is integrable on the
compact subsets of `Ω`, is integrable. -/
theorem integrable_test_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Measure (E n)} {a : E n → F}
    (ha : ∀ K ⊆ Ω, IsCompact K → IntegrableOn a K κ) {g : E n → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (hsupp : tsupport g ⊆ Ω) : Integrable (fun x ↦ g x • a x) κ := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport g) fun x hx ↦ ?_).1 ?_
  · exact subset_tsupport g fun h0 ↦ hx (by simp [h0])
  · obtain ⟨c, hc⟩ := hs.exists_bound_of_continuous hg
    exact (ha _ hsupp hs.isCompact).bdd_smul c hg.aestronglyMeasurable (Eventually.of_forall hc)

theorem integrableOn_of_locallyIntegrableOn (hu : LocallyIntegrableOn u Ω) :
    ∀ K ⊆ Ω, IsCompact K → IntegrableOn u K := fun _ hK hKc ↦ hu.integrableOn_compact_subset hK hKc

theorem integrable_coord_mul (hu : LocallyIntegrableOn u Ω) {g : E n → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (hsupp : tsupport g ⊆ Ω) (i : Fin n) :
    Integrable fun x ↦ u x i * g x := by
  have h := integrable_test_smul (integrableOn_of_locallyIntegrableOn hu) hg hs hsupp
  have := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).integrable_comp h
  simpa [mul_comm] using this

theorem integrable_coord_mul_pderiv (hu : LocallyIntegrableOn u Ω) {φ : E n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) (i j : Fin n) :
    Integrable fun x ↦ u x i * pderiv j φ x :=
  integrable_coord_mul hu (continuous_pderiv_test hφ j) (hasCompactSupport_pderiv hs j)
    ((tsupport_pderiv_subset φ j).trans hsupp) i

theorem integrable_strain_pairing (hu : LocallyIntegrableOn u Ω) {φ : E n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) (i j : Fin n) :
    Integrable fun x ↦ (u x i * pderiv j φ x + u x j * pderiv i φ x) / 2 :=
  ((integrable_coord_mul_pderiv hu hφ hs hsupp i j).add
    (integrable_coord_mul_pderiv hu hφ hs hsupp j i)).div_const 2

theorem integrable_entry_mul {κ : Measure (E n)} {a : E n → Mat n}
    (ha : ∀ K ⊆ Ω, IsCompact K → IntegrableOn a K κ) {g : E n → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) (hsupp : tsupport g ⊆ Ω) (p : Fin n × Fin n) :
    Integrable (fun x ↦ g x * a x p) κ := by
  have := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n × Fin n) p).integrable_comp
    (integrable_test_smul ha hg hs hsupp)
  simpa using this

theorem IsStrain.integrableOn {m : Measure (E n)} {σ : E n → Mat n} (h : IsStrain Ω u m σ) :
    ∀ K ⊆ Ω, IsCompact K → IntegrableOn σ K m := fun K hK hKc ↦ by
  have hm : IsFiniteMeasure (m.restrict K) := ⟨by simpa using h.finite_on_compacts K hK hKc⟩
  exact Integrable.of_bound h.measurable.aestronglyMeasurable 1
    ((ae_restrict_of_ae h.norm_eq_one).mono fun x hx ↦ hx.le)

/-! ## Strains given by densities -/

/-- If `Eu = h κ` with a density `h`, then `|Eu| = |h| κ`. -/
theorem isStrain_withDensity {κ : Measure (E n)} {h : E n → Mat n} (hm : Measurable h)
    (h0 : κ Ωᶜ = 0) (hf : ∀ K ⊆ Ω, IsCompact K → IntegrableOn h K κ)
    (hint : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ i j : Fin n,
      ∫ x, (u x i * pderiv j φ x + u x j * pderiv i φ x) / 2 = - ∫ x, φ x * h x (i, j) ∂κ) :
    IsStrain Ω u (κ.withDensity fun x ↦ ‖h x‖ₑ) fun x ↦ ‖h x‖⁻¹ • h x := by
  refine ⟨fun K hK hKc ↦ ?_, withDensity_absolutelyContinuous _ _ h0, hm.norm.inv.smul hm, ?_, ?_⟩
  · rw [withDensity_apply _ hKc.measurableSet]
    exact (hf K hK hKc).2
  · rw [ae_withDensity_iff hm.eNorm]
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    simpa using hx
  · intro φ hφ hs hsupp i j
    rw [hint φ hφ hs hsupp i j, integral_withDensity_eq_integral_toReal_smul hm.eNorm
      (Eventually.of_forall fun x ↦ eNorm_lt_top)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [toReal_eNorm, PiLp.smul_apply, smul_eq_mul]
    by_cases hx : ‖h x‖ = 0
    · rw [norm_eq_zero.mp hx]; simp
    · field_simp

/-- **If `Eu = a κ₁ + b κ₂`, then `|Eu| ≤ |a| κ₁ + |b| κ₂`.** -/
theorem exists_isStrain_of_add {κ₁ κ₂ : Measure (E n)} [SigmaFinite κ₁] [SigmaFinite κ₂]
    {a b : E n → Mat n} (ha : Measurable a) (hb : Measurable b) (h₁ : κ₁ Ωᶜ = 0) (h₂ : κ₂ Ωᶜ = 0)
    (hf₁ : ∀ K ⊆ Ω, IsCompact K → IntegrableOn a K κ₁)
    (hf₂ : ∀ K ⊆ Ω, IsCompact K → IntegrableOn b K κ₂)
    (hint : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ i j : Fin n,
      ∫ x, (u x i * pderiv j φ x + u x j * pderiv i φ x) / 2 =
        - (∫ x, φ x * a x (i, j) ∂κ₁ + ∫ x, φ x * b x (i, j) ∂κ₂)) :
    ∃ m σ, IsStrain Ω u m σ ∧
      m ≤ κ₁.withDensity (fun x ↦ ‖a x‖ₑ) + κ₂.withDensity (fun x ↦ ‖b x‖ₑ) := by
  set κ := κ₁ + κ₂ with hκ
  have ac₁ : κ₁ ≪ κ := Measure.AbsolutelyContinuous.rfl.add_right _
  have ac₂ : κ₂ ≪ κ := by rw [hκ, add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right _
  have hr : ∀ {μ : Measure (E n)} {c : E n → Mat n} [SigmaFinite μ], μ ≪ κ →
      (∀ K ⊆ Ω, IsCompact K → IntegrableOn c K μ) →
      ∀ K ⊆ Ω, IsCompact K → IntegrableOn (fun x ↦ (μ.rnDeriv κ x).toReal • c x) K κ := by
    intro μ c _ ac hc K hK hKc
    have := hc K hK hKc
    rw [← integrable_indicator_iff hKc.measurableSet] at this ⊢
    have e : K.indicator (fun x ↦ (μ.rnDeriv κ x).toReal • c x) =
        fun x ↦ (μ.rnDeriv κ x).toReal • K.indicator c x := by
      funext x; by_cases hx : x ∈ K <;> simp [hx]
    rw [e]
    exact (integrable_rnDeriv_smul_iff ac).mpr this
  set h : E n → Mat n := fun x ↦ (κ₁.rnDeriv κ x).toReal • a x + (κ₂.rnDeriv κ x).toReal • b x
    with hh
  have hm : Measurable h :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.smul ha).add
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal.smul hb)
  have hi₁ := hr ac₁ hf₁
  have hi₂ := hr ac₂ hf₂
  refine ⟨_, _, isStrain_withDensity (κ := κ) hm (by rw [hκ, add_apply, h₁, h₂, add_zero])
    (fun K hK hKc ↦ (hi₁ K hK hKc).add (hi₂ K hK hKc)) fun φ hφ hs hsupp i j ↦ ?_, ?_⟩
  · rw [hint φ hφ hs hsupp i j]
    congr 1
    have e : ∀ {μ : Measure (E n)} {c : E n → Mat n} [SigmaFinite μ], μ ≪ κ →
        ∫ x, φ x * ((μ.rnDeriv κ x).toReal • c x) (i, j) ∂κ = ∫ x, φ x * c x (i, j) ∂μ := by
      intro μ c _ ac
      rw [← integral_rnDeriv_smul ac]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [← e ac₁, ← e ac₂, ← integral_add (integrable_entry_mul hi₁ hφ.continuous hs hsupp _)
      (integrable_entry_mul hi₂ hφ.continuous hs hsupp _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [hh, PiLp.add_apply]; ring
  · have e : ∀ {μ : Measure (E n)} {c : E n → Mat n} [SigmaFinite μ], μ ≪ κ → Measurable c →
        μ.withDensity (fun x ↦ ‖c x‖ₑ) = κ.withDensity (fun x ↦ μ.rnDeriv κ x * ‖c x‖ₑ) := by
      intro μ c _ ac hc
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ κ ac]
      exact (withDensity_mul κ (Measure.measurable_rnDeriv _ _) hc.eNorm).symm
    have hm₁ : Measurable fun x ↦ κ₁.rnDeriv κ x * ‖a x‖ₑ :=
      (Measure.measurable_rnDeriv _ _).mul ha.eNorm
    rw [e ac₁ ha, e ac₂ hb, ← withDensity_add_left hm₁]
    refine withDensity_mono (Eventually.of_forall fun x ↦ ?_)
    have l : ∀ (r : ℝ≥0∞) (M : Mat n), ‖r.toReal • M‖ₑ ≤ r * ‖M‖ₑ := fun r M ↦ by
      rw [eNorm_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      gcongr
      exact ENNReal.ofReal_toReal_le
    exact (eNorm_add_le _ _).trans (add_le_add (l _ _) (l _ _))

/-! ## Restriction -/

theorem IsStrain.restrict {m : Measure (E n)} {σ : E n → Mat n} {Ω' : Set (E n)}
    (h : IsStrain Ω u m σ) (hΩ' : IsOpen Ω') (hs : Ω' ⊆ Ω) :
    IsStrain Ω' u (m.restrict Ω') σ := by
  refine ⟨fun K hK hKc ↦ (Measure.restrict_apply_le _ _).trans_lt
    (h.finite_on_compacts K (hK.trans hs) hKc), ?_, h.measurable, ae_restrict_of_ae h.norm_eq_one,
    fun φ hφ hφs hsupp i j ↦ ?_⟩
  · rw [Measure.restrict_apply hΩ'.measurableSet.compl, compl_inter_self, measure_empty]
  · rw [h.integral_eq φ hφ hφs (hsupp.trans hs) i j]
    congr 1
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), zero_mul]

/-- **Restriction** to a smaller open set. -/
theorem InBDloc.restrict {Ω' : Set (E n)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (h : Ω' ⊆ Ω)
    (hu : InBDloc Ω u) :
    InBDloc Ω' u ∧ strainMeasure Ω' u = (strainMeasure Ω u).restrict Ω' := by
  obtain ⟨σ, hσ⟩ := hu.exists_density hΩ
  have := hσ.restrict hΩ' h
  exact ⟨⟨hu.1.mono_set h, _, _, this⟩, strainMeasure_eq hΩ' this⟩

/-- `BD_loc(Ω) ⊆ BD(B_r(z))` if `\bar B_r(z) ⊆ Ω`. -/
theorem InBDloc.inBD_ball (hΩ : IsOpen Ω) (hu : InBDloc Ω u) {z : E n} {r : ℝ}
    (h : closedBall z r ⊆ Ω) : InBD (ball z r) u := by
  obtain ⟨σ, hσ⟩ := hu.exists_density hΩ
  obtain ⟨r1, r2⟩ := hu.restrict hΩ isOpen_ball (ball_subset_closedBall.trans h)
  refine ⟨(hu.1.integrableOn_compact_subset h (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall, r1.2, ?_⟩
  rw [r2, Measure.restrict_apply_univ]
  exact (measure_mono ball_subset_closedBall).trans_lt
    (hσ.finite_on_compacts _ h (isCompact_closedBall _ _))

/-- `Θ_u` is defined locally: `Θ_u ∩ B ⊆ Θ_{u|B}` for open `B ⊆ Ω`. -/
theorem InBDloc.densitySet_inter_subset (hΩ : IsOpen Ω) (hu : InBDloc Ω u) {B : Set (E n)}
    (hB : IsOpen B) (hBΩ : B ⊆ Ω) : densitySet Ω u ∩ B ⊆ densitySet B u := by
  rintro x ⟨⟨_, h⟩, hxB⟩
  refine ⟨hxB, h.trans_le (le_of_eq (limsup_congr ?_))⟩
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hB x hxB
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  rw [(hu.restrict hΩ hB hBΩ).2, Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr ((ball_subset_ball hr.2.le).trans hsub)]

theorem InBD.restrict {Ω' : Set (E n)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (h : Ω' ⊆ Ω)
    (hu : InBD Ω u) : InBD Ω' u := by
  obtain ⟨h1, h2⟩ := hu.inBDloc.restrict hΩ hΩ' h
  refine ⟨hu.1.mono_set h, h1.2, ?_⟩
  rw [h2]
  exact (Measure.restrict_apply_le _ _).trans_lt hu.2.2

/-- `C¹` fields belong to `BD_loc(Ω)`. -/
theorem inBDloc_of_contDiff (hΩ : IsOpen Ω) (hv : ContDiff ℝ 1 v) :
    InBDloc Ω v ∧ strainMeasure Ω v = (volume.withDensity fun x ↦ ‖symGrad v x‖ₑ).restrict Ω := by
  have h : InBDloc univ v :=
    ⟨hv.continuous.locallyIntegrable.locallyIntegrableOn _, _, _, isStrain_of_contDiff hv⟩
  have := h.restrict isOpen_univ hΩ (subset_univ _)
  rwa [strainMeasure_of_contDiff hv] at this

/-! ## Rigid motions -/

theorem IsRigid.contDiff {ρ : E n → E n} (h : IsRigid ρ) : ContDiff ℝ ∞ ρ := by
  obtain ⟨A, b, -, hρ⟩ := h
  rw [contDiff_euclidean]
  intro i
  simp only [hρ]
  fun_prop

theorem IsRigid.continuous {ρ : E n → E n} (h : IsRigid ρ) : Continuous ρ :=
  h.contDiff.continuous

theorem IsRigid.symGrad_eq_zero {ρ : E n → E n} (h : IsRigid ρ) (x : E n) : symGrad ρ x = 0 := by
  obtain ⟨A, b, hA, hρ⟩ := h
  have hd : ∀ i j, pderiv j (fun y ↦ ρ y i) x = A i j := fun i j ↦ by
    have h1 : HasFDerivAt (fun y : E n ↦ ∑ k, A i k * y k + b i)
        (∑ k, A i k • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k)) x := by
      refine (HasFDerivAt.fun_sum fun k _ ↦ ?_).add_const _
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).hasFDerivAt).const_mul _
    simp only [hρ]
    rw [pderiv, h1.fderiv]
    simp [sum_apply]
  ext ⟨i, j⟩
  have h2 : A j i = -A i j := by simpa using congrFun (congrFun hA i) j
  simp [symGrad, hd, h2]

/-- **Infinitesimal rigid motions have no strain.** -/
theorem IsRigid.inBDloc {ρ : E n → E n} (hΩ : IsOpen Ω) (hρ : IsRigid ρ) :
    InBDloc Ω ρ ∧ strainMeasure Ω ρ = 0 := by
  obtain ⟨h1, h2⟩ := inBDloc_of_contDiff hΩ (hρ.contDiff.of_le (by simp))
  refine ⟨h1, ?_⟩
  rw [h2]
  simp [hρ.symGrad_eq_zero]

/-! ## Sums and differences -/

/-- **Sums**: `|E(u + v)| ≤ |Eu| + |Ev|`. -/
theorem InBDloc.add (hΩ : IsOpen Ω) (hu : InBDloc Ω u) (hv : InBDloc Ω v) :
    InBDloc Ω (fun x ↦ u x + v x) ∧
      strainMeasure Ω (fun x ↦ u x + v x) ≤ strainMeasure Ω u + strainMeasure Ω v := by
  obtain ⟨σ, hσ⟩ := hu.exists_density hΩ
  obtain ⟨τ, hτ⟩ := hv.exists_density hΩ
  have := hσ.sigmaFinite hΩ
  have := hτ.sigmaFinite hΩ
  obtain ⟨m, ρ, hm, hle⟩ := exists_isStrain_of_add (Ω := Ω) (u := fun x ↦ u x + v x)
    hσ.measurable hτ.measurable hσ.null_compl hτ.null_compl hσ.integrableOn hτ.integrableOn
    fun φ hφ hs hsupp i j ↦ by
      have a1 := hσ.integral_eq φ hφ hs hsupp i j
      have a2 := hτ.integral_eq φ hφ hs hsupp i j
      rw [neg_add, ← a1, ← a2, ← integral_add (integrable_strain_pairing hu.1 hφ hs hsupp i j)
        (integrable_strain_pairing hv.1 hφ hs hsupp i j)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [PiLp.add_apply]; ring
  refine ⟨⟨hu.1.add hv.1, m, ρ, hm⟩, ?_⟩
  rw [strainMeasure_eq hΩ hm]
  have e : ∀ {μ : Measure (E n)} {w : E n → E n} {c : E n → Mat n}, IsStrain Ω w μ c →
      μ.withDensity (fun x ↦ ‖c x‖ₑ) = μ := fun {μ w c} h ↦ by
    conv_rhs => rw [← withDensity_one (μ := μ)]
    refine withDensity_congr_ae (h.norm_eq_one.mono fun x hx ↦ ?_)
    simp only [Pi.one_apply]
    rw [← ofReal_norm, hx, ENNReal.ofReal_one]
  rwa [e hσ, e hτ] at hle

/-- `|E(-v)| = |Ev|`. -/
theorem InBDloc.neg (hΩ : IsOpen Ω) (hv : InBDloc Ω v) :
    InBDloc Ω (fun x ↦ -v x) ∧ strainMeasure Ω (fun x ↦ -v x) = strainMeasure Ω v := by
  obtain ⟨τ, hτ⟩ := hv.exists_density hΩ
  have h : IsStrain Ω (fun x ↦ -v x) (strainMeasure Ω v) fun x ↦ -τ x := by
    refine ⟨hτ.finite_on_compacts, hτ.null_compl, hτ.measurable.neg,
      hτ.norm_eq_one.mono fun x hx ↦ by rwa [norm_neg], fun φ hφ hs hsupp i j ↦ ?_⟩
    have := hτ.integral_eq φ hφ hs hsupp i j
    simp only [PiLp.neg_apply, mul_neg, integral_neg, neg_neg]
    rw [← neg_eq_iff_eq_neg] at this
    rw [← this, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  exact ⟨⟨hv.1.neg, _, _, h⟩, strainMeasure_eq hΩ h⟩

/-- **Differences**: `|E(u - v)| ≤ |Eu| + |Ev|`. -/
theorem InBDloc.sub (hΩ : IsOpen Ω) (hu : InBDloc Ω u) (hv : InBDloc Ω v) :
    InBDloc Ω (fun x ↦ u x - v x) ∧
      strainMeasure Ω (fun x ↦ u x - v x) ≤ strainMeasure Ω u + strainMeasure Ω v := by
  obtain ⟨h1, h2⟩ := hv.neg hΩ
  have := hu.add hΩ h1
  simpa only [← sub_eq_add_neg, h2] using this

/-! ## Cutoff -/

/-- The symmetrized product `a ⊙ b = (a ⊗ b + b ⊗ a)/2`. -/
def symProd (a b : E n) : Mat n :=
  WithLp.toLp 2 fun p ↦ (a p.1 * b p.2 + a p.2 * b p.1) / 2

/-- `|a ⊙ b| ≤ |a| |b|`. -/
theorem norm_symProd_le (a b : E n) : ‖symProd a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  have h1 : (∑ i, a i ^ 2) * ∑ j, b j ^ 2 = ∑ i, ∑ j, (a i * b j) ^ 2 := by
    rw [Finset.sum_mul_sum]; simp only [mul_pow]
  have h2 : (∑ i, a i ^ 2) * ∑ j, b j ^ 2 = ∑ i, ∑ j, (a j * b i) ^ 2 := by
    rw [h1, Finset.sum_comm]
  have h3 : ∑ i, ∑ j, ((a i * b j + a j * b i) / 2) ^ 2 ≤
      ∑ i, ∑ j, ((a i * b j) ^ 2 + (a j * b i) ^ 2) / 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      nlinarith [sq_nonneg (a i * b j - a j * b i)]
  refine h3.trans (le_of_eq ?_)
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [← h1, ← h2]; ring

/-- The gradient, as a vector. -/
def grad (η : E n → ℝ) (x : E n) : E n := WithLp.toLp 2 fun j ↦ pderiv j η x

theorem norm_grad (η : E n → ℝ) (x : E n) : ‖grad η x‖ = ‖fderiv ℝ η x‖ := by
  have : fderiv ℝ η x = InnerProductSpace.toDual ℝ (E n) (grad η x) := by
    ext y
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y]
    simp [grad, pderiv, PiLp.inner_apply]
  rw [this, LinearIsometryEquiv.norm_map]

theorem continuous_grad {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) : Continuous (grad η) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_pderiv_test hη j)

theorem pderiv_mul {η φ : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ) (j : Fin n)
    (x : E n) : pderiv j (fun y ↦ η y * φ y) x = η x * pderiv j φ x + φ x * pderiv j η x := by
  rw [pderiv, fderiv_fun_mul (hη.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  simp [pderiv]

theorem grad_eq_zero {η : E n → ℝ} {x : E n} (hx : x ∉ tsupport η) : grad η x = 0 := by
  have : fderiv ℝ η x = 0 := image_eq_zero_of_notMem_tsupport
    fun h ↦ hx (tsupport_fderiv_subset ℝ h)
  rw [← norm_eq_zero, norm_grad, this, norm_zero]

theorem continuous_symProd : Continuous fun p : E n × E n ↦ symProd p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ ?_)
  fun_prop

theorem integrable_symProd_grad (hu : LocallyIntegrableOn u Ω) {η : E n → ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (hsupp : tsupport η ⊆ Ω) :
    Integrable fun x ↦ symProd (grad η x) (u x) := by
  have huK : IntegrableOn u (tsupport η) := hu.integrableOn_compact_subset hsupp hs.isCompact
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport η) fun x hx ↦ ?_).1 ?_
  · by_contra h
    exact hx (by ext p; simp [symProd, grad_eq_zero h])
  · have hg := continuous_grad hη
    obtain ⟨c, hc⟩ := hs.isCompact.exists_bound_of_continuousOn hg.continuousOn
    have hm : AEStronglyMeasurable (fun x ↦ symProd (grad η x) (u x))
        (volume.restrict (tsupport η)) :=
      continuous_symProd.comp_aestronglyMeasurable₂ hg.aestronglyMeasurable huK.1
    refine Integrable.mono' (huK.norm.const_mul c) hm ?_
    filter_upwards [ae_restrict_mem (isClosed_tsupport η).measurableSet] with x hx
    exact (norm_symProd_le _ _).trans (by gcongr; exact hc x hx)

/-- **Cutoff.** For `u ∈ BD_loc(Ω)` and `η ∈ C_c^∞(Ω)` the field `η u` belongs to `BD(ℝⁿ)`, and
`|E(η u)| ≤ |η| |Eu| + |∇η| |u| dx` as measures. -/
theorem InBDloc.cutoff {η : E n → ℝ} (hΩ : IsOpen Ω) (hu : InBDloc Ω u)
    (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (hsupp : tsupport η ⊆ Ω) :
    InBD univ (fun x ↦ η x • u x) ∧
      ∀ A, MeasurableSet A → strainMeasure univ (fun x ↦ η x • u x) A ≤
        ∫⁻ x in A, ‖η x‖ₑ ∂(strainMeasure Ω u) + ∫⁻ x in A, ‖fderiv ℝ η x‖ₑ * ‖u x‖ₑ := by
  obtain ⟨σ, hσ⟩ := hu.exists_density hΩ
  have := hσ.sigmaFinite hΩ
  set μ := strainMeasure Ω u with hμ
  -- `a = η σ`, `b = ∇η ⊙ u`
  have hai : Integrable (fun x ↦ η x • σ x) μ :=
    integrable_test_smul hσ.integrableOn hη.continuous hs hsupp
  have hbi : Integrable fun x ↦ symProd (grad η x) (u x) :=
    integrable_symProd_grad hu.1 hη hs hsupp
  have hbm := hbi.aestronglyMeasurable.aemeasurable
  set b := hbm.mk _ with hbdef
  have hbe : (fun x ↦ symProd (grad η x) (u x)) =ᵐ[volume] b := hbm.ae_eq_mk
  obtain ⟨m, ρ, hm, hle⟩ := exists_isStrain_of_add (Ω := univ) (u := fun x ↦ η x • u x)
    (κ₁ := μ) (κ₂ := volume) (a := fun x ↦ η x • σ x) (b := b)
    (hη.continuous.measurable.smul hσ.measurable) hbm.measurable_mk (by simp) (by simp)
    (fun K _ _ ↦ hai.integrableOn) (fun K _ _ ↦ (hbi.congr hbe).integrableOn)
    fun φ hφ hφs _ i j ↦ by
      have hp : ContDiff ℝ ∞ fun y ↦ η y * φ y := hη.mul hφ
      have hps : HasCompactSupport fun y ↦ η y * φ y := hs.mul_right
      have hpt : tsupport (fun y ↦ η y * φ y) ⊆ Ω := (tsupport_mul_subset_left).trans hsupp
      have a1 := hσ.integral_eq _ hp hps hpt i j
      have e1 : ∫ x, φ x * (η x • σ x) (i, j) ∂μ = ∫ x, η x * φ x * σ x (i, j) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by simp; ring)
      have e2 : ∫ x, φ x * b x (i, j) = ∫ x, φ x * symProd (grad η x) (u x) (i, j) :=
        integral_congr_ae (hbe.mono fun x hx ↦ by simp only [hx])
      have i2 : Integrable fun x ↦ φ x * symProd (grad η x) (u x) (i, j) :=
        integrable_entry_mul (Ω := univ) (fun K _ _ ↦ hbi.integrableOn) hφ.continuous hφs
          (subset_univ _) _
      rw [e1, e2, neg_add, ← a1, ← sub_eq_add_neg,
        ← integral_sub (integrable_strain_pairing hu.1 hp hps hpt i j) i2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [pderiv_mul hη hφ, symProd, grad, PiLp.smul_apply, smul_eq_mul]
      ring
  have hle' : ∀ A, MeasurableSet A → m A ≤
      ∫⁻ x in A, ‖η x‖ₑ ∂μ + ∫⁻ x in A, ‖fderiv ℝ η x‖ₑ * ‖u x‖ₑ := fun A hA ↦ by
    refine (hle A).trans ?_
    rw [add_apply, withDensity_apply _ hA, withDensity_apply _ hA]
    refine add_le_add (lintegral_mono_ae ?_) (lintegral_mono_ae ?_)
    · filter_upwards [ae_restrict_of_ae hσ.norm_eq_one] with x hx
      rw [eNorm_smul, ← ofReal_norm (σ x), hx, ENNReal.ofReal_one, mul_one]
    · filter_upwards [ae_restrict_of_ae hbe] with x hx
      rw [← hx, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← norm_grad,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_symProd_le _ _)
  rw [InBD, strainMeasure_eq isOpen_univ hm]
  refine ⟨⟨(integrable_test_smul (integrableOn_of_locallyIntegrableOn hu.1) hη.continuous hs
    hsupp).integrableOn, ⟨m, ρ, hm⟩, (hle univ).trans_lt ?_⟩, hle'⟩
  rw [add_apply, withDensity_apply _ .univ, withDensity_apply _ .univ, setLIntegral_univ,
    setLIntegral_univ]
  exact ENNReal.add_lt_top.2 ⟨hai.2, (hbi.congr hbe).2⟩

end BD
