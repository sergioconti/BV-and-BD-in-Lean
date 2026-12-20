/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.Operations
import BV.Basic.DerivMeasure

/-!
# `|Eu|` by duality, and lower semicontinuity

## Main declarations

* `exists_isStrain_of_le`: if the distribution `Eu` is bounded by `C` times the sup norm of the test
  function, then it is a finite measure (Riesz representation).
* `IsStrain.exists_test_lt`: `|Eu|(U)` is the supremum of `∫ ⟨Φ, dEu⟩` over the smooth `Φ` with
  compact support in `U` and `|Φ| ≤ 1`.
* `lowerSemicontinuous_strainMeasure`: lower semicontinuity of `|Eu|(U)` under `L¹(Ω)` convergence.
-/

open MeasureTheory Metric Set Filter Topology Distribution TopologicalSpace
open scoped ENNReal ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u v : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-- The distribution `(Eu)_{ij}`, applied to `φ`. -/
def strainPairing (u : E n → E n) (φ : E n → ℝ) (i j : Fin n) : ℝ :=
  - ∫ x, (u x i * pderiv j φ x + u x j * pderiv i φ x) / 2

/-! ## Existence -/

theorem pderiv_add {φ ψ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (j : Fin n)
    (x : E n) : pderiv j (fun y ↦ φ y + ψ y) x = pderiv j φ x + pderiv j ψ x := by
  rw [pderiv, fderiv_fun_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  rfl

theorem pderiv_const_mul {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (j : Fin n)
    (x : E n) : pderiv j (fun y ↦ c * φ y) x = c * pderiv j φ x := by
  rw [pderiv, fderiv_const_mul (hφ.differentiable (by simp) x)]
  rfl

/-- `(Eu)_{ij}` as a linear functional on test functions. -/
def strainFunctional (Ω : Opens (E n)) (hu : LocallyIntegrableOn u Ω) (i j : Fin n) :
    𝓓(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun φ := strainPairing u φ i j
  map_add' φ ψ := by
    simp only [strainPairing]
    rw [← neg_add, ← integral_add (integrable_strain_pairing hu φ.contDiff φ.hasCompactSupport
      φ.tsupport_subset i j) (integrable_strain_pairing hu ψ.contDiff ψ.hasCompactSupport
      ψ.tsupport_subset i j)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have : ∀ j, pderiv j (φ + ψ : 𝓓(Ω, ℝ)) x = pderiv j φ x + pderiv j ψ x := fun j ↦
      pderiv_add φ.contDiff ψ.contDiff j x
    simp only [this]
    ring
  map_smul' c φ := by
    simp only [strainPairing, RingHom.id_apply, smul_eq_mul, mul_neg]
    rw [← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have : ∀ j, pderiv j (c • φ : 𝓓(Ω, ℝ)) x = c * pderiv j φ x := fun j ↦
      pderiv_const_mul φ.contDiff c j x
    simp only [this]
    ring

/-- **If `Eu` is bounded by the sup norm, it is a finite measure.** -/
theorem exists_isStrain_of_le (hΩ : IsOpen Ω) (hu : LocallyIntegrableOn u Ω) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ r, 0 ≤ r →
      (∀ x, |φ x| ≤ r) → ∀ i j, strainPairing u φ i j ≤ C * r) :
    ∃ m σ, IsStrain Ω u m σ ∧ m univ < ⊤ := by
  let O : Opens (E n) := ⟨Ω, hΩ⟩
  have hex : ∀ p : Fin n × Fin n, ∃ μ ν : Measure (E n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ Ωᶜ = 0 ∧ ν Ωᶜ = 0 ∧ ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        strainPairing u φ p.1 p.2 = ∫ x, φ x ∂μ - ∫ x, φ x ∂ν := by
    intro p
    obtain ⟨μ, ν, hμ, hν, -, -, h⟩ := BV.exists_measures_of_le
      (strainFunctional O hu p.1 p.2) hC fun φ ↦
        hb φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset _ (norm_nonneg _)
          (TestFunction.abs_le_norm_toCc φ) p.1 p.2
    have emb : MeasurableEmbedding (Subtype.val : O → E n) :=
      MeasurableEmbedding.subtype_coe hΩ.measurableSet
    have hcompl : ∀ ρ : Measure O, ρ.map Subtype.val Ωᶜ = 0 := fun ρ ↦ by
      rw [emb.map_apply]
      have : (Subtype.val ⁻¹' Ωᶜ : Set O) = ∅ := by
        ext x; simp
      rw [this, measure_empty]
    refine ⟨μ.map Subtype.val, ν.map Subtype.val, inferInstance, inferInstance, hcompl μ, hcompl ν,
      fun φ h1 h2 h3 ↦ ?_⟩
    rw [emb.integral_map, emb.integral_map]
    exact h ⟨φ, h1, h2, h3⟩
  choose μ ν hμ hν hμ0 hν0 hrep using hex
  set κ : Measure (E n) := ∑ p, (μ p + ν p) with hκ
  have hκf : IsFiniteMeasure κ := by rw [hκ]; infer_instance
  have hle : ∀ p, μ p + ν p ≤ κ := fun p ↦
    Finset.single_le_sum (f := fun p ↦ μ p + ν p) (fun _ _ ↦ Measure.zero_le _) (Finset.mem_univ p)
  have hμκ : ∀ p, μ p ≪ κ := fun p ↦
    Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans (hle p))
  have hνκ : ∀ p, ν p ≪ κ := fun p ↦
    Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans (hle p))
  set a : Fin n × Fin n → E n → ℝ := fun p x ↦
    ((μ p).rnDeriv κ x).toReal - ((ν p).rnDeriv κ x).toReal with ha
  have ham : ∀ p, Measurable (a p) := fun p ↦
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hai : ∀ p, Integrable (a p) κ := fun p ↦
    Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv
  set h : E n → Mat n := fun x ↦ ∑ p, a p x • EuclideanSpace.single p (1 : ℝ) with hh
  have hhp : ∀ x p, h x p = a p x := fun x p ↦ by simp [hh, Pi.single_apply]
  have hhi : Integrable h κ := integrable_finsetSum _ fun p _ ↦ (hai p).smul_const _
  have hhm : Measurable h := Finset.measurable_fun_sum _ fun p _ ↦ (ham p).smul_const _
  refine ⟨_, _, isStrain_withDensity hhm ?_ (fun K _ _ ↦ hhi.integrableOn)
    fun φ hφ hs hsupp i j ↦ ?_, ?_⟩
  · simp [hκ, sum_apply, hμ0, hν0]
  · rw [← neg_eq_iff_eq_neg]
    change strainPairing u φ i j = _
    rw [hrep (i, j) φ hφ hs hsupp]
    obtain ⟨c, hc⟩ := hs.exists_bound_of_continuous hφ.continuous
    have e : ∀ {ρ : Measure (E n)} [IsFiniteMeasure ρ], ρ ≪ κ →
        Integrable (fun x ↦ (ρ.rnDeriv κ x).toReal • φ x) κ ∧
          ∫ x, (ρ.rnDeriv κ x).toReal • φ x ∂κ = ∫ x, φ x ∂ρ := by
      intro ρ hρ hac
      have : SigmaFinite κ := inferInstance
      have : SigmaFinite ρ := inferInstance
      have : ρ.HaveLebesgueDecomposition κ := Measure.haveLebesgueDecomposition_of_sigmaFinite ρ κ
      exact ⟨(integrable_rnDeriv_smul_iff hac).2 (Integrable.of_bound
        hφ.continuous.aestronglyMeasurable c (Eventually.of_forall hc)), integral_rnDeriv_smul hac⟩
    rw [← (e (hμκ (i, j))).2, ← (e (hνκ (i, j))).2,
      ← integral_sub (e (hμκ (i, j))).1 (e (hνκ (i, j))).1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [hhp, ha, smul_eq_mul]; ring
  · rw [withDensity_apply _ .univ, setLIntegral_univ]
    exact hhi.2

/-! ## Duality -/

/-- A smooth map of matrices into the unit ball, close to `M ↦ M/|M|` for large `l`. -/
def squash (l : ℝ) (M : Mat n) : Mat n := (l * (√(1 + l ^ 2 * ‖M‖ ^ 2))⁻¹) • M

theorem contDiff_squash (l : ℝ) : ContDiff ℝ ∞ (squash (n := n) l) := by
  have h : ∀ M : Mat n, 1 + l ^ 2 * ‖M‖ ^ 2 ≠ 0 := fun M ↦ by positivity
  refine (contDiff_const.mul (ContDiff.inv (ContDiff.sqrt ?_ h) fun M ↦ ?_)).smul contDiff_id
  · exact contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  · have := h M; positivity

theorem norm_squash_le {l : ℝ} (hl : 0 ≤ l) (M : Mat n) : ‖squash l M‖ ≤ 1 := by
  have h : 0 < √(1 + l ^ 2 * ‖M‖ ^ 2) := by positivity
  rw [squash, norm_smul, Real.norm_of_nonneg (by positivity), mul_right_comm, ← div_eq_mul_inv,
    div_le_one h]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith

theorem inner_squash_self {l : ℝ} {M : Mat n} (hM : ‖M‖ = 1) :
    ⟪squash l M, M⟫ = l * (√(1 + l ^ 2))⁻¹ := by
  rw [squash, real_inner_smul_left, real_inner_self_eq_norm_sq, hM]; simp

/-- **`|Eu|(U)` by duality.** -/
theorem IsStrain.exists_test_lt (h : IsStrain Ω u m σ) {O : Set (E n)} (hO : IsOpen O)
    (hOΩ : O ⊆ Ω) {c : ℝ≥0∞} (hc : c < m O) :
    ∃ Φ : E n → Mat n, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ O ∧
      (∀ x, ‖Φ x‖ ≤ 1) ∧ c < ENNReal.ofReal (∫ x, ⟪Φ x, σ x⟫ ∂m) := by
  -- a compact set with large measure
  obtain ⟨K, hKO, hK, hcK⟩ : ∃ K ⊆ O, IsCompact K ∧ c < m K := by
    have : LocallyCompactSpace O := hO.locallyCompactSpace
    let C : ℕ → Set (E n) := fun k ↦ Subtype.val '' (compactCovering O k)
    have hCu : ⋃ k, C k = O := by
      rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
    have hCm : Monotone C := fun k l hkl ↦ image_mono (compactCovering_subset O hkl)
    rw [← hCu, hCm.measure_iUnion] at hc
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 hc
    exact ⟨C k, by rw [← hCu]; exact subset_iUnion C k,
      (isCompact_compactCovering O k).image continuous_subtype_val, hk⟩
  have hKt : m K < ⊤ := h.finite_on_compacts K (hKO.trans hOΩ) hK
  -- a cutoff
  obtain ⟨χ, hχs, hχ, hχ01, hχ1⟩ : ∃ χ : E n → ℝ, (HasCompactSupport χ ∧ tsupport χ ⊆ O) ∧
      ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, χ x = 1 := by
    obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
      (isOpen_interior (s := L)).isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKL)
    have hs : tsupport χ ⊆ L := closure_minimal (fun x hx ↦ by
      by_contra hxL
      exact hx ((h3 x).1 fun hi ↦ hxL (interior_subset hi))) hL.isClosed
    exact ⟨χ, ⟨hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hLO⟩, h1,
      fun x ↦ h2 (mem_range_self x), fun x hx ↦ (h4 x).1 hx⟩
  set S := tsupport χ with hS
  have hSfin : m S < ⊤ := h.finite_on_compacts S (hχs.2.trans hOΩ) hχs.1.isCompact
  have hfin : IsFiniteMeasure (m.restrict S) := ⟨by simpa using hSfin⟩
  have hKS : K ⊆ S := fun x hx ↦ subset_tsupport χ (by simp [hχ1 x hx])
  -- the parameter `l`
  have hmK : 0 < (m K).toReal := ENNReal.toReal_pos (bot_le.trans_lt hcK).ne' hKt.ne
  have hcr : c.toReal < (m K).toReal := (ENNReal.toReal_lt_toReal (hcK.trans hKt).ne hKt.ne).2 hcK
  obtain ⟨t, ht1, ht2⟩ := exists_between ((div_lt_one hmK).2 hcr)
  have ht0 : 0 ≤ t := (by positivity : 0 ≤ c.toReal / (m K).toReal).trans ht1.le
  set l := (1 - t)⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 (by linarith)
  set q := l * (√(1 + l ^ 2))⁻¹ with hq
  have hqt : t ≤ q := by
    have h1 : 0 < √(1 + l ^ 2) := by positivity
    rw [hq, ← div_eq_mul_inv, le_div_iff₀ h1]
    refine (abs_le_of_sq_le_sq' ?_ hl0.le).2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : l * (1 - t) = 1 := inv_mul_cancel₀ (by linarith)
    have h3 : 1 ≤ l := by
      rw [hl]; exact (one_le_inv₀ (by linarith)).2 (by linarith)
    nlinarith
  -- smooth approximation of `σ`
  have hσ1 : ∀ᵐ x ∂(m.restrict S), ‖σ x‖ = 1 := ae_restrict_of_ae h.norm_eq_one
  have hσL : MemLp σ 1 (m.restrict S) := memLp_one_iff_integrable.2
    (h.integrableOn S (hχs.2.trans hOΩ) hχs.1.isCompact)
  have happ : ∀ k : ℕ, ∃ g : E n → Mat n, ContDiff ℝ ∞ g ∧
      eLpNorm (σ - g) 1 (m.restrict S) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦ by
    obtain ⟨g, -, h2, h3⟩ := hσL.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl
      (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨g, h2, h3⟩
  choose g hg hgσ using happ
  have hlim : Tendsto (fun k ↦ eLpNorm (g k - σ) 1 (m.restrict S)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [ENNReal.ofReal_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ bot_le)
      fun k ↦ ?_
    rw [eLpNorm_sub_comm]; exact hgσ k
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    hlim).exists_seq_tendsto_ae
  -- the test fields
  set Φ : ℕ → E n → Mat n := fun k x ↦ χ x • squash l (g (ns k) x) with hΦ
  have hΦS : ∀ k, tsupport (Φ k) ⊆ S := fun k ↦ tsupport_smul_subset_left χ _
  have hΦ1 : ∀ k x, ‖Φ k x‖ ≤ 1 := fun k x ↦ by
    rw [hΦ, norm_smul, Real.norm_of_nonneg (hχ01 x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2).trans (norm_squash_le hl0.le _)
  have hΦi : ∀ k, ∫ x, ⟪Φ k x, σ x⟫ ∂m = ∫ x in S, ⟪Φ k x, σ x⟫ ∂m := fun k ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hΦS k hx'), inner_zero_left]).symm
  have hconv : Tendsto (fun k ↦ ∫ x in S, ⟪Φ k x, σ x⟫ ∂m) atTop
      (𝓝 (∫ x in S, χ x * q ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun k ↦ ?_) (integrable_const 1)
      (fun k ↦ ?_) ?_
    · exact ((hχ.continuous.smul ((contDiff_squash l).continuous.comp
        (hg (ns k)).continuous)).aestronglyMeasurable).inner h.measurable.aestronglyMeasurable
    · filter_upwards [hσ1] with x hx
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hx, mul_one]; exact hΦ1 k x
    · filter_upwards [hσ1, hns] with x hx1 hx2
      rw [hq, ← inner_squash_self (l := l) hx1, ← real_inner_smul_left]
      refine Tendsto.inner (Tendsto.const_smul ?_ _) tendsto_const_nhds
      exact ((contDiff_squash l).continuous.tendsto _).comp hx2
  have hbig : c.toReal < ∫ x in S, χ x * q ∂m := by
    have h1 : ∫ x in K, q ∂m ≤ ∫ x in S, χ x * q ∂m := by
      have hi : IntegrableOn (fun x ↦ χ x * q) S m :=
        (Integrable.of_bound hχ.continuous.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hχ01 x).1]; exact (hχ01 x).2)).mul_const q
      refine le_trans (le_of_eq (setIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_))
        (setIntegral_mono_set hi (Eventually.of_forall fun x ↦
          mul_nonneg (hχ01 x).1 (ht0.trans hqt)) (Eventually.of_forall fun x hx ↦ hKS hx))
      simp [hχ1 x hx]
    refine lt_of_lt_of_le ?_ h1
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    calc c.toReal < (m K).toReal * t := by rwa [div_lt_iff₀ hmK, mul_comm] at ht1
      _ ≤ _ := by gcongr
  obtain ⟨k, hk⟩ := (hconv.eventually (lt_mem_nhds hbig)).exists
  refine ⟨Φ k, hχ.smul ((contDiff_squash l).comp (hg _)),
    hχs.1.of_isClosed_subset (isClosed_tsupport _) (hΦS k), (hΦS k).trans hχs.2, hΦ1 k, ?_⟩
  rw [hΦi k, ← ENNReal.ofReal_toReal (hcK.trans hKt).ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hk)).2 hk

/-- `∫ ⟨Φ, dEu⟩` in terms of `u`. -/
theorem IsStrain.integral_inner (h : IsStrain Ω u m σ) {Φ : E n → Mat n} (hΦ : ContDiff ℝ ∞ Φ)
    (hs : HasCompactSupport Φ) (hsupp : tsupport Φ ⊆ Ω) :
    ∫ x, ⟪Φ x, σ x⟫ ∂m = ∑ p : Fin n × Fin n, strainPairing u (fun x ↦ Φ x p) p.1 p.2 := by
  have hc : ∀ p, ContDiff ℝ ∞ fun x ↦ Φ x p := fun p ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n × Fin n) p).contDiff.comp hΦ
  have hts : ∀ p, tsupport (fun x ↦ Φ x p) ⊆ tsupport Φ := fun p ↦
    closure_mono fun x hx h0 ↦ hx (by simp [h0])
  have hcs : ∀ p, HasCompactSupport fun x ↦ Φ x p := fun p ↦
    hs.of_isClosed_subset (isClosed_tsupport _) (hts p)
  have e : ∀ x, ⟪Φ x, σ x⟫ = ∑ p, Φ x p * σ x p := fun x ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun p _ ↦ by simp [mul_comm]
  simp only [e]
  rw [integral_finsetSum _ fun p _ ↦
    integrable_entry_mul h.integrableOn (hc p).continuous (hcs p) ((hts p).trans hsupp) p]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [strainPairing, h.integral_eq _ (hc p) (hcs p) ((hts p).trans hsupp), neg_neg]

/-- `∫ ⟨Φ, dEu⟩ ≤ |Eu|(U)` for `|Φ| ≤ 1` with support in `U`. -/
theorem IsStrain.ofReal_integral_inner_le (h : IsStrain Ω u m σ) {Φ : E n → Mat n} {O : Set (E n)}
    (hsupp : tsupport Φ ⊆ O) (h1 : ∀ x, ‖Φ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x, ⟪Φ x, σ x⟫ ∂m) ≤ m O := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hsupp hx'), inner_zero_left]]
  refine (ENNReal.ofReal_le_ofReal (Real.le_norm_self _)).trans ?_
  rw [ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ x in O, ‖⟪Φ x, σ x⟫‖ₑ ∂m ≤ ∫⁻ _ in O, 1 ∂m := by
        refine lintegral_mono_ae ((ae_restrict_of_ae h.norm_eq_one).mono fun x hx ↦ ?_)
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
        rw [hx, mul_one]; exact h1 x
    _ = m O := by rw [setLIntegral_one]

/-! ## Lower semicontinuity -/

/-- The distributions `Eu_k` converge if `u_k → v` in `L¹(Ω)`. -/
theorem tendsto_strainPairing {u : ℕ → E n → E n} (hu : ∀ k, IntegrableOn (u k) Ω)
    (hv : IntegrableOn v Ω)
    (hlim : Tendsto (fun k ↦ ∫⁻ x in Ω, ‖u k x - v x‖ₑ) atTop (𝓝 0)) {φ : E n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) (i j : Fin n) :
    Tendsto (fun k ↦ strainPairing (u k) φ i j) atTop (𝓝 (strainPairing v φ i j)) := by
  have hbd : ∀ j, ∃ c, ∀ x, ‖pderiv j φ x‖ ≤ c := fun j ↦
    (hasCompactSupport_pderiv hs j).exists_bound_of_continuous (continuous_pderiv_test hφ j)
  obtain ⟨ci, hci⟩ := hbd i
  obtain ⟨cj, hcj⟩ := hbd j
  have hz : ∀ j x, x ∉ Ω → pderiv j φ x = 0 := fun j x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp (tsupport_pderiv_subset φ j h))
  have hset : ∀ w : E n → E n, strainPairing w φ i j =
      - ∫ x in Ω, (w x i * pderiv j φ x + w x j * pderiv i φ x) / 2 := fun w ↦ by
    rw [strainPairing, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hz i x hx, hz j x hx]; simp]
  simp only [hset]
  refine Tendsto.neg ?_
  have hint : ∀ w : E n → E n, IntegrableOn w Ω →
      IntegrableOn (fun x ↦ (w x i * pderiv j φ x + w x j * pderiv i φ x) / 2) Ω := fun w hw ↦
    (integrable_strain_pairing hw.locallyIntegrableOn hφ hs hsupp i j).integrableOn
  refine tendsto_integral_of_L1 _ (hint v hv).1 (Eventually.of_forall fun k ↦ hint _ (hu k)) ?_
  have hup : Tendsto (fun k ↦ ENNReal.ofReal (ci + cj) * ∫⁻ x in Ω, ‖u k x - v x‖ₑ) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ ↦ bot_le)
    fun k ↦ ?_
  beta_reduce
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  have hc0 : 0 ≤ ci + cj :=
    add_nonneg ((norm_nonneg _).trans (hci 0)) ((norm_nonneg _).trans (hcj 0))
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc0]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (u k x i * pderiv j φ x + u k x j * pderiv i φ x) / 2 -
      (v x i * pderiv j φ x + v x j * pderiv i φ x) / 2 =
      ((u k x - v x) i * pderiv j φ x + (u k x - v x) j * pderiv i φ x) / 2 := by
    simp only [PiLp.sub_apply]; ring
  rw [e, Real.norm_eq_abs, abs_div, abs_two]
  have a1 : |(u k x - v x) i * pderiv j φ x| ≤ ‖u k x - v x‖ * cj := by
    rw [abs_mul]; exact mul_le_mul (PiLp.norm_apply_le _ i) (hcj x) (abs_nonneg _) (norm_nonneg _)
  have a2 : |(u k x - v x) j * pderiv i φ x| ≤ ‖u k x - v x‖ * ci := by
    rw [abs_mul]; exact mul_le_mul (PiLp.norm_apply_le _ j) (hci x) (abs_nonneg _) (norm_nonneg _)
  have := abs_add_le ((u k x - v x) i * pderiv j φ x) ((u k x - v x) j * pderiv i φ x)
  nlinarith [mul_nonneg hc0 (norm_nonneg (u k x - v x))]

/-- **Lower semicontinuity**: if `u_k → v` in `L¹(Ω)` and `liminf |Eu_k|(Ω) < ∞`, then
`v ∈ BD(Ω)` and `|Ev|(U) ≤ liminf |Eu_k|(U)` for every open set `U`. -/
theorem lowerSemicontinuous_strainMeasure {u : ℕ → E n → E n} (hΩ : IsOpen Ω)
    (hu : ∀ k, InBD Ω (u k)) (hv : IntegrableOn v Ω)
    (hlim : Tendsto (fun k ↦ ∫⁻ x in Ω, ‖u k x - v x‖ₑ) atTop (𝓝 0))
    (hb : liminf (fun k ↦ strainMeasure Ω (u k) univ) atTop < ⊤) :
    InBD Ω v ∧ ∀ U, IsOpen U →
      strainMeasure Ω v U ≤ liminf (fun k ↦ strainMeasure Ω (u k) U) atTop := by
  choose σ hσ using fun k ↦ (hu k).inBDloc.exists_density hΩ
  have hconv := fun {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ω) (i j : Fin n) ↦
      tendsto_strainPairing (fun k ↦ (hu k).1) hv hlim hφ hs hsupp i j
  set C := liminf (fun k ↦ strainMeasure Ω (u k) univ) atTop with hC
  -- existence
  obtain ⟨m, τ, hτ, -⟩ := exists_isStrain_of_le hΩ hv.locallyIntegrableOn
    (C := C.toReal) ENNReal.toReal_nonneg fun φ hφ hs hsupp r hr hφr i j ↦ by
      have h1 : ENNReal.ofReal (strainPairing v φ i j) ≤ ENNReal.ofReal r * C := by
        have l1 := (ENNReal.tendsto_ofReal (hconv hφ hs hsupp i j)).liminf_eq
        rw [← l1, hC, ← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
        refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
        beta_reduce
        rw [strainPairing, (hσ k).integral_eq φ hφ hs hsupp i j, neg_neg]
        refine (ENNReal.ofReal_le_ofReal (Real.le_norm_self _)).trans ?_
        rw [ofReal_norm]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        rw [← lintegral_const]
        refine lintegral_mono_ae ((hσ k).norm_eq_one.mono fun x hx ↦ ?_)
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul]
        calc ‖φ x‖ * ‖σ k x (i, j)‖ ≤ r * 1 :=
              mul_le_mul (hφr x) ((PiLp.norm_apply_le _ _).trans hx.le) (norm_nonneg _) hr
          _ = r := mul_one r
      rw [mul_comm]
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.ne) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal'] at h2
      exact (le_max_left _ _).trans h2
  have hlsc : ∀ U, IsOpen U →
      strainMeasure Ω v U ≤ liminf (fun k ↦ strainMeasure Ω (u k) U) atTop := by
    intro U hU
    rw [strainMeasure_eq hΩ hτ]
    refine le_of_forall_lt fun c hc ↦ ?_
    have hUΩ : m U = m (U ∩ Ω) := by
      refine le_antisymm ?_ (measure_mono inter_subset_left)
      refine (measure_mono (t := (U ∩ Ω) ∪ Ωᶜ) fun x hx ↦ ?_).trans
        ((measure_union_le _ _).trans (by rw [hτ.null_compl, add_zero]))
      by_cases h : x ∈ Ω
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    rw [hUΩ] at hc
    obtain ⟨Φ, hΦ, hΦs, hΦt, hΦ1, hcΦ⟩ := hτ.exists_test_lt (hU.inter hΩ) inter_subset_right hc
    refine hcΦ.trans_le ?_
    have hts : tsupport Φ ⊆ Ω := hΦt.trans inter_subset_right
    have l1 : Tendsto (fun k ↦ ∫ x, ⟪Φ x, σ k x⟫ ∂(strainMeasure Ω (u k))) atTop
        (𝓝 (∫ x, ⟪Φ x, τ x⟫ ∂m)) := by
      rw [hτ.integral_inner hΦ hΦs hts]
      simp only [(hσ _).integral_inner hΦ hΦs hts]
      refine tendsto_finsetSum _ fun p _ ↦ hconv ?_ ?_ ?_ _ _
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n × Fin n) p).contDiff.comp hΦ
      · exact hΦs.mono fun x hx h0 ↦ hx (by simp [h0])
      · refine (closure_mono ?_).trans hts
        exact fun x hx h0 ↦ hx (by simp [h0])
    rw [← (ENNReal.tendsto_ofReal l1).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k ↦
      (hσ k).ofReal_integral_inner_le (hΦt.trans inter_subset_left) hΦ1)
  exact ⟨⟨hv, ⟨m, τ, hτ⟩, (hlsc univ isOpen_univ).trans_lt hb⟩, hlsc⟩

end BD
