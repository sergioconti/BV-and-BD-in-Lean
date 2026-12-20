/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.LipschitzTest
import BD.Basic.Projection
import BD.Trace.FlatLimit
import BD.Trace.FlatJump
import BD.Trace.Side

/-!
# One-sided limits of `u·ξ` on a Lipschitz graph

Let `Γ = lipGraph e g` and let `ξ` be a transversal unit vector. In the chart `Ψ` of
`exists_graphChart`, `G = (u·ξ) ∘ Ψ` satisfies `∂_t G = quad(σ, ξ) m` (with Lipschitz test
functions, `IsStrain.integral_direction_lipschitz`), so `HasVertDeriv` holds on boxes
`U × (-δ, δ)` whose image lies in `Ω`; countably many boxes cover `Γ ∩ Ω`. Hence `u·ξ` has limits
on both sides of `Γ` at `ℋ^{n-1}`-a.e. point of `Γ ∩ Ω`, and `⟨σ ξ, ξ⟩ = 0` `m`-a.e. where the
two limits agree.

## Main declarations

* `IsStrain.hasVertDeriv`: `HasVertDeriv` for `(u·ξ) ∘ Ψ` on a box.
* `ae_tendsto_box_neg_of_trace`: box limits from below.
* `sideLimit_of_tendsto_box`, `exists_lowerDensity_of_chart`: from boxes in the chart to balls.
* `IsStrain.exists_null_box`: the statement on one box.
* `IsStrain.sideLimit_inner`.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-- `M ↦ ⟨M ξ, ξ⟩` is continuous. -/
theorem continuous_quad_left (ξ : E n) : Continuous fun M : Mat n ↦ quad M ξ := by
  simp only [quad]
  fun_prop

/-- The product of two bounded Lipschitz functions is Lipschitz. -/
theorem lipschitzWith_mul_of_bounded {α : Type*} [PseudoMetricSpace α] {f g : α → ℝ}
    {Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) {A B : ℝ}
    (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |g x| ≤ B) :
    ∃ K, LipschitzWith K fun x ↦ f x * g x := by
  refine ⟨Real.toNNReal (A * Kg + B * Kf), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  have h1 := hf.dist_le_mul x y
  have h2 := hg.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2
  rw [e]
  calc |f x * (g x - g y) + g y * (f x - f y)|
      ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ A * (Kg * dist x y) + B * (Kf * dist x y) := by
        gcongr
        · exact hA x
        · exact hB y
    _ = (A * Kg + B * Kf) * dist x y := by ring


/-- `⟨σ ξ, ξ⟩`, cut off where `‖σ‖ > 1`, so that it is bounded by `1` everywhere. -/
def quadCut (σ : E n → Mat n) (ξ : E n) (x : E n) : ℝ :=
  if ‖σ x‖ ≤ 1 then quad (σ x) ξ else 0

/-- `|quadCut σ ξ| ≤ 1`. -/
theorem abs_quadCut_le (σ : E n → Mat n) {ξ : E n} (hξ : ‖ξ‖ = 1) (x : E n) :
    |quadCut σ ξ x| ≤ 1 := by
  unfold quadCut
  split_ifs with h
  · exact (abs_quad_le _ _).trans (by rw [hξ, one_pow, mul_one]; exact h)
  · simp

/-- `quadCut σ ξ` is measurable. -/
theorem measurable_quadCut (hσ : Measurable σ) (ξ : E n) : Measurable (quadCut σ ξ) :=
  Measurable.ite (measurableSet_le hσ.norm measurable_const)
    ((continuous_quad_left ξ).measurable.comp hσ) measurable_const

/-- `quadCut σ ξ = ⟨σ ξ, ξ⟩` `m`-almost everywhere. -/
theorem IsStrain.ae_quadCut_eq (h : IsStrain Ω u m σ) (ξ : E n) :
    ∀ᵐ x ∂m, quadCut σ ξ x = quad (σ x) ξ := by
  filter_upwards [h.norm_eq_one] with x hx
  simp [quadCut, hx]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- **`∂_t ((u·ξ) ∘ Ψ) = ⟨σ ξ, ξ⟩ m` in the chart.** On a box `B_δ(c) × (-δ, δ)` whose closure is
mapped into `Ω` by a measure preserving chart `Ψ` that moves along `ξ` in the second variable,
`G = (u·ξ) ∘ Ψ` satisfies `HasVertDeriv` with the measure `Ψ⁻¹_# m`. -/
theorem IsStrain.hasVertDeriv (h : IsStrain Ω u m σ) (hΩ : IsOpen Ω)
    (hu : LocallyIntegrableOn u Ω) {ξ : E n} (hξ : ‖ξ‖ = 1) {Ψ : W × ℝ ≃ₜ E n} {K₀ : ℝ≥0}
    (hmp : MeasurePreserving Ψ volume volume) (hadd : ∀ y t s, Ψ (y, t) + s • ξ = Ψ (y, t + s))
    (hlip : LipschitzWith K₀ Ψ.symm) {c : W} {δ : ℝ} (hδ : 0 < δ)
    (hsub : Ψ '' (closedBall c δ ×ˢ Icc (-δ) δ) ⊆ Ω) :
    HasVertDeriv (ball c δ) δ (fun p ↦ ⟪u (Ψ p), ξ⟫) (m.map Ψ.symm)
      (fun p ↦ quadCut σ ξ (Ψ p)) := by
  have hK' : IsCompact (Ψ '' (closedBall c δ ×ˢ Icc (-δ) δ)) :=
    ((isCompact_closedBall c δ).prod isCompact_Icc).image Ψ.continuous
  have hbox : ball c δ ×ˢ Ioo (-δ) δ ⊆ closedBall c δ ×ˢ Icc (-δ) δ :=
    prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  refine ⟨isOpen_ball, hδ, ?_, ?_,
    (measurable_quadCut h.measurable ξ).comp Ψ.continuous.measurable,
    fun p ↦ abs_quadCut_le σ hξ _, ?_⟩
  · have h1 : IntegrableOn (fun x ↦ ⟪u x, ξ⟫) (Ψ '' (closedBall c δ ×ˢ Icc (-δ) δ)) :=
      (hu.integrableOn_compact_subset hsub hK').inner_const (𝕜 := ℝ) ξ
    rw [← hmp.integrableOn_comp_preimage Ψ.measurableEmbedding, Ψ.preimage_image] at h1
    exact h1.mono_set hbox
  · rw [Ψ.symm.measurableEmbedding.map_apply, Ψ.preimage_symm]
    exact (measure_mono (image_mono hbox)).trans_lt (h.finite_on_compacts _ hsub hK')
  intro ψ hψ hψc hψU K L hK hKs
  set Φ : W × ℝ → ℝ := fun p ↦ ψ p.1 * K p.2 with hΦ
  have hKc : HasCompactSupport K := HasCompactSupport.intro (isCompact_Icc (a := -δ) (b := δ))
    fun t ht ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ ht (Ioo_subset_Icc_self (hKs h'))
  obtain ⟨A, hA⟩ := hψc.exists_bound_of_continuous hψ.continuous
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuous hK.continuous
  obtain ⟨Lψ, hLψ⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
  obtain ⟨LΦ, hLΦ⟩ := lipschitzWith_mul_of_bounded (f := fun p : W × ℝ ↦ ψ p.1)
    (g := fun p : W × ℝ ↦ K p.2) (hLψ.comp LipschitzWith.prod_fst) (hK.comp LipschitzWith.prod_snd)
    (A := A) (B := B) (fun p ↦ hA p.1) (fun p ↦ hB p.2)
  have hsuppΦ : tsupport Φ ⊆ tsupport ψ ×ˢ tsupport K := by
    refine closure_minimal (fun p hp ↦ ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _))
    have hp' : ψ p.1 * K p.2 ≠ 0 := hp
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp'),
      subset_tsupport _ (right_ne_zero_of_mul hp')⟩
  have htsupp : tsupport (Φ ∘ Ψ.symm) = Ψ '' tsupport Φ := by
    rw [tsupport_comp_eq_preimage, Ψ.preimage_symm]
  have hsupp' : tsupport (Φ ∘ Ψ.symm) ⊆ Ψ '' (ball c δ ×ˢ Ioo (-δ) δ) := by
    rw [htsupp]
    exact image_mono (hsuppΦ.trans (prod_mono hψU hKs))
  have hcs : HasCompactSupport (Φ ∘ Ψ.symm) := by
    refine IsCompact.of_isClosed_subset ((hψc.prod hKc).image Ψ.continuous) (isClosed_tsupport _) ?_
    rw [htsupp]
    exact image_mono hsuppΦ
  have key := h.integral_direction_lipschitz hΩ hu ξ (hLΦ.comp hlip) hcs
    (hsupp'.trans ((image_mono hbox).trans hsub))
  have hline : ∀ x, lineDeriv ℝ (Φ ∘ Ψ.symm) x ξ =
      ψ (Ψ.symm x).1 * deriv K (Ψ.symm x).2 := fun x ↦ by
    have hx : ∀ s : ℝ, (Φ ∘ Ψ.symm) (x + s • ξ) = ψ (Ψ.symm x).1 * K (s + (Ψ.symm x).2) := by
      intro s
      have := hadd (Ψ.symm x).1 (Ψ.symm x).2 s
      rw [Prod.mk.eta, Ψ.apply_symm_apply] at this
      simp [Φ, this, add_comm]
    rw [lineDeriv, funext hx, deriv_const_mul_field, deriv_comp_add_const, zero_add]
  have hzero : ∀ p ∉ ball c δ ×ˢ Ioo (-δ) δ, ψ p.1 = 0 ∨ K p.2 = 0 ∧ deriv K p.2 = 0 := by
    intro p hp
    rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · exact Or.inl (image_eq_zero_of_notMem_tsupport fun h' ↦ hp (hψU h'))
    · have h' : p.2 ∉ tsupport K := fun h' ↦ hp (hKs h')
      exact Or.inr ⟨image_eq_zero_of_notMem_tsupport h',
        Function.notMem_support.1 fun h'' ↦ h' (support_deriv_subset h'')⟩
  have hL : ∫ p in ball c δ ×ˢ Ioo (-δ) δ, ⟪u (Ψ p), ξ⟫ * (ψ p.1 * deriv K p.2) =
      ∫ x, ⟪u x, ξ⟫ * lineDeriv ℝ (Φ ∘ Ψ.symm) x ξ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_]
    · have := hmp.integral_comp Ψ.measurableEmbedding
        (fun x ↦ ⟪u x, ξ⟫ * (ψ (Ψ.symm x).1 * deriv K (Ψ.symm x).2))
      simp only [Homeomorph.symm_apply_apply] at this
      rw [this]
      simp_rw [hline]
    · rcases hzero p hp with h' | h' <;> simp [h']
  have hR : ∫ p in ball c δ ×ˢ Ioo (-δ) δ, ψ p.1 * K p.2 * quadCut σ ξ (Ψ p) ∂m.map Ψ.symm =
      ∫ x, (Φ ∘ Ψ.symm) x * quad (σ x) ξ ∂m := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_]
    · rw [Ψ.symm.measurableEmbedding.integral_map]
      refine integral_congr_ae ?_
      filter_upwards [h.ae_quadCut_eq ξ] with x hx
      simp [Φ, hx]
    · rcases hzero p hp with h' | h' <;> simp [h']
  rw [hL, hR, key]


/-- `-t ∈ (-r, 0) ↔ t ∈ (0, r)`. -/
theorem preimage_neg_Ioo_zero (r : ℝ) : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (-r) 0 = Ioo 0 r := by
  ext t
  simp only [mem_preimage, mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- `-t ∈ (0, r] ↔ t ∈ [-r, 0)`. -/
theorem preimage_neg_Ioc_zero (r : ℝ) : (Neg.neg : ℝ → ℝ) ⁻¹' Ioc 0 r = Ico (-r) 0 := by
  ext t
  simp only [mem_preimage, mem_Ioc, mem_Ico]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- **Box limits from below**: `ae_tendsto_box_of_trace` for the estimates of
`HasVertDeriv.exists_trace_neg`, by the reflection `t ↦ -t`. -/
theorem ae_tendsto_box_neg_of_trace {U : Set W} (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ)
    {G : W × ℝ → ℝ} (hG : IntegrableOn G (U ×ˢ Ioo (-δ) δ)) {m : Measure (W × ℝ)}
    (hm : m (U ×ˢ Ioo (-δ) δ) < ⊤) {γ : W → ℝ} (hγ : Measurable γ)
    (h1 : ∀ V, IsOpen V → V ⊆ U → ∀ s ∈ Ioo 0 δ,
      ∫⁻ y in V, ‖s⁻¹ * (∫ t in Ioo (-s) 0, G (y, t)) - γ y‖ₑ ≤ m (V ×ˢ Ico (-s) 0))
    (h2 : ∀ V, IsOpen V → V ⊆ U → ∀ᵐ t, t ∈ Ioo (-δ) 0 →
      ∫⁻ y in V, ‖G (y, t) - γ y‖ₑ ≤ m (V ×ˢ Ico t 0)) :
    ∀ᵐ y₀ ∂(volume : Measure W), y₀ ∈ U →
      Tendsto (fun r ↦ (∫⁻ p in ball y₀ r ×ˢ Ioo (-r) 0, ‖G p - γ y₀‖ₑ) /
        ENNReal.ofReal r ^ (finrank ℝ W + 1)) (𝓝[>] 0) (𝓝 0) := by
  let R : W × ℝ ≃ᵐ W × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl W) (MeasurableEquiv.neg ℝ)
  have hR : MeasurePreserving R volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hRp : ∀ (V : Set W) (I : Set ℝ), R ⁻¹' (V ×ˢ I) = V ×ˢ (Neg.neg ⁻¹' I) := fun V I ↦ rfl
  have hRbox : R ⁻¹' (U ×ˢ Ioo (-δ) δ) = U ×ˢ Ioo (-δ) δ := by
    rw [hRp]; congr 1; ext t; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hint : ∀ y s, ∫ t in Ioo 0 s, (G ∘ R) (y, t) = ∫ t in Ioo (-s) 0, G (y, t) := fun y s ↦ by
    rw [← hneg.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t ↦ G (y, t)) (Ioo (-s) 0), preimage_neg_Ioo_zero]
    rfl
  have := ae_tendsto_box_of_trace hU hδ (G := G ∘ R) (m := m.map R) ?_ ?_ hγ ?_ ?_
  · filter_upwards [this] with y₀ hy hy₀
    refine (hy hy₀).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    congr 1
    rw [← hR.setLIntegral_comp_preimage_emb R.measurableEmbedding (fun p ↦ ‖G p - γ y₀‖ₑ),
      hRp, preimage_neg_Ioo_zero]
    rfl
  · have := (hR.integrableOn_comp_preimage R.measurableEmbedding).2 hG
    rwa [hRbox] at this
  · rwa [R.map_apply, hRbox]
  · intro V hV hVU s hs
    rw [R.map_apply, hRp, preimage_neg_Ioc_zero]
    simp_rw [hint]
    exact h1 V hV hVU s hs
  · intro V hV hVU
    filter_upwards [hneg.quasiMeasurePreserving.ae (h2 V hV hVU)] with t ht htI
    rw [R.map_apply, hRp, preimage_neg_Ioc_zero]
    exact ht ⟨by linarith [htI.2], by linarith [htI.1]⟩


/-- Box limits in a chart give limits on one side, if `B_r(Ψ(y₀, 0)) ∩ S` lies in the image of the
box `B_{Cr}(y₀) × I(Cr)`. -/
theorem sideLimit_of_tendsto_box {Ψ : W × ℝ ≃ₜ E n} (hmp : MeasurePreserving Ψ volume volume)
    (hW : finrank ℝ W + 1 = n) {C : ℝ} (hC : 0 < C) {f : E n → ℝ} {S : Set (E n)}
    {I : ℝ → Set ℝ} {y₀ : W} {a : ℝ}
    (hsub : ∀ r, 0 < r → ball (Ψ (y₀, 0)) r ∩ S ⊆ Ψ '' (ball y₀ (C * r) ×ˢ I (C * r)))
    (hlim : Tendsto (fun r ↦ (∫⁻ p in ball y₀ r ×ˢ I r, ‖f (Ψ p) - a‖ₑ) /
        ENNReal.ofReal r ^ (finrank ℝ W + 1)) (𝓝[>] 0) (𝓝 0)) :
    SideLimit f S (Ψ (y₀, 0)) a := by
  set F := fun r ↦ (∫⁻ p in ball y₀ r ×ˢ I r, ‖f (Ψ p) - a‖ₑ) /
    ENNReal.ofReal r ^ (finrank ℝ W + 1) with hF
  have hC' : Tendsto (fun r ↦ C * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun r : ℝ ↦ C * r) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos hC hr
  have h2 : Tendsto (fun r ↦ F (C * r) * ENNReal.ofReal C ^ n) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (hlim.comp hC') (b := ENNReal.ofReal C ^ n)
      (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine ENNReal.div_le_of_le_mul ?_
  have hCr : 0 < C * r := mul_pos hC hr
  calc ∫⁻ x in ball (Ψ (y₀, 0)) r ∩ S, ‖f x - a‖ₑ
      ≤ ∫⁻ x in Ψ '' (ball y₀ (C * r) ×ˢ I (C * r)), ‖f x - a‖ₑ := lintegral_mono_set (hsub r hr)
    _ = ∫⁻ p in ball y₀ (C * r) ×ˢ I (C * r), ‖f (Ψ p) - a‖ₑ :=
        (hmp.setLIntegral_comp_emb Ψ.measurableEmbedding _ _).symm
    _ = F (C * r) * ENNReal.ofReal (C * r) ^ (finrank ℝ W + 1) :=
        (ENNReal.div_mul_cancel (by simp [hCr]) (by simp)).symm
    _ = F (C * r) * ENNReal.ofReal C ^ n * ENNReal.ofReal (r ^ n) := by
        rw [hW, ENNReal.ofReal_mul hC.le, mul_pow, ENNReal.ofReal_pow hr.le, mul_assoc]

/-- `S` has positive lower density at `Ψ(y₀, 0)` if it contains the images of the boxes
`B_{r/C}(y₀) × I(r/C)`. -/
theorem exists_lowerDensity_of_chart {Ψ : W × ℝ ≃ₜ E n} (hmp : MeasurePreserving Ψ volume volume)
    (hW : finrank ℝ W + 1 = n) {C : ℝ} (hC : 0 < C) {S : Set (E n)} {I : ℝ → Set ℝ} {y₀ : W}
    (hsub : ∀ r, 0 < r → Ψ '' (ball y₀ (r / C) ×ˢ I (r / C)) ⊆ ball (Ψ (y₀, 0)) r ∩ S)
    (hI : ∀ s, 0 < s → volume (I s) = ENNReal.ofReal s) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0,
      c * ENNReal.ofReal (r ^ n) ≤ volume (ball (Ψ (y₀, 0)) r ∩ S) := by
  refine ⟨volume (ball (0 : W) 1) * ENNReal.ofReal (C⁻¹ ^ n),
    ENNReal.mul_pos (measure_ball_pos _ _ one_pos).ne' ?_, ?_⟩
  · simpa using pow_pos (inv_pos.2 hC) n
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hs : 0 < r / C := div_pos hr hC
  have e : ENNReal.ofReal ((r / C) ^ finrank ℝ W) * ENNReal.ofReal (r / C) =
      ENNReal.ofReal (C⁻¹ ^ n) * ENNReal.ofReal (r ^ n) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← hW]
    congr 1
    rw [div_eq_inv_mul]
    ring
  calc volume (ball (0 : W) 1) * ENNReal.ofReal (C⁻¹ ^ n) * ENNReal.ofReal (r ^ n)
      = volume (ball y₀ (r / C) ×ˢ I (r / C)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_ball_of_pos _ _ hs,
          hI _ hs, mul_comm (ENNReal.ofReal _), mul_assoc, mul_assoc, ← e]
    _ = volume (Ψ '' (ball y₀ (r / C) ×ˢ I (r / C))) := by
        rw [← hmp.map_eq, Ψ.measurableEmbedding.map_apply, Ψ.preimage_image]
    _ ≤ _ := measure_mono (hsub r hr)


/-- `u·ξ` is a.e. strongly measurable on `B_r(x₀) ∩ S` for small `r`, if `x₀ ∈ Ω`. -/
theorem eventually_aestronglyMeasurable_inner (hΩ : IsOpen Ω) (hu : LocallyIntegrableOn u Ω)
    {x₀ : E n} (hx₀ : x₀ ∈ Ω) (ξ : E n) (S : Set (E n)) :
    ∀ᶠ r in 𝓝[>] 0,
      AEStronglyMeasurable (fun x ↦ ⟪u x, ξ⟫) (volume.restrict (ball x₀ r ∩ S)) := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  exact (hu.aestronglyMeasurable.mono_set
    (inter_subset_left.trans ((ball_subset_ball hr.2.le).trans hεΩ))).inner
    aestronglyMeasurable_const

/-- **The statement on one box.** Up to a null set `N` of `y₀ ∈ B_δ(c)`, `u·ξ` has limits on both
sides at `Ψ(y₀, 0)`, and, up to an `m`-null set `M`, `⟨σ ξ, ξ⟩ = 0` where these limits agree. -/
theorem IsStrain.exists_null_box (h : IsStrain Ω u m σ) (hΩ : IsOpen Ω)
    (hu : LocallyIntegrableOn u Ω) {ξ : E n} (hξ : ‖ξ‖ = 1) {e : E n} {g : E n → ℝ}
    {Ψ : W × ℝ ≃ₜ E n} {C : ℝ} {K₀ : ℝ≥0} (hW : finrank ℝ W + 1 = n) (hC : 0 < C)
    (hmp : MeasurePreserving Ψ volume volume) (hadd : ∀ y t s, Ψ (y, t) + s • ξ = Ψ (y, t + s))
    (hsign : ∀ p, (0 < BV.graphHeight e g (Ψ p) ↔ 0 < p.2) ∧
      (BV.graphHeight e g (Ψ p) < 0 ↔ p.2 < 0))
    (hball : ∀ y₀ (r : ℝ), ball (Ψ (y₀, 0)) r ⊆ Ψ '' (ball y₀ (C * r) ×ˢ Ioo (-(C * r)) (C * r)))
    (hball' : ∀ y₀ (r : ℝ), Ψ '' (ball y₀ r ×ˢ Ioo (-r) r) ⊆ ball (Ψ (y₀, 0)) (C * r))
    (hlip : LipschitzWith K₀ Ψ.symm) {c : W} {δ : ℝ} (hδ : 0 < δ)
    (hsub : Ψ '' (closedBall c δ ×ˢ Icc (-δ) δ) ⊆ Ω) :
    ∃ (N : Set W) (M : Set (E n)), volume N = 0 ∧ m M = 0 ∧ ∀ y₀ ∈ ball c δ, y₀ ∉ N →
      (∃ a b : ℝ, SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | 0 < BV.graphHeight e g x} (Ψ (y₀, 0)) a ∧
        SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | BV.graphHeight e g x < 0} (Ψ (y₀, 0)) b) ∧
      (Ψ (y₀, 0) ∉ M → ∀ a b : ℝ,
        SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | 0 < BV.graphHeight e g x} (Ψ (y₀, 0)) a →
        SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | BV.graphHeight e g x < 0} (Ψ (y₀, 0)) b → a = b →
        quad (σ (Ψ (y₀, 0))) ξ = 0) := by
  have hv := h.hasVertDeriv hΩ hu hξ hmp hadd hlip hδ hsub
  obtain ⟨γp, hγp, h1p, h2p⟩ := hv.exists_trace
  obtain ⟨γm, hγm, h1m, h2m⟩ := hv.exists_trace_neg
  have hbp := ae_tendsto_box_of_trace isOpen_ball hδ hv.integrableOn hv.finite hγp h1p h2p
  have hbm := ae_tendsto_box_neg_of_trace isOpen_ball hδ hv.integrableOn hv.finite hγm h1m h2m
  have hj := hv.ae_eq_zero_of_trace_eq hγp hγm (h1p _ isOpen_ball subset_rfl)
    (h1m _ isOpen_ball subset_rfl)
  rw [Ψ.symm.measurableEmbedding.ae_map_iff] at hj
  refine ⟨_ ∪ _, _ ∪ _, measure_union_null (ae_iff.1 hbp) (ae_iff.1 hbm),
    measure_union_null (ae_iff.1 hj) (ae_iff.1 (h.ae_quadCut_eq ξ)), fun y₀ hy₀ hN ↦ ?_⟩
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hN
  have hx₀ : Ψ (y₀, 0) ∈ Ω := hsub ⟨(y₀, 0), ⟨ball_subset_closedBall hy₀, by simp [hδ.le]⟩, rfl⟩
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
  have hsp' : ∀ r, 0 < r → Ψ '' (ball y₀ (r / C) ×ˢ Ioo 0 (r / C)) ⊆
      ball (Ψ (y₀, 0)) r ∩ {x | 0 < BV.graphHeight e g x} := by
    rintro r hr _ ⟨p, hp, rfl⟩
    have := hball' y₀ (r / C) ⟨p, ⟨hp.1, by linarith [hp.2.1, div_pos hr hC], hp.2.2⟩, rfl⟩
    rw [mul_div_cancel₀ _ hC.ne'] at this
    exact ⟨this, (hsign p).1.2 hp.2.1⟩
  have hsm' : ∀ r, 0 < r → Ψ '' (ball y₀ (r / C) ×ˢ Ioo (-(r / C)) 0) ⊆
      ball (Ψ (y₀, 0)) r ∩ {x | BV.graphHeight e g x < 0} := by
    rintro r hr _ ⟨p, hp, rfl⟩
    have := hball' y₀ (r / C) ⟨p, ⟨hp.1, hp.2.1, by linarith [hp.2.2, div_pos hr hC]⟩, rfl⟩
    rw [mul_div_cancel₀ _ hC.ne'] at this
    exact ⟨this, (hsign p).2.2 hp.2.2⟩
  have SLp : SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | 0 < BV.graphHeight e g x} (Ψ (y₀, 0)) (γp y₀) :=
    sideLimit_of_tendsto_box hmp hW hC (I := fun r ↦ Ioo 0 r) hsp (hN.1 hy₀)
  have SLm : SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | BV.graphHeight e g x < 0} (Ψ (y₀, 0)) (γm y₀) :=
    sideLimit_of_tendsto_box hmp hW hC (I := fun r ↦ Ioo (-r) 0) hsm (hN.2 hy₀)
  refine ⟨⟨_, _, SLp, SLm⟩, fun hM a b ha hb hab ↦ ?_⟩
  have ea : a = γp y₀ := ha.unique (eventually_aestronglyMeasurable_inner hΩ hu hx₀ ξ _) SLp
    (exists_lowerDensity_of_chart hmp hW hC (I := fun r ↦ Ioo 0 r) hsp' fun s hs ↦ by simp)
  have eb : b = γm y₀ := hb.unique (eventually_aestronglyMeasurable_inner hΩ hu hx₀ ξ _) SLm
    (exists_lowerDensity_of_chart hmp hW hC (I := fun r ↦ Ioo (-r) 0) hsm' fun s hs ↦ by simp)
  simp only [mem_union, mem_ofPred_eq, not_or, not_not, Homeomorph.symm_apply_apply] at hM
  rw [← hM.2]
  exact hM.1 trivial hy₀ (ea ▸ eb ▸ hab)


/-- **One-sided limits of `u·ξ` on a Lipschitz graph, and `⟨σ ξ, ξ⟩ = 0` where they agree.** -/
theorem IsStrain.sideLimit_inner (hn : 2 ≤ n) (hΩ : IsOpen Ω) (h : IsStrain Ω u m σ)
    (hu : LocallyIntegrableOn u Ω) {e : E n} (he : ‖e‖ = 1) {g : E n → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {ξ : E n} (hξ : ‖ξ‖ = 1) (htr : BV.IsTransversal e L ξ) :
    μH[(n : ℝ) - 1] {x₀ ∈ BV.lipGraph e g ∩ Ω | ¬ ∃ a b : ℝ,
      SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | 0 < BV.graphHeight e g x} x₀ a ∧
      SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | BV.graphHeight e g x < 0} x₀ b} = 0 ∧
    ∀ᵐ x ∂m, x ∈ BV.lipGraph e g → x ∈ Ω → ∀ a b : ℝ,
      SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | 0 < BV.graphHeight e g x} x a →
      SideLimit (fun x ↦ ⟪u x, ξ⟫) {x | BV.graphHeight e g x < 0} x b → a = b →
      quad (σ x) ξ = 0 := by
  let W := EuclideanSpace ℝ (Fin (n - 1))
  have hW : finrank ℝ W + 1 = n := by simp only [W, finrank_euclideanSpace_fin]; omega
  obtain ⟨J, hJ⟩ := BV.exists_isometry_orthogonal (v := ξ) hξ (m := n - 1) (by simp; omega)
  obtain ⟨Ψ, C, hC1, hmp, hadd, hsign, hball, hball', hlip0, -, hlips⟩ :=
    BV.exists_graphChart he hg hξ htr J hJ (by rw [hW, finrank_euclideanSpace_fin])
  have hC : 0 < C := by linarith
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
  choose N M hN hM hNM using fun y ↦
    h.exists_null_box hΩ hu hξ hW hC hmp hadd hsign hball hball' hlips (hδ y) (hδΩ y)
  have hcov : ∀ x ∈ BV.lipGraph e g ∩ Ω, ∃ i ∈ T, ∃ y₀ ∈ ball i.1 (δ i), Ψ (y₀, 0) = x := by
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
  set Z := ⋃ i ∈ T, (fun y ↦ Ψ (y, 0)) '' N i
  have hZ : μH[(n : ℝ) - 1] Z = 0 := by
    refine (measure_biUnion_null_iff hTc).2 fun i _ ↦ ?_
    have := BV.hausdorffMeasure_image_eq_zero_of_volume (m := n - 1) (by simp) hlip0 (hN i)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  refine ⟨measure_mono_null ?_ hZ, ?_⟩
  · rintro x ⟨hxΓΩ, hx⟩
    obtain ⟨i, hi, y₀, hy₀, rfl⟩ := hcov x hxΓΩ
    by_contra hz
    exact hx (hNM i y₀ hy₀ fun hy ↦ hz (mem_biUnion hi ⟨y₀, hy, rfl⟩)).1
  · have hmZ : m Z = 0 := by
      rw [← strainMeasure_eq hΩ h]
      exact InBDloc.strainMeasure_eq_zero_of_hausdorff hn hΩ ⟨hu, m, σ, h⟩ hZ
    rw [ae_iff]
    refine measure_mono_null (t := Z ∪ ⋃ i ∈ T, M i) ?_
      (measure_union_null hmZ ((measure_biUnion_null_iff hTc).2 fun i _ ↦ hM i))
    intro x hx
    simp only [mem_ofPred_eq, not_forall] at hx
    obtain ⟨hxΓ, hxΩ, a, b, ha, hb, hab, hq⟩ := hx
    obtain ⟨i, hi, y₀, hy₀, rfl⟩ := hcov _ ⟨hxΓ, hxΩ⟩
    by_cases hyN : y₀ ∈ N i
    · exact Or.inl (mem_biUnion hi ⟨y₀, hyN, rfl⟩)
    · by_cases hMi : Ψ (y₀, 0) ∈ M i
      · exact Or.inr (mem_biUnion hi hMi)
      · exact absurd ((hNM i y₀ hy₀ hyN).2 hMi a b ha hb hab) hq

end BD
