/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Defs
import BV.GMT.GraphChart

/-!
# Limits on one side of a hypersurface

`SideLimit f S x₀ a`: `r^{-n} ∫_{B_r(x₀) ∩ S} |f - a| → 0`. Such limits are unique if `S` has
positive lower density at `x₀`, can be assembled from the components in a basis, and give limits
on half balls if the boundary of `S` is flat at `x₀`.

## Main declarations

* `SideLimit`, `SideLimit.inner`.
* `SideLimit.unique`, `exists_sideLimit_of_linearIndependent`: for functions that are a.e.
  strongly measurable on small balls (`∫⁻` is a lower integral).
* `SideLimit.meanLimit_halfBall`: limits on half balls.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

/-- `f → a` in mean on `B_r(x₀) ∩ S` as `r ↓ 0`. -/
def SideLimit (f : E n → F) (S : Set (E n)) (x₀ : E n) (a : F) : Prop :=
  Tendsto (fun r : ℝ => (∫⁻ y in ball x₀ r ∩ S, ‖f y - a‖ₑ) / ENNReal.ofReal (r ^ n))
    (𝓝[>] 0) (𝓝 0)

/-- **Uniqueness of one-sided limits** if `S` has positive lower density at `x₀` and `f` is a.e.
strongly measurable on small balls. -/
theorem SideLimit.unique {f : E n → F} {S : Set (E n)} {x₀ : E n} {a b : F}
    (hf : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable f (volume.restrict (ball x₀ r ∩ S)))
    (ha : SideLimit f S x₀ a) (hb : SideLimit f S x₀ b)
    (hS : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0,
      c * ENNReal.ofReal (r ^ n) ≤ volume (ball x₀ r ∩ S)) : a = b := by
  obtain ⟨c, hc, hS⟩ := hS
  have key : ‖a - b‖ₑ * c ≤ 0 := by
    refine ge_of_tendsto (by simpa using ha.add hb) ?_
    filter_upwards [hS, hf, self_mem_nhdsWithin] with r hr hfr (hr0 : 0 < r)
    have h1 : ENNReal.ofReal (r ^ n) ≠ 0 := by simp [pow_pos hr0]
    rw [← ENNReal.add_div, ENNReal.le_div_iff_mul_le (Or.inl h1) (Or.inl ENNReal.ofReal_ne_top),
      mul_assoc]
    calc ‖a - b‖ₑ * (c * ENNReal.ofReal (r ^ n)) ≤ ‖a - b‖ₑ * volume (ball x₀ r ∩ S) := by
          gcongr
      _ = ∫⁻ _ in ball x₀ r ∩ S, ‖a - b‖ₑ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in ball x₀ r ∩ S, (‖f y - a‖ₑ + ‖f y - b‖ₑ) := by
          gcongr with y
          calc ‖a - b‖ₑ = ‖(f y - b) - (f y - a)‖ₑ := by congr 1; abel
            _ ≤ _ := eNorm_sub_le
            _ = _ := add_comm _ _
      _ = _ := lintegral_add_left' (hfr.sub aestronglyMeasurable_const).eNorm _
  rw [nonpos_iff_eq_zero, mul_eq_zero] at key
  exact sub_eq_zero.1 (eNorm_eq_zero.1 (key.resolve_right hc.ne'))

/-- Limits of the components `⟪u, ξ⟫`. -/
theorem SideLimit.inner {u : E n → E n} {S : Set (E n)} {x₀ a : E n}
    (h : SideLimit u S x₀ a) (ξ : E n) : SideLimit (fun x ↦ ⟪u x, ξ⟫) S x₀ ⟪a, ξ⟫ := by
  have h' : Tendsto (fun r : ℝ => ‖ξ‖ₑ *
      ((∫⁻ y in ball x₀ r ∩ S, ‖u y - a‖ₑ) / ENNReal.ofReal (r ^ n))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr eNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ ↦ zero_le)
    fun r ↦ ?_
  dsimp only
  rw [← mul_div_assoc, ← lintegral_const_mul' _ _ eNorm_ne_top]
  gcongr with y
  rw [← inner_sub_left, mul_comm]
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)

/-- A vector limit from limits of the components along `n` independent vectors, for a function
that is a.e. strongly measurable on small balls. -/
theorem exists_sideLimit_of_linearIndependent {u : E n → E n} {S : Set (E n)} {x₀ : E n}
    (hu : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable u (volume.restrict (ball x₀ r ∩ S)))
    {b : Fin n → E n} (hb : LinearIndependent ℝ b) {c : Fin n → ℝ}
    (h : ∀ i, SideLimit (fun x ↦ ⟪u x, b i⟫) S x₀ (c i)) :
    ∃ a, SideLimit u S x₀ a := by
  let T : E n →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v i ↦ ⟪v, b i⟫
      map_add' := fun v w ↦ by ext i; simp [inner_add_left]
      map_smul' := fun t v ↦ by ext i; simp [inner_smul_left] }
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : ∀ i, ⟪v, b i⟫ = 0 := fun i ↦ congrFun (LinearMap.mem_ker.1 hv) i
    have hspan : ∀ x ∈ Submodule.span ℝ (range b), ⟪v, x⟫ = 0 := fun x hx ↦ by
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hv' i
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul t x _ hx => rw [inner_smul_right, hx, mul_zero]
    refine inner_self_eq_zero.1 (hspan v ?_)
    rw [hb.span_eq_top_of_card_eq_finrank' (by simp)]
    trivial
  let e := (LinearEquiv.ofBijective T ⟨hT,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hT⟩)
    |>.toContinuousLinearEquiv
  have he : ∀ v, e v = fun i ↦ ⟪v, b i⟫ := fun v ↦ rfl
  set K := ‖(e.symm : (Fin n → ℝ) →L[ℝ] E n)‖
  have hbound : ∀ v, ‖v‖ₑ ≤ ENNReal.ofReal K * ∑ i, ‖⟪v, b i⟫‖ₑ := by
    intro v
    have h1 : ‖e v‖ ≤ ∑ i, ‖⟪v, b i⟫‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      rw [he]
      exact Finset.single_le_sum (f := fun i ↦ ‖⟪v, b i⟫‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ i)
    have h2 : ‖v‖ ≤ K * ∑ i, ‖⟪v, b i⟫‖ := by
      calc ‖v‖ = ‖(e.symm : (Fin n → ℝ) →L[ℝ] E n) (e v)‖ := by simp
        _ ≤ K * ‖e v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by gcongr
    calc ‖v‖ₑ = ENNReal.ofReal ‖v‖ := (ofReal_norm v).symm
      _ ≤ ENNReal.ofReal (K * ∑ i, ‖⟪v, b i⟫‖) := ENNReal.ofReal_le_ofReal h2
      _ = _ := by
        rw [ENNReal.ofReal_mul (norm_nonneg _),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
        congr 1
        simp_rw [ofReal_norm]
  refine ⟨e.symm c, ?_⟩
  have hc : ∀ i, ⟪e.symm c, b i⟫ = c i := fun i ↦ by
    have := congrFun (he (e.symm c)) i
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this.symm
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal K * ∑ i,
      (∫⁻ y in ball x₀ r ∩ S, ‖⟪u y, b i⟫ - c i‖ₑ) / ENNReal.ofReal (r ^ n))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun i _ ↦ h i)
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hu] with r hur
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
  gcongr
  rw [← lintegral_finsetSum' (f := fun i y ↦ ‖⟪u y, b i⟫ - c i‖ₑ) _ fun i _ ↦
    ((hur.inner aestronglyMeasurable_const).sub aestronglyMeasurable_const).eNorm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr with y
  refine (hbound _).trans_eq ?_
  simp_rw [inner_sub_left, hc]

/-- If `F r ≤ G r + K η` eventually for every `η > 0` and `G r → 0`, then `F r → 0`. -/
private theorem tendsto_zero_of_forall_le {F G : ℝ → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hG : Tendsto G (𝓝[>] 0) (𝓝 0))
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] 0, F r ≤ G r + K * ENNReal.ofReal η) :
    Tendsto F (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hK' : Tendsto (fun η : ℝ ↦ K * ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul this (Or.inr hK)
  obtain ⟨η, hη, hη0⟩ := ((hK'.eventually_lt_const hε2).and self_mem_nhdsWithin).exists
  filter_upwards [h η hη0, hG.eventually_lt_const hε2] with r hr hGr
  calc F r ≤ G r + K * ENNReal.ofReal η := hr
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := ENNReal.add_halves ε

/-- One half of `SideLimit.meanLimit_halfBall`. -/
private theorem meanLimit_halfBall_aux {u : E n → E n} {Sp Sm : Set (E n)} {x₀ ν a b : E n}
    (hν : ‖ν‖ = 1) (hnull : volume (Sp ∪ Sm)ᶜ = 0)
    (hflat : ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r,
      (η * r < ⟪x - x₀, ν⟫ → x ∈ Sp) ∧ (⟪x - x₀, ν⟫ < -(η * r) → x ∈ Sm))
    (ha : SideLimit u Sp x₀ a) (hb : SideLimit u Sm x₀ b) :
    MeanLimit u (halfBall x₀ ν) a := by
  obtain ⟨C, hC, hCvol⟩ := BV.volume_ball_inter_slab_le (E := E n)
  simp only [finrank_euclideanSpace_fin] at hCvol
  unfold MeanLimit
  refine tendsto_zero_of_forall_le (K := ‖a - b‖ₑ * ENNReal.ofReal C)
    (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top) (by simpa using ha.add hb) ?_
  intro η hη
  filter_upwards [hflat η hη, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have h1 : ENNReal.ofReal (r ^ n) ≠ 0 := by simp [pow_pos hr0]
  set P := ball x₀ r ∩ Sp
  set M := ball x₀ r ∩ {x | |⟪x - x₀, ν⟫| ≤ η * r} ∩ Sm
  have hsub : halfBall x₀ ν r ⊆ P ∪ M ∪ (Sp ∪ Sm)ᶜ := by
    rintro x ⟨hx, hpos⟩
    by_cases hp : x ∈ Sp
    · exact Or.inl (Or.inl ⟨hx, hp⟩)
    by_cases hm : x ∈ Sm
    · refine Or.inl (Or.inr ⟨⟨hx, ?_⟩, hm⟩)
      have : ⟪x - x₀, ν⟫ ≤ η * r := not_lt.1 fun h ↦ hp ((hr x hx).1 h)
      rw [mem_ofPred_eq, abs_le]
      constructor <;> nlinarith
    · exact Or.inr (by simp [hp, hm])
  have hM : ∫⁻ y in M, ‖u y - a‖ₑ ≤
      (∫⁻ y in ball x₀ r ∩ Sm, ‖u y - b‖ₑ) + ‖a - b‖ₑ * ENNReal.ofReal (C * η * r ^ n) := by
    calc ∫⁻ y in M, ‖u y - a‖ₑ ≤ ∫⁻ y in M, (‖u y - b‖ₑ + ‖a - b‖ₑ) := by
          gcongr with y
          calc ‖u y - a‖ₑ = ‖(u y - b) + (b - a)‖ₑ := by rw [sub_add_sub_cancel]
            _ ≤ _ := eNorm_add_le _ _
            _ = _ := by rw [eNorm_sub_rev b a]
      _ = (∫⁻ y in M, ‖u y - b‖ₑ) + ‖a - b‖ₑ * volume M := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
      _ ≤ _ := by
          gcongr
          · exact fun x hx ↦ ⟨hx.1.1, hx.2⟩
          · exact (measure_mono inter_subset_left).trans (hCvol x₀ ν hν r η hr0.le hη.le)
  have hI : ∫⁻ y in halfBall x₀ ν r, ‖u y - a‖ₑ ≤ (∫⁻ y in P, ‖u y - a‖ₑ) +
      (∫⁻ y in ball x₀ r ∩ Sm, ‖u y - b‖ₑ) + ‖a - b‖ₑ * ENNReal.ofReal (C * η * r ^ n) := by
    calc _ ≤ ∫⁻ y in P ∪ M ∪ (Sp ∪ Sm)ᶜ, ‖u y - a‖ₑ := lintegral_mono_set hsub
      _ ≤ (∫⁻ y in P ∪ M, ‖u y - a‖ₑ) + ∫⁻ y in (Sp ∪ Sm)ᶜ, ‖u y - a‖ₑ :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ y in P, ‖u y - a‖ₑ) + ∫⁻ y in M, ‖u y - a‖ₑ := by
          rw [setLIntegral_measure_zero _ _ hnull, add_zero]; exact lintegral_union_le _ _ _
      _ ≤ _ := by rw [add_assoc]; gcongr
  calc (∫⁻ y in halfBall x₀ ν r, ‖u y - a‖ₑ) / ENNReal.ofReal (r ^ n)
      ≤ ((∫⁻ y in P, ‖u y - a‖ₑ) + (∫⁻ y in ball x₀ r ∩ Sm, ‖u y - b‖ₑ) +
          ‖a - b‖ₑ * ENNReal.ofReal (C * η * r ^ n)) / ENNReal.ofReal (r ^ n) := by gcongr
    _ = _ := by
      rw [ENNReal.add_div, ENNReal.add_div, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hC.le, ← mul_assoc, ← mul_assoc,
        ENNReal.mul_div_cancel_right h1 ENNReal.ofReal_ne_top]

/-- **Limits on half balls**: if the boundary of `S⁺` and `S⁻` is flat at `x₀` with normal `ν`,
the limits on `S^±` are limits on the half balls. -/
theorem SideLimit.meanLimit_halfBall {u : E n → E n} {Sp Sm : Set (E n)} {x₀ ν a b : E n}
    (hν : ‖ν‖ = 1) (hnull : volume (Sp ∪ Sm)ᶜ = 0)
    (hflat : ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ ball x₀ r,
      (η * r < ⟪x - x₀, ν⟫ → x ∈ Sp) ∧ (⟪x - x₀, ν⟫ < -(η * r) → x ∈ Sm))
    (ha : SideLimit u Sp x₀ a) (hb : SideLimit u Sm x₀ b) :
    MeanLimit u (halfBall x₀ ν) a ∧ MeanLimit u (halfBall x₀ (-ν)) b := by
  refine ⟨meanLimit_halfBall_aux hν hnull hflat ha hb,
    meanLimit_halfBall_aux (by rwa [norm_neg]) (by rwa [union_comm]) (fun η hη ↦ ?_) hb ha⟩
  filter_upwards [hflat η hη] with r hr x hx
  simp only [inner_neg_right]
  exact ⟨fun h ↦ (hr x hx).2 (by linarith), fun h ↦ (hr x hx).1 (by linarith)⟩

end BD
