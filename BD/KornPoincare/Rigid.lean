/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.KornPoincare.Chord

/-!
# From the chord estimate to a rigid motion

Let `B` be the unit ball and `δ = ∬_{B × B} |(u(x) - u(y))·(x - y)|`. Then there is an infinitesimal
rigid motion `ρ` with `∫_B |u - ρ| ≤ C δ`. The proof is elementary:

* For fixed `y₀, …, y_n` the difference `chord u x y₀ - chord u x y_k` is `u(x)·(y_k - y₀)` minus an
  affine function of `x`. If the `y_k` are close to `0` and `e_k/2`, and if
  `∫_B |chord u x y_k| dx ≤ C δ`, then `u` has distance at most `C δ` from an affine map `Mx + b`.
* The quadratic form `⟨M h, h⟩` is also bounded in `L¹` by `C δ`, and its second differences are the
  entries of `M + Mᵀ`. Hence `M` may be replaced by its skew part.

## Main declarations

* `exists_affine_of_chord`, `enorm_symm_le`, `exists_isRigid_of_chord`.
-/

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

noncomputable section

namespace BD

variable {n : ℕ} {u : E n → E n}

/-! ## Distance from an affine function -/

theorem norm_le_sum_abs (a : E n) : ‖a‖ ≤ ∑ k, |a k| := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr a]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 k, mul_one]
  simp

/-- If `w_k` is close to `e_k/2`, then `a` is controlled by the products `a·w_k`. -/
theorem norm_le_of_near_basis (hn : 0 < n) {w : Fin n → E n}
    (hw : ∀ k, ‖w k - (1 / 2 : ℝ) • EuclideanSpace.single k 1‖ ≤ 2 * (1 / (8 * n))) (a : E n) :
    ‖a‖ ≤ 4 * ∑ k, |⟪w k, a⟫| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ k, |a k| ≤ 2 * |⟪w k, a⟫| + ‖a‖ / (2 * n) := fun k ↦ by
    have e : a k = 2 * ⟪w k, a⟫ - 2 * ⟪w k - (1 / 2 : ℝ) • EuclideanSpace.single k 1, a⟫ := by
      rw [inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul]
      ring
    have h2 : |⟪w k - (1 / 2 : ℝ) • EuclideanSpace.single k 1, a⟫| ≤ 2 * (1 / (8 * n)) * ‖a‖ :=
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact hw k)
    calc |a k| ≤ |2 * ⟪w k, a⟫| + |2 * ⟪w k - (1 / 2 : ℝ) • EuclideanSpace.single k 1, a⟫| := by
          conv_lhs => rw [e]
          exact abs_sub _ _
      _ ≤ 2 * |⟪w k, a⟫| + 2 * (2 * (1 / (8 * n)) * ‖a‖) := by
          rw [abs_mul, abs_mul, abs_two]; gcongr
      _ = _ := by field_simp; ring
  have h2 := (norm_le_sum_abs a).trans (Finset.sum_le_sum fun k _ ↦ h1 k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (n : ℝ) * (‖a‖ / (2 * n)) = ‖a‖ / 2 := by field_simp
  rw [h3] at h2
  linarith

/-- The affine function determined by the values of `u` at `n + 1` points. -/
theorem exists_affine (hn : 0 < n) (u : E n → E n) (y₀ : E n) (y : Fin n → E n)
    (hy : ∀ k, ‖y k - y₀ - (1 / 2 : ℝ) • EuclideanSpace.single k 1‖ ≤ 2 * (1 / (8 * n))) :
    ∃ (M : E n →ₗ[ℝ] E n) (b : E n), ∀ x,
      ‖u x - (M x + b)‖ ≤ 4 * ∑ k, |chord u x y₀ - chord u x (y k)| := by
  set w : Fin n → E n := fun k ↦ y k - y₀ with hw
  let T : E n →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun k ↦ (innerSL ℝ (w k)).toLinearMap
  have hT : ∀ a k, T a k = ⟪w k, a⟫ := fun a k ↦ rfl
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h := norm_le_of_near_basis hn hy a
    have h0 : ∀ k, ⟪y k - y₀, a⟫ = 0 := fun k ↦ congrFun ha k
    simp only [h0, abs_zero, Finset.sum_const_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  let Te : E n ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofInjectiveOfFinrankEq T hinj (by simp)
  have hTe : ∀ a, Te a = T a := fun a ↦ rfl
  let L : E n →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun k ↦ (innerSL ℝ (u y₀ - u (y k))).toLinearMap
  have hL : ∀ x k, L x k = ⟪u y₀ - u (y k), x⟫ := fun x k ↦ rfl
  refine ⟨Te.symm.toLinearMap.comp L, Te.symm fun k ↦ ⟪u (y k), y k⟫ - ⟪u y₀, y₀⟫, fun x ↦ ?_⟩
  refine (norm_le_of_near_basis hn hy _).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  have e1 : ⟪w k, Te.symm (L x)⟫ = ⟪u y₀ - u (y k), x⟫ := by
    rw [← hT, ← hTe, Te.apply_symm_apply, hL]
  have e2 : ⟪w k, Te.symm fun k ↦ ⟪u (y k), y k⟫ - ⟪u y₀, y₀⟫⟫ =
      ⟪u (y k), y k⟫ - ⟪u y₀, y₀⟫ := by
    rw [← hT, ← hTe, Te.apply_symm_apply]
  change ⟪w k, u x - (Te.symm (L x) + Te.symm fun k ↦ ⟪u (y k), y k⟫ - ⟪u y₀, y₀⟫)⟫ = _
  rw [inner_sub_right, inner_add_right, e1, e2]
  simp only [hw, chord, inner_sub_left, inner_sub_right, real_inner_comm (u x)]
  ring

theorem measurable_chord (hu : Measurable u) : Measurable fun p : E n × E n ↦ chord u p.1 p.2 :=
  ((hu.comp measurable_fst).sub (hu.comp measurable_snd)).inner (measurable_fst.sub measurable_snd)

/-- The double integral `∬_{B × B} |(u(x) - u(y))·(x - y)|` over the unit ball. -/
def chordInt (u : E n → E n) : ℝ≥0∞ := ∫⁻ x in ball 0 1, ∫⁻ y in ball 0 1, ‖chord u x y‖ₑ

/-- Choice of a good point in a small ball. -/
theorem exists_good_point (hu : Measurable u) {p : E n} {r : ℝ} (hr : 0 < r)
    (hp : ball p r ⊆ ball 0 1) :
    ∃ y ∈ ball p r, ∫⁻ x in ball 0 1, ‖chord u x y‖ₑ ≤
      (volume (ball (0 : E n) r))⁻¹ * chordInt u := by
  have hV : volume (ball p r) = volume (ball (0 : E n) r) := Measure.addHaar_ball_center _ _ _
  have hm : Measurable fun y ↦ ∫⁻ x in ball (0 : E n) 1, ‖chord u x y‖ₑ := by
    have : Measurable fun q : E n × E n ↦ ‖chord u q.2 q.1‖ₑ :=
      ((measurable_chord hu).comp measurable_swap).eNorm
    exact this.lintegral_prod_right'
  obtain ⟨y, hy, h⟩ := exists_le_setLAverage (measure_ball_pos volume p hr).ne'
    measure_ball_lt_top.ne hm.aemeasurable.restrict
  refine ⟨y, hy, h.trans ?_⟩
  rw [setLAverage_eq, ENNReal.div_eq_inv_mul, hV]
  gcongr
  refine (lintegral_mono_set hp).trans (le_of_eq ?_)
  exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ by rw [chord_comm]

/-- **`u` is close to an affine function.** -/
theorem exists_affine_of_chord (hn : 0 < n) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E n → E n, Measurable u →
    ∃ (M : E n →ₗ[ℝ] E n) (b : E n),
      ∫⁻ x in ball 0 1, ‖u x - (M x + b)‖ₑ ≤ C * chordInt u := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set r : ℝ := 1 / (8 * n) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 8 := by
    rw [hr]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set V := volume (ball (0 : E n) r) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 hr0).ne'
  refine ⟨4 * ∑ _k : Fin n, (V⁻¹ + V⁻¹), ENNReal.mul_ne_top (by simp)
    (ENNReal.sum_ne_top.2 fun _ _ ↦ by simp [hV0]), fun u hu ↦ ?_⟩
  obtain ⟨y₀, hy₀, h₀⟩ := exists_good_point hu hr0 (p := 0) (ball_subset_ball (by linarith))
  have hc : ∀ k : Fin n, ∃ y ∈ ball ((1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ) : E n) r,
      ∫⁻ x in ball 0 1, ‖chord u x y‖ₑ ≤ V⁻¹ * chordInt u := fun k ↦
    exists_good_point hu hr0 (ball_subset_ball' (by
      rw [dist_zero_right, norm_smul, PiLp.norm_single]; norm_num; linarith))
  choose y hy h using hc
  obtain ⟨M, b, hM⟩ := exists_affine hn u y₀ y fun k ↦ by
    have e : y k - y₀ - (1 / 2 : ℝ) • EuclideanSpace.single k 1 =
      (y k - (1 / 2 : ℝ) • EuclideanSpace.single k 1) - y₀ := by abel
    rw [e, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [← dist_eq_norm]; exact (mem_ball.1 (hy k)).le
    · exact (mem_ball_zero_iff.1 hy₀).le
  have hcm : ∀ y, Measurable fun x ↦ ‖chord u x y‖ₑ := fun y ↦
    ((measurable_chord hu).comp (measurable_id.prodMk measurable_const)).eNorm
  have hcm2 : ∀ k, Measurable fun x ↦ ‖chord u x y₀‖ₑ + ‖chord u x (y k)‖ₑ := fun k ↦
    (hcm _).add (hcm _)
  refine ⟨M, b, ?_⟩
  calc ∫⁻ x in ball 0 1, ‖u x - (M x + b)‖ₑ
      ≤ ∫⁻ x in ball 0 1, 4 * ∑ k, (‖chord u x y₀‖ₑ + ‖chord u x (y k)‖ₑ) := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (hM x)).trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        gcongr with k
        rw [← Real.norm_eq_abs, ofReal_norm]
        exact eNorm_sub_le
    _ = 4 * ∑ k, ((∫⁻ x in ball 0 1, ‖chord u x y₀‖ₑ) + ∫⁻ x in ball 0 1, ‖chord u x (y k)‖ₑ) := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun k _ ↦ hcm2 k),
          lintegral_finsetSum _ fun k _ ↦ hcm2 k]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ lintegral_add_left (hcm _) _
    _ ≤ 4 * ∑ _k : Fin n, (V⁻¹ * chordInt u + V⁻¹ * chordInt u) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ add_le_add h₀ (h k)) _
    _ = _ := by rw [mul_assoc, Finset.sum_mul]; simp only [add_mul]

/-! ## The symmetric part -/

theorem setLIntegral_add_le {f : E n → ℝ≥0∞} {a : E n} (ha : ‖a‖ ≤ 1 / 4) :
    ∫⁻ x in ball 0 (1 / 4), f (x + a) ≤ ∫⁻ x in ball 0 1, f x := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_add_right_eq_self ((ball (0 : E n) 1).indicator f) a]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ ball (0 : E n) (1 / 4)
  · have : x + a ∈ ball (0 : E n) 1 := by
      rw [mem_ball_zero_iff] at hx ⊢
      have := norm_add_le x a
      linarith
    rw [indicator_of_mem hx, indicator_of_mem this]
  · rw [indicator_of_notMem hx]; exact bot_le

theorem lintegral_lintegral_four {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : Fin 4 → X → X → ℝ≥0∞} (hF : ∀ i, Measurable fun p : X × X ↦ F i p.1 p.2) {c D : ℝ≥0∞}
    (hc : c ≠ ⊤) (hD : ∀ i, ∫⁻ x, ∫⁻ y, F i x y ∂μ ∂μ ≤ D) :
    ∫⁻ x, ∫⁻ y, c * ∑ i, F i x y ∂μ ∂μ ≤ c * (4 * D) := by
  simp only [lintegral_const_mul' _ _ hc]
  gcongr
  have h1 : ∀ x, ∫⁻ y, ∑ i, F i x y ∂μ = ∑ i, ∫⁻ y, F i x y ∂μ := fun x ↦
    lintegral_finsetSum _ fun i _ ↦ (hF i).comp (measurable_const.prodMk measurable_id)
  simp only [h1]
  rw [lintegral_finsetSum _ fun i _ ↦ (hF i).lintegral_prod_right']
  refine (Finset.sum_le_sum fun i _ ↦ hD i).trans (le_of_eq ?_)
  simp

/-- The entries of `M + Mᵀ` are controlled by the `L¹` norm of the quadratic form. -/
theorem enorm_symm_le (M : E n →ₗ[ℝ] E n) (i j : Fin n) :
    ‖⟪M (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ +
        ⟪M (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫‖ₑ ≤
      64 * (volume (ball (0 : E n) (1 / 4)))⁻¹ ^ 2 *
        ∫⁻ x in ball (0 : E n) 1, ∫⁻ y in ball 0 1, ‖⟪M (x - y), x - y⟫‖ₑ := by
  set S := ⟪M (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ +
    ⟪M (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫ with hS
  set V := volume (ball (0 : E n) (1 / 4)) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 (by norm_num)).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set q : E n → ℝ := fun h ↦ ⟪M h, h⟫ with hq
  have hqc : Continuous q := (LinearMap.continuous_of_finiteDimensional M).inner continuous_id
  set D := ∫⁻ x in ball (0 : E n) 1, ∫⁻ y in ball 0 1, ‖q (x - y)‖ₑ with hD
  set s : E n := (1 / 4 : ℝ) • EuclideanSpace.single i 1 with hs
  set s' : E n := (1 / 4 : ℝ) • EuclideanSpace.single j 1 with hs'
  have hsn : ‖s‖ ≤ 1 / 4 := by rw [hs, norm_smul, PiLp.norm_single]; norm_num
  have hsn' : ‖s'‖ ≤ 1 / 4 := by rw [hs', norm_smul, PiLp.norm_single]; norm_num
  have h0 : ‖(0 : E n)‖ ≤ 1 / 4 := by rw [norm_zero]; norm_num
  let a : Fin 4 → E n := ![s, s, 0, 0]
  let b : Fin 4 → E n := ![-s', 0, -s', 0]
  have ha : ∀ i, ‖a i‖ ≤ 1 / 4 := by
    intro i; fin_cases i
    exacts [hsn, hsn, h0, h0]
  have hb : ∀ i, ‖b i‖ ≤ 1 / 4 := by
    have hn' : ‖-s'‖ ≤ 1 / 4 := by rwa [norm_neg]
    intro i; fin_cases i
    exacts [hn', h0, hn', h0]
  have key : ∀ x y : E n, ‖S‖ₑ ≤ 16 * ∑ i, ‖q ((x + a i) - (y + b i))‖ₑ := fun x y ↦ by
    have e : S = 16 * (q ((x + s) - (y + -s')) - q ((x + s) - (y + 0)) -
        q ((x + 0) - (y + -s')) + q ((x + 0) - (y + 0))) := by
      have a1 : (x + s) - (y + -s') = (x - y) + s + s' := by abel
      have a2 : (x + s) - (y + 0) = (x - y) + s := by abel
      have a3 : (x + 0) - (y + -s') = (x - y) + s' := by abel
      have a4 : (x + 0) - (y + 0) = x - y := by abel
      rw [a1, a2, a3, a4]
      simp only [hq, map_add, inner_add_left, inner_add_right, hs, hs', map_smul,
        real_inner_smul_left, real_inner_smul_right, hS]
      ring
    rw [e, eNorm_mul]
    have h16 : ‖(16 : ℝ)‖ₑ = 16 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num), ENNReal.ofReal_ofNat]
    rw [h16, Fin.sum_univ_four]
    refine mul_le_mul_right ?_ _
    refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact eNorm_sub_le.trans (add_le_add eNorm_sub_le le_rfl)
  have hshift : ∀ i, ∫⁻ x in ball (0 : E n) (1 / 4), ∫⁻ y in ball (0 : E n) (1 / 4),
      ‖q ((x + a i) - (y + b i))‖ₑ ≤ D := fun i ↦ by
    refine (lintegral_mono fun x ↦
      setLIntegral_add_le (f := fun y ↦ ‖q ((x + a i) - y)‖ₑ) (hb i)).trans ?_
    exact setLIntegral_add_le (f := fun x ↦ ∫⁻ y in ball (0 : E n) 1, ‖q (x - y)‖ₑ) (ha i)
  have hsum : V * (V * ‖S‖ₑ) ≤ 16 * (4 * D) := by
    calc V * (V * ‖S‖ₑ) = ∫⁻ _ in ball (0 : E n) (1 / 4), ∫⁻ _ in ball (0 : E n) (1 / 4), ‖S‖ₑ := by
          rw [setLIntegral_const, setLIntegral_const]; ring
      _ ≤ ∫⁻ x in ball (0 : E n) (1 / 4), ∫⁻ y in ball (0 : E n) (1 / 4),
            16 * ∑ i, ‖q ((x + a i) - (y + b i))‖ₑ :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ key x y
      _ ≤ _ := lintegral_lintegral_four (F := fun i x y ↦ ‖q ((x + a i) - (y + b i))‖ₑ)
          (fun i ↦ (hqc.comp (by fun_prop : Continuous fun p : E n × E n ↦
            (p.1 + a i) - (p.2 + b i))).measurable.eNorm) (by simp) hshift
  calc ‖S‖ₑ = V⁻¹ ^ 2 * (V * (V * ‖S‖ₑ)) := by
        have : V⁻¹ * V = 1 := ENNReal.inv_mul_cancel hV0 hVt
        calc ‖S‖ₑ = (V⁻¹ * V) * (V⁻¹ * V) * ‖S‖ₑ := by rw [this]; simp
          _ = _ := by ring
    _ ≤ V⁻¹ ^ 2 * (16 * (4 * D)) := by gcongr
    _ = _ := by ring

/-! ## The rigid motion -/

/-- The infinitesimal rigid motion with the skew part of `M`. -/
def skewPart (M : E n →ₗ[ℝ] E n) (b : E n) (x : E n) : E n :=
  WithLp.toLp 2 fun i ↦
    ∑ j, (M (EuclideanSpace.single j 1) i - M (EuclideanSpace.single i 1) j) / 2 * x j + b i

theorem isRigid_skewPart (M : E n →ₗ[ℝ] E n) (b : E n) : IsRigid (skewPart M b) := by
  refine ⟨Matrix.of fun i j ↦
    (M (EuclideanSpace.single j 1) i - M (EuclideanSpace.single i 1) j) / 2, b, ?_, fun x i ↦ rfl⟩
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  ring

theorem norm_sub_skewPart_le (M : E n →ₗ[ℝ] E n) (b x : E n) (hx : ‖x‖ ≤ 1) :
    ‖(M x + b) - skewPart M b x‖ ≤ ∑ i, ∑ j,
      |⟪M (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ +
        ⟪M (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫| := by
  refine (norm_le_sum_abs _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hMx : M x i = ∑ j, M (EuclideanSpace.single j 1) i * x j := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
    simp [mul_comm]
  have e : ((M x + b) - skewPart M b x) i = ∑ j,
      (M (EuclideanSpace.single j 1) i + M (EuclideanSpace.single i 1) j) / 2 * x j := by
    simp only [PiLp.sub_apply, PiLp.add_apply, skewPart]
    rw [hMx, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hxj : |x j| ≤ 1 := (PiLp.norm_apply_le x j).trans hx
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, abs_mul, abs_div,
    abs_two]
  simp only [conj_trivial, one_mul]
  rw [add_comm (M (EuclideanSpace.single i 1) j)]
  nlinarith [abs_nonneg (M (EuclideanSpace.single j 1) i + M (EuclideanSpace.single i 1) j),
    abs_nonneg (x j)]

/-- **From the chord estimate to a rigid motion**, on the unit ball. -/
theorem exists_isRigid_of_chord (hn : 0 < n) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E n → E n, Measurable u →
    ∃ ρ : E n → E n, IsRigid ρ ∧ ∫⁻ x in ball 0 1, ‖u x - ρ x‖ₑ ≤ C * chordInt u := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_affine_of_chord hn
  set W := volume (ball (0 : E n) 1) with hW
  have hWt : W ≠ ⊤ := measure_ball_lt_top.ne
  set K : ℝ≥0∞ := 64 * (volume (ball (0 : E n) (1 / 4)))⁻¹ ^ 2 with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top
    (ENNReal.inv_ne_top.2 (measure_ball_pos volume 0 (by norm_num)).ne'))
  set C₂ : ℝ≥0∞ := 1 + 4 * W * C₁ with hC₂
  have hC₂t : C₂ ≠ ⊤ := by finiteness
  refine ⟨C₁ + W * (n * (n * (K * C₂))), by finiteness, fun u hu ↦ ?_⟩
  obtain ⟨M, b, hM⟩ := h₁ u hu
  set δ := chordInt u with hδ
  set a : E n → E n := fun x ↦ M x + b with ha
  have hac : Continuous a := (LinearMap.continuous_of_finiteDimensional M).add continuous_const
  have hd : Measurable fun x ↦ ‖u x - a x‖ₑ := (hu.sub hac.measurable).eNorm
  -- the quadratic form
  have hD : ∫⁻ x in ball (0 : E n) 1, ∫⁻ y in ball 0 1, ‖⟪M (x - y), x - y⟫‖ₑ ≤ C₂ * δ := by
    have hp : ∀ x ∈ ball (0 : E n) 1, ∀ y ∈ ball (0 : E n) 1, ‖⟪M (x - y), x - y⟫‖ₑ ≤
        ‖chord u x y‖ₑ + (2 * ‖u x - a x‖ₑ + 2 * ‖u y - a y‖ₑ) := fun x hx y hy ↦ by
      rw [mem_ball_zero_iff] at hx hy
      have e : ⟪M (x - y), x - y⟫ = chord u x y + (⟪u y - a y, x - y⟫ - ⟪u x - a x, x - y⟫) := by
        simp only [chord, ha, map_sub, inner_sub_left, inner_add_left]; ring
      have hxy : ‖x - y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have hi : ∀ c : E n, ‖⟪c, x - y⟫‖ₑ ≤ 2 * ‖c‖ₑ := fun c ↦ by
        have h2 : 2 * ‖c‖ₑ = ENNReal.ofReal (2 * ‖c‖) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ofReal_norm]
        rw [h2, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
        rw [mul_comm]; gcongr
      rw [e]
      refine (eNorm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [add_comm (2 * ‖u x - a x‖ₑ)]
      exact eNorm_sub_le.trans (add_le_add (hi _) (hi _))
    have hcx : ∀ x, Measurable fun y ↦ ‖chord u x y‖ₑ := fun x ↦
      ((measurable_chord hu).comp (measurable_const.prodMk measurable_id)).eNorm
    have hcm : Measurable fun x ↦ ∫⁻ y in ball (0 : E n) 1, ‖chord u x y‖ₑ :=
      (measurable_chord hu).eNorm.lintegral_prod_right'
    calc ∫⁻ x in ball (0 : E n) 1, ∫⁻ y in ball 0 1, ‖⟪M (x - y), x - y⟫‖ₑ
        ≤ ∫⁻ x in ball (0 : E n) 1, ∫⁻ y in ball 0 1,
            (‖chord u x y‖ₑ + (2 * ‖u x - a x‖ₑ + 2 * ‖u y - a y‖ₑ)) :=
          setLIntegral_mono' measurableSet_ball fun x hx ↦
            setLIntegral_mono' measurableSet_ball fun y hy ↦ hp x hx y hy
      _ = δ + (2 * W * (∫⁻ x in ball (0 : E n) 1, ‖u x - a x‖ₑ) +
            2 * W * ∫⁻ x in ball (0 : E n) 1, ‖u x - a x‖ₑ) := by
          have e1 : ∀ x, ∫⁻ y in ball (0 : E n) 1,
              (‖chord u x y‖ₑ + (2 * ‖u x - a x‖ₑ + 2 * ‖u y - a y‖ₑ)) =
              (∫⁻ y in ball (0 : E n) 1, ‖chord u x y‖ₑ) + (2 * W * ‖u x - a x‖ₑ +
                2 * ∫⁻ y in ball (0 : E n) 1, ‖u y - a y‖ₑ) := fun x ↦ by
            rw [lintegral_add_left (hcx x), lintegral_add_left measurable_const, setLIntegral_const,
              lintegral_const_mul _ hd]
            ring
          simp only [e1]
          rw [lintegral_add_left hcm, lintegral_add_left (hd.const_mul _),
            lintegral_const_mul _ hd, setLIntegral_const, hδ, chordInt]
          ring
      _ ≤ δ + (2 * W * (C₁ * δ) + 2 * W * (C₁ * δ)) := by gcongr
      _ = C₂ * δ := by rw [hC₂]; ring
  refine ⟨skewPart M b, isRigid_skewPart M b, ?_⟩
  have hdiff : ∀ x ∈ ball (0 : E n) 1, ‖a x - skewPart M b x‖ₑ ≤ n * (n * (K * (C₂ * δ))) :=
    fun x hx ↦ by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (norm_sub_skewPart_le M b x
        (mem_ball_zero_iff.1 hx).le)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _]
      refine (Finset.sum_le_sum fun i _ ↦ ?_ : _ ≤ ∑ _i : Fin n, n * (K * (C₂ * δ))).trans
        (le_of_eq (by simp))
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ abs_nonneg _]
      refine (Finset.sum_le_sum fun j _ ↦ ?_ : _ ≤ ∑ _j : Fin n, K * (C₂ * δ)).trans
        (le_of_eq (by simp))
      rw [← Real.norm_eq_abs, ofReal_norm]
      exact (enorm_symm_le M i j).trans (by gcongr)
  calc ∫⁻ x in ball (0 : E n) 1, ‖u x - skewPart M b x‖ₑ
      ≤ ∫⁻ x in ball (0 : E n) 1, (‖u x - a x‖ₑ + n * (n * (K * (C₂ * δ)))) := by
        refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
        rw [← sub_add_sub_cancel (u x) (a x)]
        exact (eNorm_add_le _ _).trans (add_le_add le_rfl (hdiff x hx))
    _ ≤ C₁ * δ + n * (n * (K * (C₂ * δ))) * W := by
        rw [lintegral_add_left hd, setLIntegral_const]
        gcongr
    _ = _ := by ring

end BD
