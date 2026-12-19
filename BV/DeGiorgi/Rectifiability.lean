/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.GMT.Rectifiable
import BV.DeGiorgi.ConeCondition

/-!
# The reduced boundary is countably rectifiable

`∂*1_A` is covered by countably many Lipschitz images of hyperplanes. The proof writes
`∂*1_A` as a countable union of the explicit sets
`coneSet j m`, on which the cone condition `|ν_x(y - x)| ≤ ε‖y - x‖` holds for nearby points, and
then cuts these into pieces on which `ν_x` is close to a fixed functional and which have small
diameter; each piece is a Lipschitz graph (`exists_lipschitz_graph`).

## Main declarations

* `coneSet j m`: the pieces of `∂*1_A` with uniform density and flatness at scales `< 1/(j+1)`.
* `exists_countable_cone_cover`: a countable cover of `∂*1_A` by compact pieces with the cone
  property.
* `reducedBoundary_isCountablyRectifiable`: `∂*1_A` is countably `(n-1)`-rectifiable.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

/-- Reindexing a countable cover by a surjection from `ℕ`. -/
theorem isCountablyRectifiable_of_countable {ι : Type*} [Countable ι] [Nonempty ι] {S : Set E}
    (V : ι → Submodule ℝ E) (F : ∀ i, V i → E) (L : ι → ℝ≥0)
    (hV : ∀ i, Module.finrank ℝ (V i) + 1 = Module.finrank ℝ E)
    (hF : ∀ i, LipschitzWith (L i) (F i)) (hS : S ⊆ ⋃ i, range (F i)) :
    IsCountablyRectifiable S := by
  obtain ⟨s, hs⟩ := exists_surjective_nat ι
  refine ⟨fun k ↦ V (s k), fun k ↦ F (s k), fun k ↦ L (s k), fun k ↦ hV _, fun k ↦ hF _,
    hS.trans ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨k, rfl⟩ := hs i
  exact mem_iUnion.2 ⟨k, hi⟩

section Cover

variable (Ω) (A : Set E) (ε : ℝ)

/-- The density constant `1/(m+1)`. -/
def coneC (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((m : ℝ) + 1))

/-- Points of the reduced boundary at which, at all scales `< 1/(j+1)`, both `A` and its complement
have density `≥ c_m` and `A` is `c_m/2 · (ε/2)ⁿ`-close to the half-space. -/
def coneSet (j m : ℕ) : Set E :=
  {x | x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) ∧
    ∀ r : ℝ, 0 < r → r < 1 / ((j : ℝ) + 1) →
      coneC m * ENNReal.ofReal r ^ Module.finrank ℝ E ≤ volume (A ∩ ball x r) ∧
      coneC m * ENNReal.ofReal r ^ Module.finrank ℝ E ≤ volume (ball x r \ A) ∧
      volume (symmDiff A {z | 0 < reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x (z - x)} ∩
        ball x (2 * r)) ≤ coneC m / 2 * ENNReal.ofReal (ε * r / 2) ^ Module.finrank ℝ E}

variable {Ω A ε}

theorem reducedBoundary_subset_iUnion_coneSet (hε0 : 0 < ε) (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) ⊆ ⋃ (j : ℕ) (m : ℕ), coneSet Ω A ε j m := by
  intro x hx
  obtain ⟨c, hc, r₀, hr₀, hvol⟩ := reducedBoundary_volume_lower hA hf hx hp
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < c by exact_mod_cast hc)
  set n := Module.finrank ℝ E with hn
  have hcm : coneC m ≤ c := by
    unfold coneC
    exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).2 (by simpa using hm.le)
  set η : ℝ := 1 / ((m : ℝ) + 1) / 2 * (ε / 2) ^ n with hη
  have hηpos : 0 < η := by rw [hη]; positivity
  have hflat := eventually_volume_symmDiff_halfSpace_le hA hf hx hp hηpos
  obtain ⟨r₁, hr₁, hr₁'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 hflat)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < min r₀ r₁ by
    exact lt_min hr₀ hr₁)
  refine mem_iUnion₂.2 ⟨j, m, hx, fun r hr hrj ↦ ?_⟩
  have hrr₀ : r < r₀ := lt_of_lt_of_le hrj (le_trans hj.le (min_le_left _ _))
  have hrr₁ : r < r₁ := lt_of_lt_of_le hrj (le_trans hj.le (min_le_right _ _))
  obtain ⟨h1, h2⟩ := hvol r hr hrr₀
  refine ⟨le_trans (by gcongr) h1, le_trans (by gcongr) h2, ?_⟩
  refine (hr₁' ⟨hr, hrr₁⟩).trans (le_of_eq ?_)
  have e : coneC m / 2 = ENNReal.ofReal (1 / ((m : ℝ) + 1) / 2) := by
    unfold coneC
    have := ENNReal.ofReal_div_of_pos (x := 1 / ((m : ℝ) + 1)) (by norm_num : (0 : ℝ) < 2)
    rw [this]; simp
  have hε0' : 0 ≤ ε / 2 := by positivity
  rw [e, hη, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    show ε * r / 2 = ε / 2 * r by ring, ENNReal.ofReal_mul hε0', mul_pow, mul_assoc]

/-- The cone condition on `coneSet`. -/
theorem abs_reducedNormal_le_of_mem_coneSet (hε0 : 0 < ε) (hε1 : ε < 1) {j m : ℕ} {x y : E}
    (hx : x ∈ coneSet Ω A ε j m) (hy : y ∈ coneSet Ω A ε j m) (hxy : x ≠ y)
    (hr : ‖y - x‖ < 1 / ((j : ℝ) + 1)) :
    |reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x (y - x)| ≤ ε * ‖y - x‖ := by
  have hr0 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  set ρ := ε * ‖y - x‖ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < ‖y - x‖ := by rw [hρ]; nlinarith
  obtain ⟨hA, hB, -⟩ := hy.2 ρ hρ0 (hρr.trans hr)
  obtain ⟨-, -, hC⟩ := hx.2 ‖y - x‖ hr0 hr
  have hcpos : coneC m ≠ 0 := by
    unfold coneC; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine abs_apply_le_of_density (A := A) _ (le_of_eq (norm_reducedNormal hx.1)) hε0 hε1 hxy hA hB
    (lt_of_le_of_lt hC ?_)
  have hρ' : (ENNReal.ofReal ρ) ^ Module.finrank ℝ E ≠ 0 := by
    exact pow_ne_zero _ (ENNReal.ofReal_pos.2 hρ0).ne'
  refine (ENNReal.mul_lt_mul_iff_left ?_ ?_).2 (ENNReal.half_lt_self hcpos ?_)
  · exact hρ'
  · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  · unfold coneC; exact ENNReal.ofReal_ne_top

end Cover

/-- Countable cover of `∂*1_A` by compact pieces with the cone property of aperture `θ`, each with
respect to a unit functional. -/
theorem exists_countable_cone_cover {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ (ν : ℕ → E →L[ℝ] ℝ) (T : ℕ → Set E), (∀ i, ‖ν i‖ = 1) ∧ (∀ i, IsCompact (T i)) ∧
      reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)) ⊆ ⋃ i, T i ∧
      ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, |ν i (y - x)| ≤ θ * ‖y - x‖ := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set f := A.indicator fun _ ↦ (1 : ℝ) with hfdef
  set ε : ℝ := θ / 4 with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hεdef]; linarith
  -- dense sequences in the unit sphere of the dual and in `E`
  have : FiniteDimensional ℝ (E →L[ℝ] ℝ) :=
    LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ))
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  obtain ⟨g₀, hg₀, -⟩ := exists_dual_vector ℝ x₀ (norm_ne_zero_iff.2 hx₀)
  have : Nonempty {ν : E →L[ℝ] ℝ // ‖ν‖ = 1} := ⟨⟨g₀, hg₀⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq {ν : E →L[ℝ] ℝ // ‖ν‖ = 1}
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq E
  -- the pieces
  let K : ℕ × ℕ × ℕ × ℕ → Set E := fun t ↦ coneSet Ω A ε t.1 t.2.1 ∩
    {x | ‖reducedNormal Ω f x - (u t.2.2.1 : E →L[ℝ] ℝ)‖ < ε} ∩
    ball (q t.2.2.2) (1 / (4 * ((t.1 : ℝ) + 1)))
  have hKcone : ∀ t, ∀ x ∈ K t, ∀ y ∈ K t, |(u t.2.2.1 : E →L[ℝ] ℝ) (y - x)| ≤ θ * ‖y - x‖ := by
    intro t x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp
    have hdist : ‖y - x‖ < 1 / ((t.1 : ℝ) + 1) := by
      have ha : 0 < (t.1 : ℝ) + 1 := by positivity
      have h1 : dist x (q t.2.2.2) < 1 / (4 * ((t.1 : ℝ) + 1)) := hx.2
      have h2 : dist y (q t.2.2.2) < 1 / (4 * ((t.1 : ℝ) + 1)) := hy.2
      have h3 : dist y x ≤ dist y (q t.2.2.2) + dist x (q t.2.2.2) := dist_triangle_right y x _
      rw [← dist_eq_norm]
      calc dist y x < 1 / (4 * ((t.1 : ℝ) + 1)) + 1 / (4 * ((t.1 : ℝ) + 1)) := by linarith
        _ < 1 / ((t.1 : ℝ) + 1) := by
          have e : 1 / (4 * ((t.1 : ℝ) + 1)) + 1 / (4 * ((t.1 : ℝ) + 1)) =
              (1 / ((t.1 : ℝ) + 1)) / 2 := by field_simp; ring
          have : 0 < 1 / ((t.1 : ℝ) + 1) := by positivity
          rw [e]; linarith
    have hcone := abs_reducedNormal_le_of_mem_coneSet hε0 hε1 hx.1.1 hy.1.1 hxy hdist
    have hxu : ‖reducedNormal Ω f x - (u t.2.2.1 : E →L[ℝ] ℝ)‖ < ε := hx.1.2
    have hle : |(u t.2.2.1 : E →L[ℝ] ℝ) (y - x)| ≤
        |reducedNormal Ω f x (y - x)| +
          ‖reducedNormal Ω f x - (u t.2.2.1 : E →L[ℝ] ℝ)‖ * ‖y - x‖ := by
      have e1 : (u t.2.2.1 : E →L[ℝ] ℝ) (y - x) = reducedNormal Ω f x (y - x) -
          (reducedNormal Ω f x - (u t.2.2.1 : E →L[ℝ] ℝ)) (y - x) := by simp
      rw [e1]
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      exact (Real.norm_eq_abs _).symm.le.trans ((ContinuousLinearMap.le_opNorm _ _))
    have h5 : ‖reducedNormal Ω f x - (u t.2.2.1 : E →L[ℝ] ℝ)‖ * ‖y - x‖ ≤ ε * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right hxu.le (norm_nonneg _)
    have h6 : 0 ≤ ‖y - x‖ := norm_nonneg _
    rw [hεdef] at hcone h5
    nlinarith
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ × ℕ × ℕ × ℕ)
  refine ⟨fun k ↦ (u (s k).2.2.1 : E →L[ℝ] ℝ), fun k ↦ closure (K (s k)), fun k ↦ (u _).2, ?_,
    ?_, ?_⟩
  · intro k
    have hsub : closure (K (s k)) ⊆ closedBall (q (s k).2.2.2) (1 / (4 * (((s k).1 : ℝ) + 1))) :=
      closure_minimal (fun x hx ↦ ball_subset_closedBall hx.2) isClosed_closedBall
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hsub
  · intro x hx
    obtain ⟨j, m, hxj⟩ := mem_iUnion₂.1 (reducedBoundary_subset_iUnion_coneSet hε0 hA hf hp hx)
    obtain ⟨i, hi⟩ := hu.exists_dist_lt ⟨reducedNormal Ω f x, norm_reducedNormal hx⟩ hε0
    obtain ⟨l, hl⟩ := hq.exists_dist_lt x (show 0 < 1 / (4 * ((j : ℝ) + 1)) by positivity)
    obtain ⟨k, hk⟩ := hs (j, m, i, l)
    refine mem_iUnion.2 ⟨k, subset_closure ?_⟩
    rw [hk]
    exact ⟨⟨hxj, by rwa [Subtype.dist_eq, dist_eq_norm] at hi⟩, hl⟩
  · intro k x hx y hy
    have hclosed : IsClosed {z : E × E | |(u (s k).2.2.1 : E →L[ℝ] ℝ) (z.2 - z.1)| ≤
        θ * ‖z.2 - z.1‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hmem : (x, y) ∈ closure (K (s k) ×ˢ K (s k)) := by
      rw [closure_prod_eq]; exact ⟨hx, hy⟩
    have hsub : K (s k) ×ˢ K (s k) ⊆ {z : E × E | |(u (s k).2.2.1 : E →L[ℝ] ℝ) (z.2 - z.1)| ≤
        θ * ‖z.2 - z.1‖} := fun z hz ↦ hKcone (s k) z.1 hz.1 z.2 hz.2
    exact closure_minimal hsub hclosed hmem

/-- **The reduced boundary is countably rectifiable** (covered by countably many Lipschitz images
of hyperplanes; no exceptional null set is needed). -/
theorem reducedBoundary_isCountablyRectifiable {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    IsCountablyRectifiable (reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) := by
  obtain ⟨ν, T, hν, -, hcov, hcone⟩ := exists_countable_cone_cover hA hf hp
    (θ := 1 / 2) (by norm_num) (by norm_num)
  have hg : ∀ i, ∃ (F : LinearMap.ker ((ν i : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) → E) (L : ℝ≥0),
      LipschitzWith L F ∧ T i ⊆ range F := fun i ↦
    exists_lipschitz_graph (ν i) (hν i) (by norm_num) (by norm_num) (T i) (hcone i)
  choose F L hL hKF using hg
  refine isCountablyRectifiable_of_countable (ι := ℕ)
    (fun i ↦ LinearMap.ker ((ν i : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) F L (fun i ↦ ?_) hL ?_
  · exact finrank_ker_add_one _ (by
      intro h; have := hν i; rw [h, norm_zero] at this; exact zero_ne_one this)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    exact mem_iUnion.2 ⟨i, hKF i hi⟩

end BV
