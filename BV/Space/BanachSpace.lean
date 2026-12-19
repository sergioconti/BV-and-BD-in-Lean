/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Approx.StrictApprox

/-!
# `BV(Ω)` as a Banach space

`BVSpace Ω` is the space of (a.e. classes of) functions of bounded variation on `Ω`, i.e. the
subspace of `L¹(Ω)` consisting of the classes with `V(f, Ω) < ∞`, with the norm
`‖f‖ = ‖f‖_{L¹(Ω)} + V(f, Ω)`.

Completeness only uses the lower semicontinuity of `V` (`variation_le_liminf`) and the
completeness of `L¹`: if `u_k` is Cauchy in `BV`, it converges in `L¹` to some `f`, and
`V(f - u_n) ≤ liminf_k V(u_k - u_n)` is small for large `n`.

## Main declarations

* `BVSpace Ω`: the space `BV(Ω)`, a submodule of `L¹(Ω)` with a new norm.
* `BVSpace.instNormedAddCommGroup`, `BVSpace.instNormedSpace`, `BVSpace.instCompleteSpace`.
-/

open MeasureTheory Distribution TopologicalSpace Filter Topology
open scoped Distributions ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] {Ω : Opens E}

namespace BV

/-- The variation of an `L¹(Ω)` class. -/
abbrev varLp (Ω : Opens E) (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) : ℝ≥0∞ :=
  variation Ω f

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrableOn_lp (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) : IntegrableOn f Ω :=
  L1.integrable_coeFn f

theorem varLp_add_le (f g : Lp ℝ 1 (volume.restrict (Ω : Set E))) :
    varLp Ω (f + g) ≤ varLp Ω f + varLp Ω g := by
  have h := variation_add_le (integrableOn_lp f).locallyIntegrableOn
    (integrableOn_lp g).locallyIntegrableOn
  unfold varLp
  rwa [← variation_congr_ae (Lp.coeFn_add f g)] at h

omit [BorelSpace E] in
theorem varLp_neg (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) : varLp Ω (-f) = varLp Ω f := by
  unfold varLp
  rw [variation_congr_ae (Lp.coeFn_neg f), variation_neg]

omit [BorelSpace E] in
theorem varLp_smul (c : ℝ) (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) :
    varLp Ω (c • f) = ENNReal.ofReal |c| * varLp Ω f := by
  unfold varLp
  rw [variation_congr_ae (Lp.coeFn_smul c f), variation_smul]

omit [BorelSpace E] in
theorem varLp_zero : varLp Ω (0 : Lp ℝ 1 (volume.restrict (Ω : Set E))) = 0 := by
  unfold varLp
  rw [variation_congr_ae (Lp.coeFn_zero ℝ 1 _)]
  simp [variation]

theorem varLp_sub_le (f g : Lp ℝ 1 (volume.restrict (Ω : Set E))) :
    varLp Ω (f - g) ≤ varLp Ω f + varLp Ω g := by
  simpa [sub_eq_add_neg, varLp_neg] using varLp_add_le f (-g)

variable (Ω) in
/-- The subspace of `L¹(Ω)` of classes of bounded variation. -/
def bvSubmodule : Submodule ℝ (Lp ℝ 1 (volume.restrict (Ω : Set E))) where
  carrier := {f | varLp Ω f < ∞}
  add_mem' {f g} hf hg := (varLp_add_le f g).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  zero_mem' := by simp [varLp_zero]
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, varLp_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

variable (Ω) in
/-- The space `BV(Ω)`: classes of `L¹(Ω)` functions with finite total variation, normed by
`‖f‖₁ + V(f, Ω)`. -/
def BVSpace : Type _ := bvSubmodule Ω

namespace BVSpace

instance : AddCommGroup (BVSpace Ω) := inferInstanceAs (AddCommGroup (bvSubmodule Ω))

instance : Module ℝ (BVSpace Ω) := inferInstanceAs (Module ℝ (bvSubmodule Ω))

/-- The underlying `L¹(Ω)` class. -/
def toLp : BVSpace Ω →ₗ[ℝ] Lp ℝ 1 (volume.restrict (Ω : Set E)) :=
  (bvSubmodule Ω).subtype

/-- Build an element of `BV(Ω)` from an `L¹` class of finite variation. -/
def mk (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) (hf : varLp Ω f < ∞) : BVSpace Ω :=
  (⟨f, hf⟩ : bvSubmodule Ω)

@[simp] theorem toLp_mk (f : Lp ℝ 1 (volume.restrict (Ω : Set E))) (hf : varLp Ω f < ∞) :
    toLp (mk f hf) = f := rfl

theorem toLp_injective : Function.Injective (toLp : BVSpace Ω →ₗ[ℝ] _) :=
  Subtype.val_injective

theorem varLp_toLp_lt_top (f : BVSpace Ω) : varLp Ω (toLp f) < ∞ := (f : bvSubmodule Ω).2

/-- The total variation of an element of `BV(Ω)`, as a real number. -/
def var (f : BVSpace Ω) : ℝ := (varLp Ω (toLp f)).toReal

theorem var_nonneg (f : BVSpace Ω) : 0 ≤ var f := ENNReal.toReal_nonneg

theorem var_add_le (f g : BVSpace Ω) : var (f + g) ≤ var f + var g := by
  unfold var
  rw [← ENNReal.toReal_add (varLp_toLp_lt_top f).ne (varLp_toLp_lt_top g).ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(varLp_toLp_lt_top f).ne,
    (varLp_toLp_lt_top g).ne⟩) (varLp_add_le _ _)

theorem var_neg (f : BVSpace Ω) : var (-f) = var f := by
  unfold var
  rw [show toLp (-f) = -toLp f from map_neg _ _, varLp_neg]

theorem var_smul (c : ℝ) (f : BVSpace Ω) : var (c • f) = |c| * var f := by
  unfold var
  rw [map_smul, varLp_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]

/-- The norm on `BV(Ω)`: `‖f‖_{L¹(Ω)} + V(f, Ω)`. -/
def bvNorm (f : BVSpace Ω) : ℝ := ‖toLp f‖ + var f

theorem norm_toLp_le_bvNorm (f : BVSpace Ω) : ‖toLp f‖ ≤ bvNorm f := by
  unfold bvNorm; linarith [var_nonneg f]

/-- The norm as an `AddGroupNorm`. -/
def addGroupNorm : AddGroupNorm (BVSpace Ω) where
  toFun := bvNorm
  map_zero' := by simp [bvNorm, var, varLp_zero]
  add_le' f g := by
    simp only [bvNorm, map_add]
    linarith [norm_add_le (toLp f) (toLp g), var_add_le f g]
  neg' f := by simp [bvNorm, var_neg]
  eq_zero_of_map_eq_zero' f hf := by
    have h := norm_toLp_le_bvNorm f
    have h0 : bvNorm f = 0 := hf
    have : ‖toLp f‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact toLp_injective (by rw [map_zero]; exact norm_eq_zero.1 this)

instance instNormedAddCommGroup : NormedAddCommGroup (BVSpace Ω) :=
  addGroupNorm.toNormedAddCommGroup

theorem norm_def (f : BVSpace Ω) : ‖f‖ = ‖toLp f‖ + var f := rfl

theorem norm_toLp_le (f : BVSpace Ω) : ‖toLp f‖ ≤ ‖f‖ := norm_toLp_le_bvNorm f

theorem var_le_norm (f : BVSpace Ω) : var f ≤ ‖f‖ := by
  rw [norm_def]; linarith [norm_nonneg (toLp f)]

instance instNormedSpace : NormedSpace ℝ (BVSpace Ω) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, map_smul, norm_smul, var_smul, Real.norm_eq_abs]
    exact le_of_eq (by ring)

theorem dist_def (f g : BVSpace Ω) : dist f g = ‖toLp f - toLp g‖ + var (f - g) := by
  rw [dist_eq_norm, norm_def, map_sub]

/-- **`BV(Ω)` is a Banach space.** -/
instance instCompleteSpace : CompleteSpace (BVSpace Ω) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  -- `u` is Cauchy in `L¹`, hence converges to some `f`.
  have hu1 : CauchySeq fun n ↦ toLp (u n) := by
    rw [Metric.cauchySeq_iff'] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have := hN n hn
    rw [dist_eq_norm] at this ⊢
    exact lt_of_le_of_lt (by simpa using norm_toLp_le (u n - u N) :
      ‖toLp (u n) - toLp (u N)‖ ≤ ‖u n - u N‖) this
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hu1
  -- `V(f - u_n)` is small for large `n`, by lower semicontinuity.
  have key : ∀ ε > 0, ∃ N, ∀ n ≥ N, varLp Ω (f - toLp (u n)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hconv : Tendsto (fun m ↦ ∫ x in Ω, ‖(toLp (u m) - toLp (u n) : Lp ℝ 1 _) x -
        (f - toLp (u n) : Lp ℝ 1 _) x‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ ‖toLp (u m) - f‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 hf
      refine h1.congr fun m ↦ ?_
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (toLp (u m)) f, Lp.coeFn_sub (toLp (u m)) (toLp (u n)),
        Lp.coeFn_sub f (toLp (u n))] with x h1 h2 h3
      rw [h1, h2, h3]
      congr 1
      simp only [Pi.sub_apply]
      ring
    have hdist := tendsto_integral_mul_testFunction_of_tendsto_integral_norm_sub
      (L1.integrable_coeFn (f - toLp (u n)))
      (fun m ↦ L1.integrable_coeFn (toLp (u m) - toLp (u n))) hconv
    have := variation_le_liminf (Ω := Ω) (l := atTop)
      (f := ⇑(f - toLp (u n))) (fk := fun m ↦ ⇑(toLp (u m) - toLp (u n))) hdist
    refine this.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [eventually_ge_atTop N] with m hm
    have h := hN m hm n hn
    rw [dist_def] at h
    have e : varLp Ω (toLp (u m) - toLp (u n)) = ENNReal.ofReal (var (u m - u n)) := by
      unfold var
      rw [map_sub, ENNReal.ofReal_toReal]
      rw [← map_sub]
      exact (varLp_toLp_lt_top _).ne
    change varLp Ω _ ≤ _
    rw [e]
    exact ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg (toLp (u m) - toLp (u n))])
  -- `f` has finite variation.
  have hfin : varLp Ω f < ∞ := by
    obtain ⟨N, hN⟩ := key 1 one_pos
    have h := varLp_add_le (f - toLp (u N)) (toLp (u N))
    rw [sub_add_cancel] at h
    exact h.trans_lt (ENNReal.add_lt_top.2 ⟨(hN N le_rfl).trans_lt ENNReal.ofReal_lt_top,
      varLp_toLp_lt_top _⟩)
  refine ⟨mk f hfin, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, h₁⟩ := Metric.tendsto_atTop.1 hf (ε / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := key (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have a := h₁ n (le_of_max_le_left hn)
  have b := h₂ n (le_of_max_le_right hn)
  rw [dist_def]
  have hv : var (u n - mk f hfin) ≤ ε / 4 := by
    unfold var
    rw [map_sub, toLp_mk, ← neg_sub, varLp_neg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) b
  rw [dist_eq_norm] at a
  rw [toLp_mk]
  linarith

end BVSpace

end BV
