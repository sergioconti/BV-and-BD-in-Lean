/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Countably rectifiable sets (graph form) and the Lipschitz graph lemma

`IsCountablyRectifiable S`: `S` is covered by countably many images of Lipschitz maps defined on
hyperplanes (subspaces of dimension `n - 1`). No Hausdorff measure is involved.

`exists_lipschitz_graph`: if `K` satisfies the cone condition `|ν₀(y - x)| ≤ θ‖y - x‖`, `θ < 1`,
then `K` lies in the image of a Lipschitz map `ker ν₀ → E` (graph over the hyperplane `ker ν₀`).
## Main declarations

* `IsCountablyRectifiable`.
* `exists_lipschitz_graph`: the Lipschitz graph lemma.
* `isCountablyRectifiable_iff_lipschitz`: equivalently, `S` is covered by countably many Lipschitz
  images of `ℝ^{n-1}`.
-/

open Set
open scoped NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BV

/-- `S` is covered by countably many Lipschitz images of hyperplanes. -/
def IsCountablyRectifiable (S : Set E) : Prop :=
  ∃ (V : ℕ → Submodule ℝ E) (F : ∀ i, V i → E) (L : ℕ → ℝ≥0),
    (∀ i, Module.finrank ℝ (V i) + 1 = Module.finrank ℝ E) ∧ (∀ i, LipschitzWith (L i) (F i)) ∧
      S ⊆ ⋃ i, range (F i)

theorem finrank_ker_add_one (ν₀ : E →L[ℝ] ℝ) (h : ν₀ ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (ν₀ : E →ₗ[ℝ] ℝ)) + 1 = Module.finrank ℝ E := by
  have hr : LinearMap.range (ν₀ : E →ₗ[ℝ] ℝ) = ⊤ := by
    obtain ⟨y, hy⟩ : ∃ y, ν₀ y ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (ContinuousLinearMap.ext hc)
    refine LinearMap.range_eq_top.2 fun t ↦ ⟨(t / ν₀ y) • y, ?_⟩
    simp [hy]
  have := LinearMap.finrank_range_add_finrank_ker (ν₀ : E →ₗ[ℝ] ℝ)
  rw [hr, finrank_top, Module.finrank_self] at this
  omega

theorem exists_lipschitz_graph (ν₀ : E →L[ℝ] ℝ) (hν : ‖ν₀‖ = 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) (K : Set E) (hK : ∀ x ∈ K, ∀ y ∈ K, |ν₀ (y - x)| ≤ θ * ‖y - x‖) :
    ∃ (F : LinearMap.ker (ν₀ : E →ₗ[ℝ] ℝ) → E) (L : ℝ≥0), LipschitzWith L F ∧ K ⊆ range F := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set u : E := (InnerProductSpace.toDual ℝ E).symm ν₀ with hu
  have hun : ‖u‖ = 1 := by rw [hu, LinearIsometryEquiv.norm_map, hν]
  have hνv : ∀ v, ν₀ v = inner ℝ u v := fun v ↦
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := ν₀)).symm
  have hνu : ν₀ u = 1 := by
    rw [hνv, real_inner_self_eq_norm_sq, hun]; norm_num
  -- the projection onto the hyperplane
  set P : E → E := fun v ↦ v - ν₀ v • u with hP
  have hPmem : ∀ v, P v ∈ LinearMap.ker (ν₀ : E →ₗ[ℝ] ℝ) := fun v ↦ by
    simp [hP, hνu]
  have hPsub : ∀ a b, P a - P b = P (a - b) := fun a b ↦ by
    simp only [hP, map_sub, sub_smul]; abel
  have hPythag : ∀ v, ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ν₀ v ^ 2 := fun v ↦ by
    have h1 : v = P v + ν₀ v • u := by simp [hP]
    have h2 : inner ℝ (P v) (ν₀ v • u) = 0 := by
      rw [inner_smul_right, real_inner_comm, ← hνv]
      simp [hP, hνu]
    conv_lhs => rw [h1]
    rw [norm_add_sq_real, h2, norm_smul, mul_pow, hun]
    simp [Real.norm_eq_abs, sq_abs]
  -- the Lipschitz constant
  set Lr : ℝ := θ / Real.sqrt (1 - θ ^ 2) with hLr
  have h1θ : 0 < 1 - θ ^ 2 := by nlinarith
  have hLr0 : 0 ≤ Lr := by positivity
  have hcone : ∀ x ∈ K, ∀ y ∈ K, |ν₀ (y - x)| ≤ Lr * ‖P (y - x)‖ := by
    intro x hx y hy
    have h := hK x hx y hy
    set v := y - x
    have hsq : ν₀ v ^ 2 ≤ θ ^ 2 * (‖P v‖ ^ 2 + ν₀ v ^ 2) := by
      rw [← hPythag, ← mul_pow, ← sq_abs (ν₀ v)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hLr, div_pow, Real.sq_sqrt h1θ.le]
    rw [mul_comm, ← mul_div_assoc, le_div_iff₀ h1θ]
    nlinarith
  -- the function on the image of `K`
  classical
  set T : Set (LinearMap.ker (ν₀ : E →ₗ[ℝ] ℝ)) := {z | ∃ x ∈ K, P x = z} with hT
  set g : LinearMap.ker (ν₀ : E →ₗ[ℝ] ℝ) → ℝ :=
    fun z ↦ if h : ∃ x ∈ K, P x = z then ν₀ h.choose else 0 with hg
  have hgx : ∀ x ∈ K, g ⟨P x, hPmem x⟩ = ν₀ x := by
    intro x hx
    have hex : ∃ x' ∈ K, P x' = P x := ⟨x, hx, rfl⟩
    have hg' : g ⟨P x, hPmem x⟩ = ν₀ hex.choose := by simp only [hg]; rw [dite_eq_left hex]
    rw [hg']
    obtain ⟨hc1, hc2⟩ := hex.choose_spec
    have := hcone x hx _ hc1
    rw [← hPsub, hc2, sub_self, norm_zero, mul_zero, abs_nonpos_iff, map_sub, sub_eq_zero] at this
    exact this
  have hgL : LipschitzOnWith Lr.toNNReal g T := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_
    obtain ⟨x, hx, hxz⟩ := hz
    obtain ⟨x', hx', hxz'⟩ := hz'
    obtain rfl : z = ⟨P x, hPmem x⟩ := Subtype.ext hxz.symm
    obtain rfl : z' = ⟨P x', hPmem x'⟩ := Subtype.ext hxz'.symm
    rw [hgx x hx, hgx x' hx', Real.dist_eq, Real.coe_toNNReal _ hLr0, dist_eq_norm]
    have := hcone x' hx' x hx
    rw [← map_sub]
    simpa [← hPsub] using this
  obtain ⟨g', hg'L, hg'⟩ := hgL.extend_real
  refine ⟨fun z ↦ (z : E) + g' z • u, 1 + Lr.toNNReal, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
    have h1 := hg'L.dist_le_mul z z'
    rw [Real.dist_eq] at h1
    have hd : dist z z' = ‖(z : E) - z'‖ := by rw [dist_eq_norm]; rfl
    rw [hd] at h1
    rw [dist_eq_norm, hd]
    have : (z : E) + g' z • u - ((z' : E) + g' z' • u) = ((z : E) - z') + (g' z - g' z') • u := by
      rw [sub_smul]; abel
    rw [this]
    calc ‖((z : E) - z') + (g' z - g' z') • u‖ ≤ ‖(z : E) - z'‖ + ‖(g' z - g' z') • u‖ :=
          norm_add_le _ _
      _ = ‖(z : E) - z'‖ + |g' z - g' z'| := by rw [norm_smul, hun, mul_one, Real.norm_eq_abs]
      _ ≤ ‖(z : E) - z'‖ + (Lr.toNNReal : ℝ) * ‖(z : E) - z'‖ := by gcongr
      _ = ((1 + Lr.toNNReal : ℝ≥0) : ℝ) * ‖(z : E) - z'‖ := by
          push_cast; rw [add_mul, one_mul]
  · intro x hx
    refine ⟨⟨P x, hPmem x⟩, ?_⟩
    have := hg' (show (⟨P x, hPmem x⟩ : LinearMap.ker (ν₀ : E →ₗ[ℝ] ℝ)) ∈ T from ⟨x, hx, rfl⟩)
    change (P x) + g' ⟨P x, hPmem x⟩ • u = x
    rw [← this, hgx x hx]
    simp [hP]

omit [FiniteDimensional ℝ E] in
theorem IsCountablyRectifiable.mono {S T : Set E} (h : IsCountablyRectifiable T) (hST : S ⊆ T) :
    IsCountablyRectifiable S := by
  obtain ⟨V, F, L, h1, h2, h3⟩ := h
  exact ⟨V, F, L, h1, h2, hST.trans h3⟩

/-- **Countable rectifiability with Lipschitz maps on `ℝ^{n-1}`**: for `n = k + 1`, `S` is countably
`(n-1)`-rectifiable iff it is covered by countably many Lipschitz images of `ℝᵏ`. -/
theorem isCountablyRectifiable_iff_lipschitz {k : ℕ} (hk : Module.finrank ℝ E = k + 1)
    {S : Set E} :
    IsCountablyRectifiable S ↔ ∃ F : ℕ → EuclideanSpace ℝ (Fin k) → E,
      (∀ i, ∃ L, LipschitzWith L (F i)) ∧ S ⊆ ⋃ i, range (F i) := by
  have hdim {V : Submodule ℝ E} (hV : Module.finrank ℝ V + 1 = Module.finrank ℝ E) :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = Module.finrank ℝ V := by
    rw [finrank_euclideanSpace_fin]; omega
  constructor
  · rintro ⟨V, F, L, hV, hL, hS⟩
    let e i := ContinuousLinearEquiv.ofFinrankEq (hdim (hV i))
    refine ⟨fun i ↦ F i ∘ e i, fun i ↦ ⟨_, (hL i).comp
      (e i : EuclideanSpace ℝ (Fin k) →L[ℝ] V i).lipschitzWith⟩,
      hS.trans (iUnion_mono fun i ↦ ?_)⟩
    rw [(e i).surjective.range_comp]
  · rintro ⟨F, hF, hS⟩
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hν : innerSL ℝ v ≠ 0 := fun h ↦ hv (by
      simpa using congrArg (fun f : E →L[ℝ] ℝ ↦ f v) h)
    let V := LinearMap.ker ((innerSL ℝ v : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)
    have hV : Module.finrank ℝ V + 1 = Module.finrank ℝ E := finrank_ker_add_one _ hν
    let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (hdim hV)
    refine ⟨fun _ ↦ V, fun i ↦ F i ∘ e.symm,
      fun i ↦ (hF i).choose * ‖e.symm.toContinuousLinearMap‖₊, fun _ ↦ hV,
      fun i ↦ (hF i).choose_spec.comp e.symm.toContinuousLinearMap.lipschitzWith,
      hS.trans (iUnion_mono fun i ↦ ?_)⟩
    rw [e.symm.surjective.range_comp]

end BV
