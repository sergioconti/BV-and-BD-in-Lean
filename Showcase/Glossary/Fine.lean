/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Main

/-!
# Glossary: fine properties, rectifiability, reduced boundary

The notions of fine properties of `BV` functions and of geometric measure theory that appear in
`BV/Main.lean`, characterized in plain Mathlib terms and in terms of the notions of
`Showcase/Glossary/Derivative.lean` (`MemBV`, `lineDerivMeasure`, `totalVariation = |Df|`, `𝓗[k]`).
Throughout, `ℝⁿ = EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`, `Ω` is an open set of
`ℝⁿ` (`TopologicalSpace.Opens ℝⁿ`), and `B_r(x)` is a ball. Normals are functionals
`ν : ℝⁿ →L[ℝ] ℝ` (for a unit vector `w`, the functional `y ↦ ⟪w, y⟫`); `‖ν‖` is the operator norm.

Averages `⨍` are Bochner averages: they are meaningful when the function is integrable on the
balls in question (Lean gives the value `0` otherwise); for `f` integrable on `Ω` this is the case
on small balls around every point of `Ω`.

## Main declarations

* `hasDensity_iff`: `BV.HasDensity t A x`, the Lebesgue density of `A` at `x` is `t`.
* `mem_approxDiscSet_iff`, `inter_approxDiscSet_eq`: the approximate discontinuity set `S_f`.
* `approxDiscSetIn_iff`: `BV.approxDiscSetIn`, the set `S_f ∩ Ω` as a subset of `Ω`.
* `isApproxJump_iff`: `BV.IsApproxJump f x a b ν`, approximate jump points.
* `mem_jumpSet_iff`: the jump set `J_f` (`BV.jumpSet`).
* `apLimsup_eq`, `apLiminf_eq`: the approximate upper and lower limits `f⁺`, `f⁻`
  (`BV.apLimsup`, `BV.apLiminf`); `apLiminf_eq_of_tendsto`, `apLimsup_eq_max_of_isApproxJump`:
  their values at points of approximate continuity and at jump points.
* `isCountablyRectifiable_iff`, `isCountablyRectifiable_iff_lipschitz`: countably
  `(n-1)`-rectifiable sets (`BV.IsCountablyRectifiable`).
* `isPurelyUnrectifiable_iff`, `isPurelyUnrectifiable_iff_lipschitz`: purely
  `(n-1)`-unrectifiable sets (`BV.IsPurelyUnrectifiable`).
* `projOrth_eq`: the orthogonal projection onto `v^⊥` (`BV.projOrth`).
* `mem_reducedBoundary_iff`, `reducedNormal_spec`: the reduced boundary `∂*f` and the generalized
  normal `ν_f` (`BV.reducedBoundary`, `BV.reducedNormal`).
* `blowupSet_eq`: the blow-up `(A - x)/r` (`BV.blowupSet`).
-/

open MeasureTheory TopologicalSpace Set Metric Filter Topology Module
open scoped ENNReal NNReal

noncomputable section

namespace Showcase.Glossary

open BV

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-! ### Densities and approximate limits -/

/-- **Lebesgue density.** `BV.HasDensity t A x`: the set `A` has density `t` at `x`,
`|A ∩ B_r(x)| / |B_r(x)| → t` as `r → 0+` (ratio of the real parts of the measures). -/
theorem hasDensity_iff (t : ℝ) (A : Set ℝⁿ) (x : ℝⁿ) :
    HasDensity t A x ↔ Tendsto (fun r ↦ (volume (A ∩ ball x r)).toReal / (volume (ball x r)).toReal)
      (𝓝[>] 0) (𝓝 t) :=
  Iff.rfl

/-- **Approximate discontinuity set** `S_f` (`BV.approxDiscSet`): the points `x` at which `f` has
no approximate limit, i.e. there is no `z` with `⨍_{B_r(x)} |f - z| → 0` as `r → 0+`. -/
theorem mem_approxDiscSet_iff (f : ℝⁿ → ℝ) (x : ℝⁿ) :
    x ∈ BV.approxDiscSet f ↔
      ¬ ∃ z : ℝ, Tendsto (fun r ↦ ⨍ y in closedBall x r, |f y - z|) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- **`S_f` with averages in `[0, ∞]`.** For `f` integrable on `Ω`, inside `Ω` the set `S_f` is the
same if the averages are taken as averages `⨍⁻` of `|f - z|` in `[0, ∞]` (no integrability
needed); this is the set `Showcase.approxDiscSet f`. -/
theorem inter_approxDiscSet_eq {f : ℝⁿ → ℝ} (hf : IntegrableOn f Ω) :
    (Ω : Set ℝⁿ) ∩ BV.approxDiscSet f = (Ω : Set ℝⁿ) ∩ {x | ¬ ∃ z : ℝ,
      Tendsto (fun r ↦ ⨍⁻ y in closedBall x r, ‖f y - z‖ₑ) (𝓝[>] 0) (𝓝 0)} := by
  ext x
  refine and_congr_right fun hx ↦ not_congr (exists_congr fun z ↦ ?_)
  have := (integrableNear_of_mem hf hx).tendsto_setLAverage_iff (fun r ↦ subset_rfl) z
  simp only [Real.norm_eq_abs] at this
  exact this.symm

/-- **`S_f` inside `Ω`.** `BV.approxDiscSetIn Ω f : Set Ω` is `S_f ∩ Ω`, as a set of points of the
subtype `Ω` (the library defines it through the extension of `f` by zero outside `Ω`, which does
not change the approximate limits at points of `Ω`). -/
theorem approxDiscSetIn_iff (f : ℝⁿ → ℝ) :
    (∀ x : Ω, x ∈ approxDiscSetIn Ω f ↔ (x : ℝⁿ) ∈ BV.approxDiscSet f) ∧
      Subtype.val '' approxDiscSetIn Ω f = (Ω : Set ℝⁿ) ∩ BV.approxDiscSet f := by
  have h (x : Ω) : x ∈ approxDiscSetIn Ω f ↔ (x : ℝⁿ) ∈ BV.approxDiscSet f :=
    not_congr (exists_congr fun z ↦ hasApproxLimit_indicator_iff f x.2)
  refine ⟨h, Set.ext fun y ↦ ⟨?_, fun ⟨hy, hS⟩ ↦ ⟨⟨y, hy⟩, (h ⟨y, hy⟩).2 hS, rfl⟩⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨x.2, (h x).1 hx⟩

/-! ### Jump points -/

/-- **Approximate jump point.** `BV.IsApproxJump f x a b ν`: `ν` is a functional of norm `1`,
`a ≠ b`, and `f` has the approximate limits `a` and `b` on the two half balls
`B_r⁺(x) = {y ∈ B_r(x) : ν(y - x) > 0}` and `B_r⁻(x) = {y ∈ B_r(x) : ν(y - x) < 0}`:
`⨍_{B_r⁺(x)} |f - a| → 0` and `⨍_{B_r⁻(x)} |f - b| → 0`. (The library's definition is for maps
with values in a normed space; here it is used for `f : ℝⁿ → ℝ`.) In terms of the vector `w`
representing `ν`, this is `Showcase.IsJump f x w a b` if `f` is integrable near `x`
(`Showcase.FedererVolpert.isJump_of_isApproxJump`). -/
theorem isApproxJump_iff {f : ℝⁿ → ℝ} {x : ℝⁿ} {a b : ℝ} {ν : ℝⁿ →L[ℝ] ℝ} :
    IsApproxJump f x a b ν ↔ ‖ν‖ = 1 ∧ a ≠ b ∧
      Tendsto (fun r ↦ ⨍ y in closedBall x r ∩ {y | 0 < ν (y - x)}, |f y - a|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r ↦ ⨍ y in closedBall x r ∩ {y | ν (y - x) < 0}, |f y - b|) (𝓝[>] 0) (𝓝 0) := by
  have h (r : ℝ) : halfBall x (-ν) r = closedBall x r ∩ {y | ν (y - x) < 0} := by
    ext y; simp [halfBall]
  simp only [← h]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- **Jump set** `J_f` (`BV.jumpSet`): the approximate jump points of `f` (for some `a`, `b`, `ν`).
-/
theorem mem_jumpSet_iff (f : ℝⁿ → ℝ) (x : ℝⁿ) :
    x ∈ BV.jumpSet f ↔ ∃ (a b : ℝ) (ν : ℝⁿ →L[ℝ] ℝ), IsApproxJump f x a b ν :=
  BV.mem_jumpSet_iff_exists_isApproxJump

/-! ### Approximate upper and lower limits -/

/-- **Approximate upper limit** `f⁺(x)` (`BV.apLimsup`): the infimum of the levels `t` such that
`{f > t}` has density `0` at `x`. This is `sInf` in `ℝ`, so `f⁺(x) = 0` by convention when this set
of levels is empty or unbounded below (that is, when the approximate upper limit is `±∞`). -/
theorem apLimsup_eq (f : ℝⁿ → ℝ) (x : ℝⁿ) :
    apLimsup f x = sInf {t | HasDensity 0 {y | t < f y} x} := by
  simp [apLimsup, levelBeta]

/-- **Approximate lower limit** `f⁻(x)` (`BV.apLiminf`): the supremum of the levels `t` such that
`{f > t}` has density `1` at `x`. This is `sSup` in `ℝ`, so `f⁻(x) = 0` by convention when this set
of levels is empty or unbounded above (that is, when the approximate lower limit is `±∞`). -/
theorem apLiminf_eq (f : ℝⁿ → ℝ) (x : ℝⁿ) :
    apLiminf f x = sSup {t | HasDensity 1 {y | t < f y} x} := by
  simp [apLiminf, levelAlpha]

/-- **`f⁻ = f⁺` is the approximate limit** at points of `Ω ∖ S_f`, for `f` Borel and integrable
on `Ω`. -/
theorem apLiminf_eq_of_tendsto (hn : 1 ≤ n) {f : ℝⁿ → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) {x : ℝⁿ} (hx : x ∈ (Ω : Set ℝⁿ)) {z : ℝ}
    (hz : Tendsto (fun r ↦ ⨍ y in closedBall x r, |f y - z|) (𝓝[>] 0) (𝓝 0)) :
    apLiminf f x = z ∧ apLimsup f x = z := by
  have : Nontrivial ℝⁿ := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have h1 : apLiminf f x = z := HasApproxLimit.apLiminf_eq hf hfi hx hz
  refine ⟨h1, ?_⟩
  rw [apLimsup_eq_apLiminf_of_notMem hf fun hW ↦ weakDiscSet_subset hfi ⟨hx, hW⟩ ⟨z, hz⟩, h1]

/-- **`f⁺` and `f⁻` at a jump point**: if `f` (Borel, integrable on `Ω`) has an approximate jump
at `x ∈ Ω` with one-sided limits `a`, `b`, then `f⁺(x) = max a b` and `f⁻(x) = min a b`. -/
theorem apLimsup_eq_max_of_isApproxJump {f : ℝⁿ → ℝ} (hf : Measurable f)
    (hfi : IntegrableOn f Ω) {x : ℝⁿ} (hx : x ∈ (Ω : Set ℝⁿ)) {a b : ℝ} {ν : ℝⁿ →L[ℝ] ℝ}
    (h : IsApproxJump f x a b ν) : apLimsup f x = max a b ∧ apLiminf f x = min a b := by
  have hI := integrableNear_of_mem hfi hx
  exact ⟨h.apLimsup_eq_max hf hI, h.apLiminf_eq_min hf hI⟩

/-! ### Rectifiability -/

/-- **Countably `(n-1)`-rectifiable set** (`BV.IsCountablyRectifiable`): `S` is covered by
countably many Lipschitz images of hyperplanes `V i` of `ℝⁿ` (linear subspaces of dimension
`n - 1`). -/
theorem isCountablyRectifiable_iff (S : Set ℝⁿ) :
    IsCountablyRectifiable S ↔ ∃ (V : ℕ → Submodule ℝ ℝⁿ) (F : ∀ i, V i → ℝⁿ) (L : ℕ → ℝ≥0),
      (∀ i, finrank ℝ (V i) + 1 = n) ∧ (∀ i, LipschitzWith (L i) (F i)) ∧
        S ⊆ ⋃ i, range (F i) := by
  simp only [IsCountablyRectifiable, finrank_euclideanSpace_fin]

/-- **Countably `(n-1)`-rectifiable set**, equivalently: `S` is covered by countably many
Lipschitz images of `ℝ^{n-1}` (for `n ≥ 1`). -/
theorem isCountablyRectifiable_iff_lipschitz (hn : 1 ≤ n) (S : Set ℝⁿ) :
    IsCountablyRectifiable S ↔ ∃ F : ℕ → EuclideanSpace ℝ (Fin (n - 1)) → ℝⁿ,
      (∀ i, ∃ L, LipschitzWith L (F i)) ∧ S ⊆ ⋃ i, range (F i) :=
  BV.isCountablyRectifiable_iff_lipschitz (by rw [finrank_euclideanSpace_fin]; omega)

/-- **Purely `(n-1)`-unrectifiable set** (`BV.IsPurelyUnrectifiable (n - 1)`): `A` meets every
countably `(n-1)`-rectifiable set in a `𝓗^{n-1}`-null set. (The library defines
`IsPurelyUnrectifiable m` for every `m`, with the unnormalized `μH[m]`; it has the same null
sets.) -/
theorem isPurelyUnrectifiable_iff (A : Set ℝⁿ) :
    IsPurelyUnrectifiable (n - 1) A ↔
      ∀ S, IsCountablyRectifiable S → (𝓗[n - 1] : Measure ℝⁿ) (A ∩ S) = 0 := by
  have hd : ((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  simp only [IsPurelyUnrectifiable, Euclidean.normalizedHausdorff_eq_zero_iff, hd]

/-- **Purely `(n-1)`-unrectifiable set**, equivalently: `𝓗^{n-1}(A ∩ F(ℝ^{n-1})) = 0` for every
Lipschitz map `F : ℝ^{n-1} → ℝⁿ` (for `n ≥ 1`). -/
theorem isPurelyUnrectifiable_iff_lipschitz (hn : 1 ≤ n) (A : Set ℝⁿ) :
    IsPurelyUnrectifiable (n - 1) A ↔
      ∀ (F : EuclideanSpace ℝ (Fin (n - 1)) → ℝⁿ) (L : ℝ≥0), LipschitzWith L F →
        (𝓗[n - 1] : Measure ℝⁿ) (A ∩ range F) = 0 := by
  have hd : ((finrank ℝ ℝⁿ - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  rw [BV.isPurelyUnrectifiable_iff_lipschitz (by rw [finrank_euclideanSpace_fin]; omega)]
  simp only [Euclidean.normalizedHausdorff_eq_zero_iff, hd]

/-- **Orthogonal projection onto `v^⊥`** (`BV.projOrth v`): `x ↦ x - (⟪v, x⟫ / ‖v‖²) v`; it is
Mathlib's orthogonal projection onto `(ℝ v)^⊥` (the identity for `v = 0`). -/
theorem projOrth_eq (v : ℝⁿ) :
    (∀ x, projOrth v x = x - (inner ℝ v x / ‖v‖ ^ 2) • v) ∧
      projOrth v = (ℝ ∙ v)ᗮ.starProjection := by
  refine ⟨projOrth_apply v, ContinuousLinearMap.ext fun x ↦ ?_⟩
  rw [projOrth_apply, Submodule.starProjection_orthogonal', sub_apply,
    one_apply_eq_self, Submodule.starProjection_singleton]
  rfl

/-! ### The reduced boundary -/

/-- **Reduced boundary** `∂*f` (`BV.reducedBoundary Ω f`): the points `x ∈ Ω` with
`|Df|(B_r(x)) > 0` for all `r > 0` such that the normalized averages `Df(B_r(x)) / |Df|(B_r(x))`
converge, as `r → 0+`, to a functional `ν` of norm `1`. Here `Df(B)` is the functional
`v ↦ D_v f(B)` (`lineDerivMeasure`), `|Df| = totalVariation Ω f`, both measures on the subtype `Ω`;
convergence of functionals is tested on every vector `v` (equivalent to convergence in norm, the
form of the library's definition). -/
theorem mem_reducedBoundary_iff (f : ℝⁿ → ℝ) (x : ℝⁿ) :
    x ∈ reducedBoundary Ω f ↔ x ∈ (Ω : Set ℝⁿ) ∧
      (∀ r > 0, 0 < BV.totalVariation Ω f (Subtype.val ⁻¹' ball x r)) ∧
      ∃ ν : ℝⁿ →L[ℝ] ℝ, ‖ν‖ = 1 ∧ ∀ v, Tendsto (fun r ↦ lineDerivMeasure Ω f v
        (Subtype.val ⁻¹' ball x r) / (BV.totalVariation Ω f (Subtype.val ⁻¹' ball x r)).toReal)
          (𝓝[>] 0) (𝓝 (ν v)) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun ν ↦
    and_congr_right fun _ ↦ ?_
  rw [ContinuousLinearMap.tendsto_iff_forall_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rfl

/-- **Generalized normal** `ν_f(x)` (`BV.reducedNormal Ω f x`): at `x ∈ ∂*f`, the limit of the
normalized averages `Df(B_r(x)) / |Df|(B_r(x))` (hence uniquely determined); it has norm `1`.
For `f = 1_A` it is the measure-theoretic *inner* normal of `A`: the blow-ups of `A` at `x`
converge to the half space `{ν_f(x) > 0}`. Outside `∂*f` it is `0` (a junk value). -/
theorem reducedNormal_spec (f : ℝⁿ → ℝ) (x : ℝⁿ) :
    (x ∈ reducedBoundary Ω f → ‖reducedNormal Ω f x‖ = 1 ∧ ∀ v, Tendsto (fun r ↦
      lineDerivMeasure Ω f v (Subtype.val ⁻¹' ball x r) /
        (BV.totalVariation Ω f (Subtype.val ⁻¹' ball x r)).toReal) (𝓝[>] 0)
          (𝓝 (reducedNormal Ω f x v))) ∧
      (x ∉ reducedBoundary Ω f → reducedNormal Ω f x = 0) := by
  refine ⟨fun hx ↦ ⟨norm_reducedNormal hx, fun v ↦ ?_⟩, fun hx ↦ dite_eq_right hx⟩
  have h := ContinuousLinearMap.tendsto_iff_forall_apply.1 (tendsto_reducedNormal hx) v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] at h
  exact h

/-- **Blow-up of a set**: `BV.blowupSet A x r = (A - x)/r = {y | x + r y ∈ A}`. -/
theorem blowupSet_eq (A : Set ℝⁿ) (x : ℝⁿ) {r : ℝ} (hr : r ≠ 0) :
    blowupSet A x r = {y | x + r • y ∈ A} ∧ blowupSet A x r = (fun a ↦ r⁻¹ • (a - x)) '' A := by
  refine ⟨rfl, Set.ext fun y ↦ ⟨fun hy ↦ ⟨_, hy, ?_⟩, ?_⟩⟩
  · simp [smul_smul, inv_mul_cancel₀ hr]
  · rintro ⟨a, ha, rfl⟩
    simpa [blowupSet, smul_smul, mul_inv_cancel₀ hr] using ha

end Showcase.Glossary
