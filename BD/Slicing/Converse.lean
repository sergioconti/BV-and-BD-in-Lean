/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BD.Basic.Semicontinuity
import BV.Slicing.Converse

/-!
# Characterization of `BD` by slices

`u ∈ L¹(Ω)` is in `BD(Ω)` if `∫ V(u^ξ_y, Ω^ξ_y) dy < ∞` for the `n(n+1)/2` directions `ξ` parallel
to `e_i + e_j`, `i ≤ j`, where `u^ξ_y (t) = ⟨u (Φ (y, t)), ξ⟩` (polarization).

## Main declarations

* `inner_mul_fderiv_single_add`: the polarization identity.
* `inBD_of_slices`: the characterization of `BD` by slices.
-/

open MeasureTheory Distribution TopologicalSpace Set Filter Topology BV Metric Module
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace BD

variable {n : ℕ} {Ω : Set (E n)} {u : E n → E n} {m : Measure (E n)} {σ : E n → Mat n}

/-! ### Characterization of `BD` by slices -/

section Converse

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [SFinite (volume : Measure W)]

/-- The pointwise polarization identity behind `inBD_of_slices`: with `G_{kl} = ⟨u, a⟩ ∂_a φ` for
`a = c (e_k + e_l)`,
`u_i ∂_j φ + u_j ∂_i φ = G_{ij}/c_{ij}² - G_{ii}/(4c_{ii}²) - G_{jj}/(4c_{jj}²)`. -/
theorem inner_mul_fderiv_single_add (w : E n) (φ : E n → ℝ) (x : E n) (c : ℝ) (i j : Fin n) :
    ⟪w, c • (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)⟫ *
        fderiv ℝ φ x (c • (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)) =
      c ^ 2 * ((w i + w j) * (pderiv i φ x + pderiv j φ x)) := by
  simp only [inner_smul_right, inner_add_right, EuclideanSpace.inner_single_right, map_smul,
    map_add, pderiv, smul_eq_mul, conj_trivial, one_mul]
  ring

/-- **Characterization of `BD` by slices**: `u ∈ L¹(Ω)` is in `BD(Ω)` if for every pair `i, j` (also
`i = j`) there is a measure preserving `Φ` with direction `ξ = Φ (0, 1)` parallel to `e_i + e_j`
such that `∫ V(u^ξ_y, Ω^ξ_y) dy < ∞`. The converse is `InBD.lintegral_variation_slice_le`. -/
theorem inBD_of_slices (hΩ : IsOpen Ω) (hu : IntegrableOn u Ω)
    (h : ∀ i j : Fin n, ∃ Φ : (W × ℝ) ≃L[ℝ] E n,
      MeasurePreserving Φ (volume : Measure (W × ℝ)) volume ∧
      (∃ c : ℝ, c ≠ 0 ∧
        sliceDir Φ = c • (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)) ∧
      ∫⁻ y, variation (sliceOpens Φ ⟨Ω, hΩ⟩ y) (slice Φ (fun x ↦ ⟪u x, sliceDir Φ⟫) y) < ⊤) :
    InBD Ω u := by
  choose Φ hΦ hcd hV using h
  choose c hc0 hdir using hcd
  set V : Fin n → Fin n → ℝ := fun i j ↦ (∫⁻ y, variation (sliceOpens (Φ i j) ⟨Ω, hΩ⟩ y)
    (slice (Φ i j) (fun x ↦ ⟪u x, sliceDir (Φ i j)⟫) y)).toReal
  set S : ℝ := ∑ k, ∑ l, V k l / c k l ^ 2
  have hS : ∀ k l, V k l / c k l ^ 2 ≤ S := fun k l ↦
    (Finset.single_le_sum (f := fun l ↦ V k l / c k l ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun k ↦ ∑ l, V k l / c k l ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ k))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  set G : Fin n → Fin n → (E n → ℝ) → E n → ℝ := fun k l φ x ↦
    c k l ^ 2 * ((u x k + u x l) * (pderiv k φ x + pderiv l φ x))
  -- the slices bound the directional pairings
  have hF : ∀ k l (ψ : 𝓓(⟨Ω, hΩ⟩, ℝ)) (r : ℝ), (∀ x, |ψ x| ≤ r) →
      Integrable (G k l ψ) ∧ |∫ x, G k l ψ x| ≤ r * V k l := by
    intro k l ψ r hψ
    have e : ∀ x, ⟪u x, sliceDir (Φ k l)⟫ * lineDeriv ℝ ψ x (sliceDir (Φ k l)) = G k l ψ x :=
      fun x ↦ by
        rw [((ψ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, hdir,
          inner_mul_fderiv_single_add]
    have hui : IntegrableOn (fun x ↦ ⟪u x, sliceDir (Φ k l)⟫) Ω := hu.inner_const _
    have hi := integrable_mul_lineDeriv (Ω := ⟨Ω, hΩ⟩) hui ψ (sliceDir (Φ k l))
    have hb := abs_integral_mul_lineDeriv_le_of_slices (Ω := ⟨Ω, hΩ⟩) (hΦ k l) hui (hV k l) ψ hψ
    simp only [e] at hi hb
    exact ⟨hi, hb⟩
  obtain ⟨m, σ, hσ, hm⟩ := exists_isStrain_of_le hΩ hu.locallyIntegrableOn hS0
    fun φ hφ hs hsupp r hr hφr i j ↦ by
      set ψ : 𝓓(⟨Ω, hΩ⟩, ℝ) := ⟨φ, hφ, hs, hsupp⟩
      obtain ⟨i1, b1⟩ := hF i j ψ r hφr
      obtain ⟨i2, b2⟩ := hF i i ψ r hφr
      obtain ⟨i3, b3⟩ := hF j j ψ r hφr
      have c1 : 0 < c i j ^ 2 := pow_pos (abs_pos.2 (hc0 i j)) 2 |>.trans_eq (sq_abs _)
      have c2 : 0 < c i i ^ 2 := pow_pos (abs_pos.2 (hc0 i i)) 2 |>.trans_eq (sq_abs _)
      have c3 : 0 < c j j ^ 2 := pow_pos (abs_pos.2 (hc0 j j)) 2 |>.trans_eq (sq_abs _)
      have e : strainPairing u φ i j = -((∫ x, G i j ψ x) / c i j ^ 2 / 2 -
          (∫ x, G i i ψ x) / c i i ^ 2 / 8 - (∫ x, G j j ψ x) / c j j ^ 2 / 8) := by
        have hpt : (fun x ↦ (u x i * pderiv j φ x + u x j * pderiv i φ x) / 2) = fun x ↦
            G i j ψ x / c i j ^ 2 / 2 - G i i ψ x / c i i ^ 2 / 8 - G j j ψ x / c j j ^ 2 / 8 := by
          funext x
          have hψφ : (⇑ψ : E n → ℝ) = φ := rfl
          have := hc0 i j
          have := hc0 i i
          have := hc0 j j
          simp only [G, hψφ]
          field_simp
          ring
        have j1 : Integrable fun x ↦ G i j ψ x / c i j ^ 2 / 2 :=
          (i1.div_const (c i j ^ 2)).div_const 2
        have j2 : Integrable fun x ↦ G i i ψ x / c i i ^ 2 / 8 :=
          (i2.div_const (c i i ^ 2)).div_const 8
        have j3 : Integrable fun x ↦ G j j ψ x / c j j ^ 2 / 8 :=
          (i3.div_const (c j j ^ 2)).div_const 8
        have j12 : Integrable fun x ↦ G i j ψ x / c i j ^ 2 / 2 - G i i ψ x / c i i ^ 2 / 8 :=
          j1.sub j2
        have e1 := integral_sub j12 j3
        have e2 := integral_sub j1 j2
        rw [strainPairing, hpt, e1, e2, integral_div, integral_div, integral_div, integral_div,
          integral_div, integral_div]
      have hp : ∀ k l, |(∫ x, G k l ψ x) / c k l ^ 2| ≤ r * V k l / c k l ^ 2 → 
          |(∫ x, G k l ψ x) / c k l ^ 2| ≤ r * S := fun k l h ↦
        h.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hS k l) hr)
      have q1 := hp i j (by rw [abs_div, abs_of_pos c1]; exact div_le_div_of_nonneg_right b1 c1.le)
      have q2 := hp i i (by rw [abs_div, abs_of_pos c2]; exact div_le_div_of_nonneg_right b2 c2.le)
      have q3 := hp j j (by rw [abs_div, abs_of_pos c3]; exact div_le_div_of_nonneg_right b3 c3.le)
      rw [e]
      have := mul_nonneg hr hS0
      linarith [(abs_le.1 q1).1, (abs_le.1 q2).2, (abs_le.1 q3).2]
  exact ⟨hu, ⟨m, σ, hσ⟩, by rw [strainMeasure_eq hΩ hσ]; exact hm⟩

end Converse

end BD
