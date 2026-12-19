/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# The isodiametric inequality

`μ F ≤ μ (ball 0 1) * (diam F / 2)ⁿ` for every set `F` in an `n`-dimensional Euclidean space and
every Haar measure `μ`, proved by Steiner symmetrization along the coordinate directions; and the
consequence `c_n μ ≤ μH[n]`.

## Main declarations

* `Isodiametric.steiner`: Steiner symmetrization along a coordinate direction.
* `Isodiametric.isodiametric`: `μ F ≤ μ (ball 0 1) * (diam F / 2)ⁿ`.
* `Isodiametric.smul_le_hausdorffMeasure`: `2ⁿ / μ(B₁) · μ ≤ μH[n]`.
-/

open MeasureTheory Set Metric Filter Function
open scoped ENNReal NNReal Topology

noncomputable section

namespace BV

namespace Isodiametric

/-! ### A one-dimensional lemma -/

theorem volume_add_le {I J : Set ℝ} (hI : I.Nonempty) (hJ : J.Nonempty) {d : ℝ}
    (h : ∀ t ∈ I, ∀ t' ∈ J, |t - t'| ≤ d) :
    volume I + volume J ≤ ENNReal.ofReal (2 * d) := by
  obtain ⟨t₀, ht₀⟩ := hI
  obtain ⟨t₀', ht₀'⟩ := hJ
  have hIa : BddAbove I := ⟨t₀' + d, fun t ht ↦ by have := (abs_le.1 (h t ht _ ht₀')).2; linarith⟩
  have hIb : BddBelow I := ⟨t₀' - d, fun t ht ↦ by have := (abs_le.1 (h t ht _ ht₀')).1; linarith⟩
  have hJa : BddAbove J := ⟨t₀ + d, fun t ht ↦ by have := (abs_le.1 (h _ ht₀ t ht)).1; linarith⟩
  have hJb : BddBelow J := ⟨t₀ - d, fun t ht ↦ by have := (abs_le.1 (h _ ht₀ t ht)).2; linarith⟩
  have hIne : I.Nonempty := ⟨t₀, ht₀⟩
  have hJne : J.Nonempty := ⟨t₀', ht₀'⟩
  have h1 : sSup I - sInf J ≤ d := by
    have : sSup I ≤ sInf J + d := by
      refine csSup_le hIne fun t ht ↦ ?_
      have : t - d ≤ sInf J := le_csInf hJne fun t' ht' ↦ by
        have := (abs_le.1 (h t ht t' ht')).2; linarith
      linarith
    linarith
  have h2 : sSup J - sInf I ≤ d := by
    have : sSup J ≤ sInf I + d := by
      refine csSup_le hJne fun t ht ↦ ?_
      have : t - d ≤ sInf I := le_csInf hIne fun t' ht' ↦ by
        have := (abs_le.1 (h t' ht' t ht)).1; linarith
      linarith
    linarith
  have hsub : ∀ {K : Set ℝ}, K.Nonempty → BddAbove K → BddBelow K →
      volume K ≤ ENNReal.ofReal (sSup K - sInf K) := fun {K} hK ha hb ↦ by
    calc volume K ≤ volume (Icc (sInf K) (sSup K)) :=
          measure_mono fun t ht ↦ ⟨csInf_le hb ht, le_csSup ha ht⟩
      _ = ENNReal.ofReal (sSup K - sInf K) := Real.volume_Icc
  have hn1 : 0 ≤ sSup I - sInf I := sub_nonneg.2 ((csInf_le hIb ht₀).trans (le_csSup hIa ht₀))
  have hn2 : 0 ≤ sSup J - sInf J := sub_nonneg.2 ((csInf_le hJb ht₀').trans (le_csSup hJa ht₀'))
  calc volume I + volume J ≤ ENNReal.ofReal (sSup I - sInf I) + ENNReal.ofReal (sSup J - sInf J) :=
        add_le_add (hsub hIne hIa hIb) (hsub hJne hJa hJb)
    _ = ENNReal.ofReal ((sSup I - sInf I) + (sSup J - sInf J)) := (ENNReal.ofReal_add hn1 hn2).symm
    _ ≤ ENNReal.ofReal (2 * d) := ENNReal.ofReal_le_ofReal (by linarith)

theorem volume_setOf_ofReal_two_abs_lt (c : ℝ≥0∞) :
    volume {t : ℝ | ENNReal.ofReal (2 * |t|) < c} = c := by
  rcases eq_or_ne c ∞ with rfl | hc
  · have : {t : ℝ | ENNReal.ofReal (2 * |t|) < ∞} = univ := by
      ext t; exact ⟨fun _ ↦ trivial, fun _ ↦ ENNReal.ofReal_lt_top⟩
    rw [this]; simp
  · obtain ⟨c', hc'0, rfl⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ c = ENNReal.ofReal c' :=
      ⟨c.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hc).symm⟩
    have : {t : ℝ | ENNReal.ofReal (2 * |t|) < ENNReal.ofReal c'} = Ioo (-(c' / 2)) (c' / 2) := by
      ext t
      rw [mem_Ioo]
      change ENNReal.ofReal (2 * |t|) < ENNReal.ofReal c' ↔ _
      rw [ENNReal.ofReal_lt_ofReal_iff', ← abs_lt]
      constructor
      · rintro ⟨h1, -⟩; linarith
      · intro h1; refine ⟨by linarith, by have := abs_nonneg t; linarith⟩
    rw [this, Real.volume_Ioo]
    congr 1; ring

/-! ### Steiner symmetrization along a coordinate direction -/

section Steiner

variable {n : ℕ}

/-- The fibre of `A` through `x` in direction `i`. -/
def fibre (A : Set (Fin n → ℝ)) (i : Fin n) (x : Fin n → ℝ) : Set ℝ :=
  {t | update x i t ∈ A}

/-- Steiner symmetrization of `A` along the `i`-th coordinate. -/
def steiner (i : Fin n) (A : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ENNReal.ofReal (2 * |x i|) < volume (fibre A i x)}

/-- `A` has (squared Euclidean) diameter at most `D`. -/
def DiamLE (D : ℝ) (A : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∑ j, (x j - y j) ^ 2 ≤ D ^ 2

theorem sum_update_sub_update (x y : Fin n → ℝ) (i : Fin n) (t t' : ℝ) :
    ∑ j, (update x i t j - update y i t' j) ^ 2 =
      (t - t') ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j - y j) ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have : j ≠ i := Finset.ne_of_mem_erase hj
    simp [update_of_ne this]

theorem DiamLE.steiner {D : ℝ} {A : Set (Fin n → ℝ)} (hA : DiamLE D A) (i : Fin n) :
    DiamLE D (steiner i A) := by
  intro x hx y hy
  set I := fibre A i x with hI
  set J := fibre A i y with hJ
  have hIne : I.Nonempty := nonempty_of_measure_ne_zero (pos_of_gt hx).ne'
  have hJne : J.Nonempty := nonempty_of_measure_ne_zero (pos_of_gt hy).ne'
  set R := ∑ j ∈ Finset.univ.erase i, (x j - y j) ^ 2 with hR
  have hIJ : ∀ t ∈ I, ∀ t' ∈ J, (t - t') ^ 2 ≤ D ^ 2 - R := by
    intro t ht t' ht'
    have := hA _ ht _ ht'
    rw [sum_update_sub_update] at this
    linarith
  obtain ⟨t₀, ht₀⟩ := hIne
  obtain ⟨t₀', ht₀'⟩ := hJne
  have hΔ : 0 ≤ D ^ 2 - R := (sq_nonneg _).trans (hIJ t₀ ht₀ t₀' ht₀')
  have hd : ∀ t ∈ I, ∀ t' ∈ J, |t - t'| ≤ Real.sqrt (D ^ 2 - R) := fun t ht t' ht' ↦
    Real.abs_le_sqrt (hIJ t ht t' ht')
  have h1 := volume_add_le ⟨t₀, ht₀⟩ ⟨t₀', ht₀'⟩ hd
  have h2 : ENNReal.ofReal (2 * |x i|) + ENNReal.ofReal (2 * |y i|) <
      ENNReal.ofReal (2 * Real.sqrt (D ^ 2 - R)) :=
    lt_of_lt_of_le (ENNReal.add_lt_add hx hy) h1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff'] at h2
  have h3 : |x i - y i| ≤ Real.sqrt (D ^ 2 - R) := by
    have := abs_sub (x i) (y i)
    linarith [h2.1]
  have h4 : (x i - y i) ^ 2 ≤ D ^ 2 - R := by
    have := Real.sq_sqrt hΔ
    nlinarith [sq_abs (x i - y i), abs_nonneg (x i - y i), Real.sqrt_nonneg (D ^ 2 - R)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  linarith

end Steiner

/-! ### Measure preservation -/

section Measure

variable {m : ℕ}

/-- Splitting off the `i`-th coordinate. -/
def eqv (i : Fin (m + 1)) : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i

theorem eqv_apply (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    eqv i x = (x i, fun j ↦ x (i.succAbove j)) := rfl

theorem eqv_symm_apply (i : Fin (m + 1)) (t : ℝ) (r : Fin m → ℝ) :
    (eqv i).symm (t, r) = i.insertNth t r := rfl

theorem insertNth_eq_update (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) (t : ℝ) :
    i.insertNth t (fun j ↦ x (i.succAbove j)) = update x i t := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp
  · simp [Fin.succAbove_ne]

theorem fibre_eq (A : Set (Fin (m + 1) → ℝ)) (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    fibre A i x = (fun t ↦ (t, (eqv i x).2)) ⁻¹' ((eqv i).symm ⁻¹' A) := by
  ext t
  change update x i t ∈ A ↔ (eqv i).symm (t, (eqv i x).2) ∈ A
  rw [eqv_symm_apply, eqv_apply, insertNth_eq_update]

/-- Symmetrization of a subset of `ℝ × R`. -/
def symProd {R : Type*} [MeasurableSpace R] (B : Set (ℝ × R)) : Set (ℝ × R) :=
  {p | ENNReal.ofReal (2 * |p.1|) < volume ((fun t ↦ (t, p.2)) ⁻¹' B)}

theorem steiner_eq (A : Set (Fin (m + 1) → ℝ)) (i : Fin (m + 1)) :
    steiner i A = eqv i ⁻¹' symProd ((eqv i).symm ⁻¹' A) := by
  ext x
  change ENNReal.ofReal (2 * |x i|) < volume (fibre A i x) ↔
    ENNReal.ofReal (2 * |(eqv i x).1|) <
      volume ((fun t ↦ (t, (eqv i x).2)) ⁻¹' ((eqv i).symm ⁻¹' A))
  rw [fibre_eq]; rfl

theorem measurableSet_symProd {R : Type*} [MeasureSpace R] [SFinite (volume : Measure R)]
    {B : Set (ℝ × R)} (hB : MeasurableSet B) : MeasurableSet (symProd B) :=
  measurableSet_lt (by fun_prop) ((measurable_measure_prodMk_right hB).comp measurable_snd)

theorem volume_symProd {R : Type*} [MeasureSpace R] [SFinite (volume : Measure R)]
    {B : Set (ℝ × R)} (hB : MeasurableSet B) : volume (symProd B) = volume B := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_symProd hB),
    Measure.prod_apply_symm hB]
  refine lintegral_congr fun r ↦ ?_
  exact volume_setOf_ofReal_two_abs_lt (volume ((fun t ↦ (t, r)) ⁻¹' B))

theorem measurableSet_steiner (i : Fin (m + 1)) {A : Set (Fin (m + 1) → ℝ)}
    (hA : MeasurableSet A) : MeasurableSet (steiner i A) := by
  rw [steiner_eq]
  exact (eqv i).measurable (measurableSet_symProd ((eqv i).symm.measurable hA))

theorem volume_steiner (i : Fin (m + 1)) {A : Set (Fin (m + 1) → ℝ)}
    (hA : MeasurableSet A) : volume (steiner i A) = volume A := by
  have he : MeasurePreserving (eqv i) volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  rw [steiner_eq, he.measure_preimage_equiv, volume_symProd ((eqv i).symm.measurable hA),
    he.symm.measure_preimage_equiv]

end Measure

/-! ### Symmetries -/

section Symmetry

variable {n : ℕ}

/-- `A` is invariant under the reflection of the `j`-th coordinate. -/
def RefSymm (j : Fin n) (A : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ A, update x j (-x j) ∈ A

theorem RefSymm.iff {j : Fin n} {A : Set (Fin n → ℝ)} (h : RefSymm j A) (x : Fin n → ℝ) :
    update x j (-x j) ∈ A ↔ x ∈ A := by
  refine ⟨fun hx ↦ ?_, h x⟩
  have := h _ hx
  simpa using this

theorem refSymm_steiner_self (i : Fin n) (A : Set (Fin n → ℝ)) : RefSymm i (steiner i A) := by
  intro x hx
  change ENNReal.ofReal (2 * |update x i (-x i) i|) < volume (fibre A i (update x i (-x i)))
  have : fibre A i (update x i (-x i)) = fibre A i x := by
    ext t; simp [fibre]
  rw [this, update_self, abs_neg]; exact hx

theorem refSymm_steiner_of_ne {i j : Fin n} (hij : j ≠ i) {A : Set (Fin n → ℝ)}
    (hA : RefSymm j A) : RefSymm j (steiner i A) := by
  intro x hx
  change ENNReal.ofReal (2 * |update x j (-x j) i|) < volume (fibre A i (update x j (-x j)))
  have h1 : fibre A i (update x j (-x j)) = fibre A i x := by
    ext t
    change update (update x j (-x j)) i t ∈ A ↔ update x i t ∈ A
    rw [update_comm hij]
    have := hA.iff (update x i t)
    rw [update_of_ne hij] at this
    exact this
  rw [h1, update_of_ne hij.symm]; exact hx

theorem exists_symmetrized {m : ℕ} {D : ℝ} {A : Set (Fin (m + 1) → ℝ)} (hA : MeasurableSet A)
    (hD : DiamLE D A) : ∀ k : ℕ, k ≤ m + 1 → ∃ B : Set (Fin (m + 1) → ℝ), MeasurableSet B ∧
      volume B = volume A ∧ DiamLE D B ∧ ∀ j : Fin (m + 1), (j : ℕ) < k → RefSymm j B := by
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨A, hA, rfl, hD, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨B, hB, hvol, hdiam, hsymm⟩ := ih (Nat.le_of_succ_le hk)
    set i : Fin (m + 1) := ⟨k, Nat.lt_of_succ_le hk⟩ with hi
    refine ⟨steiner i B, measurableSet_steiner i hB, (volume_steiner i hB).trans hvol,
      hdiam.steiner i, fun j hj ↦ ?_⟩
    by_cases hji : j = i
    · rw [hji]; exact refSymm_steiner_self i B
    · refine refSymm_steiner_of_ne hji (hsymm j ?_)
      have : (j : ℕ) ≠ k := fun h ↦ hji (Fin.ext h)
      omega

theorem neg_mem_of_refSymm {n : ℕ} {B : Set (Fin n → ℝ)} (h : ∀ j, RefSymm j B) {x : Fin n → ℝ}
    (hx : x ∈ B) : -x ∈ B := by
  have key : ∀ s : Finset (Fin n), (fun j ↦ if j ∈ s then -x j else x j) ∈ B := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | insert a s ha ih =>
      have := h a _ ih
      convert this using 1
      funext j
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [hja]
  have := key Finset.univ
  simpa [Pi.neg_def] using this

/-- **Core of the isodiametric inequality** in `Fin n → ℝ`. -/
theorem volume_le_of_diamLE {n : ℕ} {D : ℝ} {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hD : DiamLE D A) :
    volume A ≤ volume {x : Fin n → ℝ | ∑ j, x j ^ 2 ≤ (D / 2) ^ 2} := by
  cases n with
  | zero =>
    refine measure_mono fun x _ ↦ ?_
    simp [sq_nonneg]
  | succ m =>
    obtain ⟨B, hB, hvol, hdiam, hsymm⟩ := exists_symmetrized hA hD (m + 1) le_rfl
    rw [← hvol]
    refine measure_mono fun x hx ↦ ?_
    have hneg := neg_mem_of_refSymm (fun j ↦ hsymm j j.2) hx
    have := hdiam x hx _ hneg
    change ∑ j, x j ^ 2 ≤ (D / 2) ^ 2
    have e : ∑ j, (x j - (-x) j) ^ 2 = 4 * ∑ j, x j ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp; ring
    rw [e] at this
    nlinarith

end Symmetry

/-! ### Transfer to a general inner product space -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Coordinates with respect to an orthonormal basis, as a measurable equivalence. -/
def coordEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : E ≃ᵐ (Fin (Module.finrank ℝ E) → ℝ) :=
  (stdOrthonormalBasis ℝ E).measurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)).symm

theorem coordEquiv_apply (x : E) (j : Fin (Module.finrank ℝ E)) :
    coordEquiv E x j = (stdOrthonormalBasis ℝ E).repr x j := rfl

theorem measurePreserving_coordEquiv : MeasurePreserving (coordEquiv E) volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (Module.finrank ℝ E))).comp
    (stdOrthonormalBasis ℝ E).measurePreserving_measurableEquiv

theorem sum_sq_coordEquiv (x : E) : ∑ j, coordEquiv E x j ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [coordEquiv_apply]
  rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map]

theorem volume_le_of_dist_le (F : Set E) {D : ℝ} (hD0 : 0 ≤ D)
    (hF : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ D) :
    volume F ≤ ENNReal.ofReal ((D / 2) ^ Module.finrank ℝ E) * volume (ball (0 : E) 1) := by
  set n := Module.finrank ℝ E with hn
  have hcl : ∀ x ∈ closure F, ∀ y ∈ closure F, dist x y ≤ D := by
    have hsub : F ×ˢ F ⊆ {p : E × E | dist p.1 p.2 ≤ D} := fun p hp ↦ hF _ hp.1 _ hp.2
    have hclosed : IsClosed {p : E × E | dist p.1 p.2 ≤ D} :=
      isClosed_le (continuous_fst.dist continuous_snd) continuous_const
    have := closure_minimal hsub hclosed
    rw [closure_prod_eq] at this
    exact fun x hx y hy ↦ this (mk_mem_prod hx hy)
  set Ψ := coordEquiv E with hΨ
  have hΨm : MeasurePreserving Ψ volume volume := measurePreserving_coordEquiv
  set A : Set (Fin n → ℝ) := Ψ.symm ⁻¹' closure F with hA
  have hAm : MeasurableSet A := Ψ.symm.measurable isClosed_closure.measurableSet
  have hDA : DiamLE D A := by
    intro a ha b hb
    have h1 : ∑ j, (a j - b j) ^ 2 = ‖Ψ.symm a - Ψ.symm b‖ ^ 2 := by
      rw [← sum_sq_coordEquiv]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : Ψ (Ψ.symm a - Ψ.symm b) j = a j - b j := by
        have e : ∀ u v : E, Ψ (u - v) j = Ψ u j - Ψ v j := fun u v ↦ by
          simp [hΨ, coordEquiv_apply]
        rw [e, Ψ.apply_symm_apply, Ψ.apply_symm_apply]
      rw [this]
    rw [h1, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hcl _ ha _ hb) 2
  have h2 := volume_le_of_diamLE hAm hDA
  have h3 : volume A = volume (closure F) := hΨm.symm.measure_preimage_equiv _
  have h4 : volume {x : Fin n → ℝ | ∑ j, x j ^ 2 ≤ (D / 2) ^ 2} =
      ENNReal.ofReal ((D / 2) ^ n) * volume (ball (0 : E) 1) := by
    have : Ψ ⁻¹' {x : Fin n → ℝ | ∑ j, x j ^ 2 ≤ (D / 2) ^ 2} = closedBall (0 : E) (D / 2) := by
      ext x
      simp only [mem_preimage, mem_closedBall, dist_zero_right]
      change ∑ j, coordEquiv E x j ^ 2 ≤ (D / 2) ^ 2 ↔ ‖x‖ ≤ D / 2
      rw [sum_sq_coordEquiv]
      exact sq_le_sq₀ (norm_nonneg x) (by positivity)
    rw [← hΨm.measure_preimage_equiv, this]
    exact Measure.addHaar_closedBall _ _ (by positivity)
  calc volume F ≤ volume (closure F) := measure_mono subset_closure
    _ = volume A := h3.symm
    _ ≤ _ := h2.trans_eq h4

/-- The isodiametric inequality for the canonical volume. -/
theorem volume_le_ediam (F : Set E) :
    volume F ≤ volume (ball (0 : E) 1) * (ediam F / 2) ^ Module.finrank ℝ E := by
  set n := Module.finrank ℝ E with hn
  by_cases htop : ediam F = ⊤
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hsub : Subsingleton E := Module.finrank_zero_iff.1 h0
      have : ball (0 : E) 1 = univ := by
        ext x; simp [Subsingleton.elim x 0]
      rw [h0, pow_zero, mul_one, this]
      exact measure_mono (subset_univ _)
    · have hnt : Nontrivial E := Module.finrank_pos_iff.1 hpos
      have hpos' : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
      rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top, ENNReal.top_pow hpos.ne',
        ENNReal.mul_top hpos']
      exact le_top
  · set D := (ediam F).toReal with hD
    have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
    have hdist : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ D := fun x hx y hy ↦ by
      rw [dist_edist]
      exact ENNReal.toReal_mono htop (edist_le_ediam_of_mem hx hy)
    have h := volume_le_of_dist_le F hD0 hdist
    have e : (ediam F / 2) ^ n = ENNReal.ofReal ((D / 2) ^ n) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num), hD,
        ENNReal.ofReal_toReal htop]
      simp
    rw [e, mul_comm]; exact h

/-- **The isodiametric inequality**, for an arbitrary Haar measure. -/
theorem isodiametric (μ : Measure E) [μ.IsAddHaarMeasure] (F : Set E) :
    μ F ≤ μ (ball (0 : E) 1) * (ediam F / 2) ^ Module.finrank ℝ E := by
  have h := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure E)
  set c := μ.addHaarScalarFactor volume
  rw [h]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc (c : ℝ≥0∞) * volume F ≤ (c : ℝ≥0∞) * (volume (ball (0 : E) 1) *
        (ediam F / 2) ^ Module.finrank ℝ E) := by gcongr; exact volume_le_ediam F
    _ = _ := by ring

/-- Lower bound of the Hausdorff measure by a multiple of any Haar measure. -/
theorem smul_le_hausdorffMeasure (μ : Measure E) [μ.IsAddHaarMeasure] :
    ((2 : ℝ≥0∞) ^ Module.finrank ℝ E * (μ (ball (0 : E) 1))⁻¹) • μ ≤
      Measure.hausdorffMeasure (Module.finrank ℝ E) := by
  refine Measure.le_hausdorffMeasure _ _ ⊤ ENNReal.zero_lt_top fun s _ ↦ ?_
  have hb0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hbt : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  rw [smul_apply, smul_eq_mul, ENNReal.rpow_natCast]
  calc (2 : ℝ≥0∞) ^ Module.finrank ℝ E * (μ (ball (0 : E) 1))⁻¹ * μ s
      ≤ (2 : ℝ≥0∞) ^ Module.finrank ℝ E * (μ (ball (0 : E) 1))⁻¹ *
        (μ (ball (0 : E) 1) * (ediam s / 2) ^ Module.finrank ℝ E) := by
        gcongr; exact isodiametric μ s
    _ = (2 * (ediam s / 2)) ^ Module.finrank ℝ E := by
        rw [mul_pow]
        calc _ = (2 : ℝ≥0∞) ^ Module.finrank ℝ E * ((μ (ball (0 : E) 1))⁻¹ * μ (ball (0 : E) 1)) *
              (ediam s / 2) ^ Module.finrank ℝ E := by ring
          _ = _ := by rw [ENNReal.inv_mul_cancel hb0 hbt, mul_one]
    _ = ediam s ^ Module.finrank ℝ E := by
        rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

end General

end Isodiametric

end BV
