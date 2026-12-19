/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.DeGiorgi.PerimeterDensity

/-!
# Density of the perimeter measure on the reduced boundary

`r^{1-n}|D1_A|(B_r(x)) → Θ(ν_x)` where `Θ = halfSpaceDensity` depends only on the normal.

## Main declarations

* `tendsto_varMeasure_ball_div`: the limit above, and `Θ(ν_x) > 0`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal
open TestFunction

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem exists_cutoff_le_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : E → ℝ, IsCutoff χ ∧ (∀ y, χ y ≤ 1) ∧ ∀ y, y ∉ ball (0 : E) (1 + δ) → χ y = 0 := by
  let b : ContDiffBump (0 : E) := ⟨1, 1 + δ, one_pos, by linarith⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport, b.nonneg', fun y hy ↦ ?_⟩, fun y ↦ b.le_one,
    fun y hy ↦ b.zero_of_le_dist ?_⟩
  · exact le_of_eq (b.one_of_mem_closedBall (ball_subset_closedBall hy)).symm
  · simpa [mem_ball, not_lt] using hy

section Density

variable {A : Set E} {x : E} {p : ℝ≥0} {e : E}

theorem halfSpacePairing_mono (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    (he : reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x e = 1) {ψ ψ' : E → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ') (hψc' : HasCompactSupport ψ')
    (h : ∀ y, ψ y ≤ ψ' y) :
    halfSpacePairing (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) e ψ ≤
      halfSpacePairing (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) e ψ' := by
  refine le_of_tendsto_of_tendsto (blowupPairing_tendsto_halfSpace hA hf hx hp he hψ hψc)
    (blowupPairing_tendsto_halfSpace hA hf hx hp he hψ' hψc') ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact blowupPairing_mono hf x hψ.continuous hψc hψ'.continuous hψc' h hr

theorem halfSpacePairing_scale (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    (he : reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x e = 1) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) {s : ℝ} (hs : 0 < s) :
    halfSpacePairing (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) e (fun y ↦ ψ (s⁻¹ • y)) =
      s ^ (Module.finrank ℝ E - 1) *
        halfSpacePairing (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) e ψ := by
  have hψs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E ↦ ψ (s⁻¹ • y)) :=
    hψ.comp (contDiff_const.smul contDiff_id)
  have hψsc : HasCompactSupport (fun y : E ↦ ψ (s⁻¹ • y)) :=
    hψc.comp_homeomorph (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne'))
  have h1 := blowupPairing_tendsto_halfSpace hA hf hx hp he hψs hψsc
  have h2 : Tendsto (fun r : ℝ ↦ r * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const s).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hs
  have h3 := ((blowupPairing_tendsto_halfSpace hA hf hx hp he hψ hψc).comp h2).const_mul
    (s ^ (Module.finrank ℝ E - 1))
  refine tendsto_nhds_unique h1 (h3.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (blowupPairing_scale _ x ψ hr hs).symm

end Density

theorem tendsto_varMeasure_ball_div {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {x : E}
    (hx : x ∈ reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ)))
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {e : E}
    (he : reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x e = 1) :
    0 < halfSpaceDensity (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) e ∧
    Tendsto (fun r : ℝ ↦ (r ^ (Module.finrank ℝ E - 1))⁻¹ *
        (varMeasure Ω (A.indicator fun _ ↦ (1 : ℝ)) (ball x r)).toReal) (𝓝[>] 0)
      (𝓝 (halfSpaceDensity (reducedNormal Ω (A.indicator fun _ ↦ (1 : ℝ)) x) e)) := by
  have : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set f := A.indicator fun _ ↦ (1 : ℝ) with hfdef
  set ν := reducedNormal Ω f x with hν
  set Θ := halfSpaceDensity ν e with hΘ
  set n := Module.finrank ℝ E with hn
  obtain ⟨c', hc', hlow⟩ := blowupPairing_lower hA hf hx hp
  obtain ⟨χ₁, hχ₁, -, -⟩ := exists_cutoff_le_one (E := E) one_pos
  have : Nonempty {ψ : E → ℝ // IsCutoff ψ} := ⟨⟨χ₁, hχ₁⟩⟩
  -- lower bound for `Λ` on cutoffs
  have hΛ : ∀ ψ : {ψ : E → ℝ // IsCutoff ψ}, c' ≤ halfSpacePairing ν e ψ.1 := by
    rintro ⟨ψ, hψ, hψc, hψ0, hψ1⟩
    have := hlow 1 one_pos ψ hψ0 hψ1 hψ.continuous hψc
    refine ge_of_tendsto (blowupPairing_tendsto_halfSpace hA hf hx hp he hψ hψc) ?_
    filter_upwards [this] with r hr
    simpa using hr
  have hbdd : BddBelow (Set.range fun ψ : {ψ : E → ℝ // IsCutoff ψ} ↦ halfSpacePairing ν e ψ.1) :=
    ⟨c', by rintro _ ⟨ψ, rfl⟩; exact hΛ ψ⟩
  have hΘpos : c' ≤ Θ := le_ciInf hΛ
  have hΘle : ∀ ψ, IsCutoff ψ → Θ ≤ halfSpacePairing ν e ψ := fun ψ hψ ↦
    ciInf_le hbdd ⟨ψ, hψ⟩
  refine ⟨lt_of_lt_of_le hc' hΘpos, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  -- upper bound
  have hup :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (r ^ (n - 1))⁻¹ * (varMeasure Ω f (ball x r)).toReal < Θ + ε := by
    obtain ⟨⟨ψ, hψ⟩, hlt⟩ := exists_lt_of_ciInf_lt (show Θ < Θ + ε / 2 by linarith)
    have hlim := blowupPairing_tendsto_halfSpace hA hf hx hp he hψ.1 hψ.2.1
    have hev := hlim.eventually
      (gt_mem_nhds (show halfSpacePairing ν e ψ < Θ + ε / 2 + ε / 2 from by
        simp only at hlt; linarith))
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
    have := varMeasure_div_le_blowupPairing hf x hψ.1.continuous hψ.2.1 hψ.2.2.1 hψ.2.2.2 hr0
    linarith
  -- lower bound
  have hlowb :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), Θ - ε < (r ^ (n - 1))⁻¹ * (varMeasure Ω f (ball x r)).toReal := by
    have hcont : Tendsto (fun δ : ℝ ↦ ((1 + δ)⁻¹) ^ (n - 1) * Θ) (𝓝 0) (𝓝 Θ) := by
      have : ContinuousAt (fun δ : ℝ ↦ ((1 + δ)⁻¹) ^ (n - 1) * Θ) 0 :=
        (((continuousAt_const.add continuousAt_id).inv₀
          (show (1 : ℝ) + 0 ≠ 0 by norm_num)).pow _).mul_const _
      simpa using this.tendsto
    obtain ⟨δ, hδ1, hδ0⟩ := ((hcont.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
      (lt_mem_nhds (show Θ - ε / 2 < Θ by linarith)) |>.and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    have hδpos : 0 < δ := hδ0
    obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_cutoff_le_one (E := E) hδpos
    set s : ℝ := (1 + δ)⁻¹ with hs
    have hspos : 0 < s := by positivity
    set ψ' : E → ℝ := fun y ↦ χ (s⁻¹ • y) with hψ'
    have hψ'c : Continuous ψ' := hχ.1.continuous.comp (continuous_const.smul continuous_id)
    have hscale := halfSpacePairing_scale hA hf hx hp he hχ.1 hχ.2.1 hspos
    have hlim := blowupPairing_tendsto_halfSpace hA hf hx hp he
      (ψ := ψ') (hχ.1.comp (contDiff_const.smul contDiff_id))
      (hχ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hspos.ne')))
    rw [hscale] at hlim
    have hval : Θ - ε / 2 < s ^ (n - 1) * halfSpacePairing ν e χ := by
      refine lt_of_lt_of_le hδ1 ?_
      rw [hs]
      exact mul_le_mul_of_nonneg_left (hΘle χ hχ) (by positivity)
    have hev := hlim.eventually (lt_mem_nhds hval)
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
    have := blowupPairing_le_varMeasure_div hf x (ψ := ψ') hψ'c
      (fun y ↦ hχ.2.2.1 _) (fun y ↦ hχ1 _) (fun y hy ↦ hχ0 _ ?_) hr0
    · linarith
    · intro hmem
      apply hy
      rw [mem_ball_zero_iff] at hmem ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hspos.le] at hmem
      rw [hs] at hmem
      simp only [inv_inv] at hmem
      by_contra hc
      push Not at hc
      nlinarith [norm_nonneg y]
  filter_upwards [hup, hlowb] with r h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end BV
