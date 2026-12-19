/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Fine.Pointwise
import BV.DeGiorgi.Localization
import BV.DeGiorgi.GaussGreen
import BV.Perimeter.Coarea
import BV.Fine.DensityMeasurable

/-!
# The modulus of the jump part: `|Df| ⌞ Σ = c (β - α) μH[n-1] ⌞ Σ`

## Main declarations

* `jumpModulus`: for bounded `f ∈ BV(Ω)` (`Ω` bounded), `|Df| ⌞ Σ = c (β - α) μH[n-1] ⌞ Σ` on
  `Σ = {α < β}`.
* `MemBV.varPush_eq_zero_of_hausdorff_eq_zero`: `|Df| ≪ μH[n-1]`, for every open `Ω`.
* `hausdorff_reducedBoundary_lt_top`: `μH[n-1](∂*A) < ∞` for a set of finite perimeter.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

namespace BV

theorem totalVariation_levelFun_eq_ind {f : E → ℝ} (hf : Measurable f) {t : ℝ}
    (hl : MemBV Ω (levelFun f t))
    (hi : MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) :
    totalVariation Ω (levelFun f t) =
      totalVariation Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) := by
  have hopen : ∀ s : Set Ω, IsOpen s → totalVariation Ω (levelFun f t) s =
      totalVariation Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) s := by
    intro s hs
    let U : Opens E := ⟨Subtype.val '' s, Ω.isOpen.isOpenMap_subtype_val s hs⟩
    have hUle : U ≤ Ω := Subtype.coe_image_subset _ _
    have hUs : Subtype.val ⁻¹' (U : Set E) = s := Subtype.val_injective.preimage_image s
    rw [← hUs, hl.totalVariation_eq_variation_of_le hUle, hi.totalVariation_eq_variation_of_le hUle,
      variation_levelFun hf U t]
    rfl
  have : IsFiniteMeasure (totalVariation Ω (levelFun f t)) := inferInstance
  exact ext_of_generate_finite _ (BorelSpace.measurable_eq (α := Ω)) isPiSystem_isOpen
    hopen (hopen _ isOpen_univ)

/-- The reduced boundary of a set of finite perimeter has finite `μH[n-1]` measure. -/
theorem hausdorff_reducedBoundary_lt_top {A : Set E} (hA : MeasurableSet A)
    (hf : MemBV Ω (A.indicator fun _ ↦ (1 : ℝ))) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) <
      ∞ := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  have h := varPush_eq_smul_restrict hA hf hp
  have h2 : varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) univ =
      ENNReal.ofReal (gaussGreenConst E) * μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
        (reducedBoundary Ω (A.indicator fun _ ↦ (1 : ℝ))) := by
    rw [h, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have h3 : varPush Ω (A.indicator fun _ ↦ (1 : ℝ)) univ < ∞ := measure_lt_top _ _
  rw [h2] at h3
  have hc : ENNReal.ofReal (gaussGreenConst E) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact gaussGreenConst_pos
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.mul_top hc] at h3
  exact lt_irrefl _ h3

/-- The union of the `μH[n-1]`-null sets of Federer's theorem for the levels `t ∈ T`. -/
def levelNull (Ω : Opens E) (f : E → ℝ) (T : Set ℝ) : Set E :=
  ⋃ t ∈ T,
    ({x | x ∈ (Ω : Set E) ∧ ¬ HasDensity 0 {y | t < f y} x ∧ ¬ HasDensity 1 {y | t < f y} x} \
      reducedBoundary Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)))

theorem hausdorff_levelNull {f : E → ℝ} (hf : Measurable f) {T : Set ℝ} (hTc : T.Countable)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (levelNull Ω f T) = 0 :=
  (measure_biUnion_null_iff hTc).2 fun t ht ↦
    hausdorff_null_essentialBoundary_sdiff (measurableSet_lt measurable_const hf) (hTBV t ht) hp

theorem tri_of_not_mem_levelNull {f : E → ℝ} {T : Set ℝ} {x : E} (hxΩ : x ∈ (Ω : Set E))
    (hx : x ∉ levelNull Ω f T) (t : ℝ) (ht : t ∈ T) :
    x ∈ reducedBoundary Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) ∨
      HasDensity 1 {y | t < f y} x ∨ HasDensity 0 {y | t < f y} x := by
  by_cases hxt : x ∈ reducedBoundary Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))
  · exact Or.inl hxt
  · right
    by_contra hcon
    push Not at hcon
    exact hx (mem_biUnion ht ⟨⟨hxΩ, hcon.2, hcon.1⟩, hxt⟩)

/-- For a good level `t`, the slice `S ∩ ∂*E_t` agrees `μH[n-1]`-a.e. with `S ∩ {α < t < β}` as soon
as the sets `S ∩ {α = t}`, `S ∩ {β = t}` are `μH[n-1]`-null. -/
theorem slice_ae_eq (_hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {T : Set ℝ}
    (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) {S : Set E}
    {t : ℝ} (hindt : MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)))
    (hα0 : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (S ∩ {x | levelAlpha T f x = t}) = 0)
    (hβ0 : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] (S ∩ {x | levelBeta T f x = t}) = 0)
    (hSΩ : S ⊆ (Ω : Set E)) :
    (S ∩ reducedBoundary Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)))
      =ᵐ[μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]]
      ({x | levelAlpha T f x < t ∧ t < levelBeta T f x} ∩ S) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hk
  set α := levelAlpha T f with hα
  set β := levelBeta T f with hβ
  have hmeasE : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  set ind : ℝ → E → ℝ := fun t ↦ {y : E | t < f y}.indicator fun _ ↦ (1 : ℝ) with hind
  have hN : μH[k] (levelNull Ω f T) = 0 := hausdorff_levelNull hf hTc hTBV hp
  have hA := hmeasE t
  have hfed := (federer hA hindt hp).2
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · -- `S ∩ ∂*E_t ⊆ Q ∪ {α = t} ∪ {β = t}`
    have hsub : (S ∩ reducedBoundary Ω (ind t)) \ ({x | α x < t ∧ t < β x} ∩ S) ⊆
        (S ∩ {x | α x = t}) ∪ (S ∩ {x | β x = t}) := by
      intro x ⟨⟨hxS, hxR⟩, hxQ⟩
      have hh := hasDensity_half_of_mem_reducedBoundary hA hindt hxR hp
      have h1 : α x ≤ t := levelAlpha_le_of_half hM hTd hh
      have h2 : t ≤ β x := le_levelBeta_of_half hM hTd hh
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · exact absurd ⟨⟨h1, h2⟩, hxS⟩ hxQ
        · exact Or.inr ⟨hxS, h2.symm⟩
      · exact Or.inl ⟨hxS, h1⟩
    exact measure_mono_null hsub (measure_union_null hα0 hβ0)
  · have hsub : ({x | α x < t ∧ t < β x} ∩ S) \ (S ∩ reducedBoundary Ω (ind t)) ⊆
        levelNull Ω f T ∪ ({x | x ∈ (Ω : Set E) ∧ HasDensity (1 / 2) {y | t < f y} x} \
          reducedBoundary Ω (ind t)) := by
      intro x ⟨⟨⟨hxα, hxβ⟩, hxS⟩, hxR⟩
      have hxΩ : x ∈ (Ω : Set E) := hSΩ hxS
      by_cases hxN : x ∈ levelNull Ω f T
      · exact Or.inl hxN
      · have tri := tri_of_not_mem_levelNull hxΩ hxN
        have hhalf : ∀ s ∈ T, x ∈ reducedBoundary Ω (ind s) →
            HasDensity (1 / 2) {y : E | s < f y} x := fun s hs hxs ↦
          hasDensity_half_of_mem_reducedBoundary (hmeasE s) (hTBV s hs) hxs hp
        have hd := hasDensity_half_of_levels (RB := fun s ↦ reducedBoundary Ω (ind s)) hM hTd
          (fun s hs ↦ tri s hs) hhalf hxα hxβ
        exact Or.inr ⟨⟨hxΩ, hd⟩, fun hxR' ↦ hxR ⟨hxS, hxR'⟩⟩
    exact measure_mono_null hsub (measure_union_null hN hfed)

/-- `μH[n-1]` is σ-finite on the set `Σ = {α < β}` of jump points. -/
theorem sigmaFinite_restrict_jump (_hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {T : Set ℝ}
    (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) {S : Set E}
    (hS : MeasurableSet S) (hSsub : S ⊆ (Ω : Set E) ∩ {x | levelAlpha T f x < levelBeta T f x}) :
    SigmaFinite (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)].restrict S) := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hk
  set α := levelAlpha T f with hα
  set β := levelBeta T f with hβ
  have hmeasE : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  set ind : ℝ → E → ℝ := fun t ↦ {y : E | t < f y}.indicator fun _ ↦ (1 : ℝ) with hind
  have hN : μH[k] (levelNull Ω f T) = 0 := hausdorff_levelNull hf hTc hTBV hp
  set W : Set E := ⋃ t ∈ T, reducedBoundary Ω (ind t) with hW
  have hSW : S ∩ Wᶜ ⊆ levelNull Ω f T := by
    intro x ⟨hxSS, hxW⟩
    obtain ⟨hxΩ, hxS⟩ := hSsub hxSS
    by_contra hxN
    obtain ⟨t, htT, hαt, htβ⟩ := hTd.exists_mem_open isOpen_Ioo
      (⟨(α x + β x) / 2, by constructor <;> linarith [hxS.out]⟩ : (Ioo (α x) (β x)).Nonempty)
    exact hxW (mem_biUnion htT (mem_RB_of_levels hM hTd
      (tri_of_not_mem_levelNull hxΩ hxN) htT hαt htβ))
  have : Countable T := hTc.to_subtype
  refine Measure.sigmaFinite_of_countable
    (S := insert Wᶜ ((fun t : T ↦ reducedBoundary Ω (ind t)) '' univ)) ?_ ?_ ?_
  · exact (Set.countable_insert).2 (Set.countable_univ.image _)
  · intro s hs
    rcases hs with rfl | ⟨t, -, rfl⟩
    · rw [Measure.restrict_apply' hS]
      rw [inter_comm, measure_mono_null hSW hN]; exact ENNReal.zero_lt_top
    · exact (Measure.restrict_apply_le _ _).trans_lt
        (hausdorff_reducedBoundary_lt_top (hmeasE t) (hTBV t t.2) hp)
  · ext x
    simp only [sUnion_insert, mem_union, mem_compl_iff, mem_sUnion, mem_image, mem_univ, true_and,
      mem_univ, iff_true]
    by_cases hx : x ∈ W
    · right
      obtain ⟨t, htT, hxt⟩ := mem_iUnion₂.1 hx
      exact ⟨reducedBoundary Ω (ind t), ⟨⟨t, htT⟩, rfl⟩, hxt⟩
    · exact Or.inl hx

/-- **The modulus of the jump part.** For a bounded `f ∈ BV(Ω)` (`Ω` bounded) and a countable dense
set `T` of good levels, on the set `Σ = {α < β}` of jump points,
`|Df| ⌞ Σ = c (β - α) μH[n-1] ⌞ Σ`. -/
theorem jumpModulus (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {T : Set ℝ}
    (hTc : T.Countable) (hTd : Dense T)
    (hTBV : ∀ t ∈ T, MemBV Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) {B : Set E}
    (hB : MeasurableSet B) :
    varPush Ω f (B ∩ ((Ω : Set E) ∩ {x | levelAlpha T f x < levelBeta T f x})) =
      ENNReal.ofReal (gaussGreenConst E) *
        ∫⁻ x in B ∩ ((Ω : Set E) ∩ {x | levelAlpha T f x < levelBeta T f x}),
          ENNReal.ofReal (levelBeta T f x - levelAlpha T f x)
          ∂μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  set k : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ) with hk
  set α := levelAlpha T f with hα
  set β := levelBeta T f with hβ
  have hαm : Measurable α := measurable_levelAlpha hTd hM hTc hf
  have hβm : Measurable β := measurable_levelBeta hTd hM hTc hf
  have hSig : MeasurableSet {x | α x < β x} := measurableSet_lt_levelAlpha_levelBeta hTd hM hTc hf
  have hS : MeasurableSet (B ∩ ((Ω : Set E) ∩ {x | α x < β x})) :=
    hB.inter (Ω.isOpen.measurableSet.inter hSig)
  set S := B ∩ ((Ω : Set E) ∩ {x | α x < β x}) with hSdef
  have hQ : MeasurableSet {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1} :=
    measurableSet_levelAlpha_lt_lt_levelBeta hTd hM hTc hf
  have hmeasE : ∀ t : ℝ, MeasurableSet {y : E | t < f y} := fun t ↦
    measurableSet_lt measurable_const hf
  set ind : ℝ → E → ℝ := fun t ↦ {y : E | t < f y}.indicator fun _ ↦ (1 : ℝ) with hind
  have hN : μH[k] (levelNull Ω f T) = 0 := hausdorff_levelNull hf hTc hTBV hp
  have hsf : SigmaFinite (μH[k].restrict S) :=
    sigmaFinite_restrict_jump hΩ hf hM hp hTc hTd hTBV hS (fun x hx ↦ hx.2)
  set μ := μH[k].restrict S with hμ
  have : SFinite μ := inferInstance
  have hCα : {t : ℝ | 0 < μ {x | α x = t}}.Countable := Measure.countable_meas_level_set_pos hαm
  have hCβ : {t : ℝ | 0 < μ {x | β x = t}}.Countable := Measure.countable_meas_level_set_pos hβm
  have hslice : ∀ t : ℝ, MemBV Ω (ind t) → t ∉ {t : ℝ | 0 < μ {x | α x = t}} →
      t ∉ {t : ℝ | 0 < μ {x | β x = t}} →
      varPush Ω (ind t) S = ENNReal.ofReal (gaussGreenConst E) * μ {x | α x < t ∧ t < β x} := by
    intro t hindt hta htb
    have hA := hmeasE t
    rw [varPush_eq_smul_restrict hA hindt hp, smul_apply, smul_eq_mul,
      Measure.restrict_apply hS]
    congr 1
    have hQt : MeasurableSet {x | α x < t ∧ t < β x} :=
      (measurableSet_lt hαm measurable_const).inter (measurableSet_lt measurable_const hβm)
    have hμQ : μ {x | α x < t ∧ t < β x} = μH[k] ({x | α x < t ∧ t < β x} ∩ S) :=
      Measure.restrict_apply hQt
    have hα0 : μH[k] ({x | α x = t} ∩ S) = 0 := by
      have : μ {x | α x = t} = 0 := by
        by_contra h; exact hta (pos_iff_ne_zero.2 h)
      have hm : MeasurableSet {x | α x = t} := hαm (measurableSet_singleton t)
      rwa [hμ, Measure.restrict_apply hm] at this
    have hβ0 : μH[k] ({x | β x = t} ∩ S) = 0 := by
      have : μ {x | β x = t} = 0 := by
        by_contra h; exact htb (pos_iff_ne_zero.2 h)
      have hm : MeasurableSet {x | β x = t} := hβm (measurableSet_singleton t)
      rwa [hμ, Measure.restrict_apply hm] at this
    rw [hμQ]
    have hfed := (federer hA hindt hp).2
    apply le_antisymm
    · -- `S ∩ ∂*E_t ⊆ Q ∪ {α = t} ∪ {β = t}`
      have hsub : S ∩ reducedBoundary Ω (ind t) ⊆
          ({x | α x < t ∧ t < β x} ∩ S) ∪ ({x | α x = t} ∩ S) ∪ ({x | β x = t} ∩ S) := by
        intro x ⟨hxS, hxR⟩
        have hh := hasDensity_half_of_mem_reducedBoundary hA hindt hxR hp
        have h1 : α x ≤ t := levelAlpha_le_of_half hM hTd hh
        have h2 : t ≤ β x := le_levelBeta_of_half hM hTd hh
        rcases h1.lt_or_eq with h1 | h1
        · rcases h2.lt_or_eq with h2 | h2
          · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, hxS⟩)
          · exact Or.inr ⟨h2.symm, hxS⟩
        · exact Or.inl (Or.inr ⟨h1, hxS⟩)
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
      rw [hα0, hβ0, add_zero, add_zero]
    · -- `Q ∩ S ⊆ (S ∩ ∂*E_t) ∪ levelNull ∪ ({density 1/2} ∖ ∂*E_t)`
      have hsub : {x | α x < t ∧ t < β x} ∩ S ⊆
          (S ∩ reducedBoundary Ω (ind t)) ∪ levelNull Ω f T ∪
            ({x | x ∈ (Ω : Set E) ∧ HasDensity (1 / 2) {y | t < f y} x} \
              reducedBoundary Ω (ind t)) := by
        intro x ⟨⟨hxα, hxβ⟩, hxS⟩
        have hxΩ : x ∈ (Ω : Set E) := hxS.2.1
        by_cases hxN : x ∈ levelNull Ω f T
        · exact Or.inl (Or.inr hxN)
        · have tri := tri_of_not_mem_levelNull hxΩ hxN
          have hhalf : ∀ s ∈ T, x ∈ reducedBoundary Ω (ind s) →
              HasDensity (1 / 2) {y : E | s < f y} x := fun s hs hxs ↦
            hasDensity_half_of_mem_reducedBoundary (hmeasE s) (hTBV s hs) hxs hp
          have hd := hasDensity_half_of_levels (RB := fun s ↦ reducedBoundary Ω (ind s)) hM hTd
            (fun s hs ↦ tri s hs) hhalf hxα hxβ
          by_cases hxR : x ∈ reducedBoundary Ω (ind t)
          · exact Or.inl (Or.inl ⟨hxS, hxR⟩)
          · exact Or.inr ⟨⟨hxΩ, hd⟩, hxR⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
      rw [hN, hfed]
      simp only [add_zero]
      exact le_rfl
  -- coarea
  have hcoarea : varPush Ω f S = ∫⁻ t : ℝ, totalVariation Ω (levelFun f t) (Subtype.val ⁻¹' S) := by
    rw [← varMeasure_eq_varPush f hS]
    exact totalVariation_eq_lintegral_levelFun hf hfi hV (measurable_subtype_coe hS)
  have hae : ∀ᵐ t : ℝ, totalVariation Ω (levelFun f t) (Subtype.val ⁻¹' S) =
      ENNReal.ofReal (gaussGreenConst E) * μ {x | α x < t ∧ t < β x} := by
    filter_upwards [ae_memBV_levelFun hf hfi hV, hCα.ae_notMem (volume : Measure ℝ),
      hCβ.ae_notMem (volume : Measure ℝ)] with t hl ht1 ht2
    have hindt := memBV_indicator_superlevel_of_levelFun hΩ hl
    rw [totalVariation_levelFun_eq_ind hf hl hindt, ← hslice t hindt ht1 ht2,
      ← varMeasure_eq_varPush _ hS]
    rfl
  rw [hcoarea, lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  -- Tonelli
  set F : E → ℝ → ℝ≥0∞ := fun x t ↦
    {q : E × ℝ | α q.1 < q.2 ∧ q.2 < β q.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, t) with hF
  have hFm : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hQ)
  have hslice' : ∀ t : ℝ, μ {x | α x < t ∧ t < β x} = ∫⁻ x, F x t ∂μ := by
    intro t
    have hm : MeasurableSet {x : E | α x < t ∧ t < β x} :=
      (measurableSet_lt hαm measurable_const).inter (measurableSet_lt measurable_const hβm)
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : α x < t ∧ t < β x <;> simp [hF, Set.indicator, hx]
  simp_rw [hslice']
  rw [← lintegral_lintegral_swap (μ := μ) (ν := (volume : Measure ℝ)) hFm.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have : ∀ t : ℝ, F x t = (Ioo (α x) (β x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
    intro t
    by_cases hx : α x < t ∧ t < β x <;> simp [hF, Set.indicator, hx]
  simp_rw [this]
  rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, one_mul]

/-- **`Df` does not charge `μH[n-1]`-null sets**: if `f ∈ BV(Ω)` (`Ω` bounded) and `B` is Borel with
`μH[n-1](B) = 0`, then `|Df|(B) = 0`. (By the Borel coarea formula and the structure theorem for the
superlevel sets.) -/
theorem varPush_eq_zero_of_hausdorff_eq_zero (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ}
    (hf : Measurable f) (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {B : Set E} (hB : MeasurableSet B)
    (hH : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] B = 0) : varPush Ω f B = 0 := by
  have hnt : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; exact_mod_cast hp.pos
  rw [← varMeasure_eq_varPush f hB]
  change totalVariation Ω f (Subtype.val ⁻¹' B) = 0
  rw [totalVariation_eq_lintegral_levelFun hf hfi hV (measurable_subtype_coe hB)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_memBV_levelFun hf hfi hV] with t hl
  have hindt := memBV_indicator_superlevel_of_levelFun hΩ hl
  have hA : MeasurableSet {y : E | t < f y} := measurableSet_lt measurable_const hf
  change totalVariation Ω (levelFun f t) (Subtype.val ⁻¹' B) = 0
  rw [totalVariation_levelFun_eq_ind hf hl hindt]
  have h1 : totalVariation Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) (Subtype.val ⁻¹' B) =
      varPush Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ)) B :=
    varMeasure_eq_varPush _ hB
  rw [h1, varPush_eq_smul_restrict hA hindt hp, smul_apply, smul_eq_mul,
    Measure.restrict_apply hB]
  have : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]
      (B ∩ reducedBoundary Ω ({y | t < f y}.indicator fun _ ↦ (1 : ℝ))) = 0 :=
    measure_mono_null inter_subset_left hH
  rw [this, mul_zero]

/-- The same for arbitrary (not necessarily Borel) `μH[n-1]`-null sets. -/
theorem varPush_eq_zero_of_hausdorff_eq_zero' (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ}
    (hf : Measurable f) (hfi : IntegrableOn f Ω) (hV : variation Ω f ≠ ∞) {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {B : Set E}
    (hH : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] B = 0) : varPush Ω f B = 0 := by
  have h := varPush_eq_zero_of_hausdorff_eq_zero hΩ hf hfi hV hp
    (measurableSet_toMeasurable (μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)]) B)
    (by rw [measure_toMeasurable]; exact hH)
  exact measure_mono_null (subset_toMeasurable _ _) h

/-- **`|Df| ≪ μH[n-1]`**, for every open set `Ω`. -/
theorem MemBV.varPush_eq_zero_of_hausdorff_eq_zero {f : E → ℝ} (hfBV : MemBV Ω f)
    (hf : Measurable f) {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) {B : Set E}
    (hH : μH[((Module.finrank ℝ E - 1 : ℕ) : ℝ)] B = 0) : varPush Ω f B = 0 :=
  hfBV.varPush_eq_zero_of_ballInter fun k ↦
    have h := hfBV.mono (ballInter_le k)
    varPush_eq_zero_of_hausdorff_eq_zero' (isBounded_ballInter k) hf h.1 h.2.ne hp hH

end BV
