/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Basic.TotalVariationEq
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Lebesgue decomposition of `Df`

For `f ∈ BV(Ω)` the vector measure `Df` splits as `Df = ∇f · dx + D^s f` into an absolutely
continuous part, with density `∇f ∈ L¹(Ω, E*)`, and a part `D^s f` that is singular with respect to
Lebesgue measure. We construct this componentwise in a basis, from the Lebesgue decomposition of
the signed measures `D_{b i} f` provided by Mathlib, and show
`|Df| = |∇f| dx + |D^s f|`.

## Main declarations

* `Opens.leb Ω`: Lebesgue measure on `Ω` (as a subtype).
* `derivDensity Ω f : Ω → E →L[ℝ] ℝ`: the density `∇f`.
* `derivAbs Ω f`, `derivSing Ω f`: the absolutely continuous and singular parts of `Df`.
* `derivMeasure_eq_derivAbs_add_derivSing`, `exists_null_set_derivSing`.
* `derivDensity_unique`: uniqueness of the decomposition.
* `variation_add_of_null`: variation of a sum of vector measures with disjoint supports.
* `totalVariation_eq_add`: `|Df| = ‖∇f‖ dx + |D^s f|`.
-/

open MeasureTheory Distribution TopologicalSpace Set
open scoped Distributions ENNReal

noncomputable section

namespace BV

section Generic

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]

theorem _root_.VectorMeasure.apply_eq_zero_of_variation_eq_zero {a : VectorMeasure X V}
    {N t : Set X} (ha : a.variation N = 0) (hts : t ⊆ N) : a t = 0 :=
  eNorm_eq_zero.1 <| le_antisymm
    ((VectorMeasure.eNorm_measure_le_variation a t).trans ((measure_mono hts).trans ha.le)) bot_le

/-- The variation of a sum of two vector measures with disjoint supports (`a` is concentrated
off `N`, `s` on `N`) is the sum of the variations. -/
theorem variation_add_of_null {a s : VectorMeasure X V} {N : Set X} (hN : MeasurableSet N)
    (ha : a.variation N = 0) (hs : s.variation Nᶜ = 0) :
    (a + s).variation = a.variation + s.variation := by
  have hNc : MeasurableSet Nᶜ := hN.compl
  have haN : a.restrict N = 0 := by
    refine VectorMeasure.ext fun t ht ↦ ?_
    rw [VectorMeasure.restrict_apply _ hN ht]
    exact VectorMeasure.apply_eq_zero_of_variation_eq_zero ha Set.inter_subset_right
  have hsN : s.restrict Nᶜ = 0 := by
    refine VectorMeasure.ext fun t ht ↦ ?_
    rw [VectorMeasure.restrict_apply _ hNc ht]
    exact VectorMeasure.apply_eq_zero_of_variation_eq_zero hs Set.inter_subset_right
  have h1 : (a + s).restrict N = s.restrict N := by
    rw [VectorMeasure.restrict_add, haN, zero_add]
  have h2 : (a + s).restrict Nᶜ = a.restrict Nᶜ := by
    rw [VectorMeasure.restrict_add, hsN, add_zero]
  have e1 : (a + s).variation.restrict N = s.variation.restrict N := by
    rw [← VectorMeasure.variation_restrict hN, ← VectorMeasure.variation_restrict hN, h1]
  have e2 : (a + s).variation.restrict Nᶜ = a.variation.restrict Nᶜ := by
    rw [← VectorMeasure.variation_restrict hNc, ← VectorMeasure.variation_restrict hNc, h2]
  have e3 : a.variation.restrict N = 0 := Measure.restrict_eq_zero.2 ha
  have e4 : s.variation.restrict Nᶜ = 0 := Measure.restrict_eq_zero.2 hs
  have ha' : a.variation = a.variation.restrict Nᶜ := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := a.variation) hN]
    rw [e3, zero_add]
  have hs' : s.variation = s.variation.restrict N := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := s.variation) hN]
    rw [e4, add_zero]
  rw [← Measure.restrict_add_restrict_compl (μ := (a + s).variation) hN, e1, e2, ← ha', ← hs',
    add_comm]

end Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω : Opens E}

variable (Ω) in
/-- Lebesgue (Haar) measure on the open set `Ω`, viewed as a subtype. -/
abbrev Opens.leb : Measure Ω := (volume : Measure E).comap Subtype.val

instance : IsFiniteMeasureOnCompacts (Opens.leb Ω) :=
  .comap' _ continuous_subtype_val (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet)

open Module in
/-- The coordinate functional `i` of the standard basis, as a continuous linear form. -/
abbrev coordCLM (i : Fin (finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)

variable (Ω) in
/-- The density of the absolutely continuous part of `D_v f`. -/
def lineDerivDensity (f : E → ℝ) (v : E) : Ω → ℝ :=
  (lineDerivMeasure Ω f v).rnDeriv (Opens.leb Ω)

variable (Ω) in
/-- The density `∇f : Ω → E*` of the absolutely continuous part of `Df`, assembled from the
densities of `D_{b i} f`. -/
def derivDensity (f : E → ℝ) (x : Ω) : E →L[ℝ] ℝ :=
  ∑ i, lineDerivDensity Ω f (Module.finBasis ℝ E i) x • coordCLM i

omit [(volume : Measure E).IsAddHaarMeasure] in
theorem derivDensity_apply_basis (f : E → ℝ) (x : Ω) (j : Fin (Module.finrank ℝ E)) :
    derivDensity Ω f x (Module.finBasis ℝ E j) =
      lineDerivDensity Ω f (Module.finBasis ℝ E j) x := by
  simp [derivDensity, Finsupp.single_apply]

omit [FiniteDimensional ℝ E] in
theorem _root_.SignedMeasure.rnDeriv_sum_smul {X : Type*} [MeasurableSpace X] {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (m : ι → SignedMeasure X) (μ : Measure X) [SigmaFinite μ] :
    (∑ i ∈ s, c i • m i).rnDeriv μ =ᵐ[μ] ∑ i ∈ s, c i • (m i).rnDeriv μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := SignedMeasure.rnDeriv_smul (0 : SignedMeasure X) μ 0
    simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [SignedMeasure.rnDeriv_add (c a • m a) (∑ i ∈ s, c i • m i) μ,
      SignedMeasure.rnDeriv_smul (m a) μ (c a), ih] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    simp

theorem derivDensity_apply_ae (f : E → ℝ) (v : E) :
    ∀ᵐ x ∂(Opens.leb Ω), derivDensity Ω f x v = lineDerivDensity Ω f v x := by
  have hv : lineDerivMeasure Ω f v = ∑ i, (Module.finBasis ℝ E).repr v i •
      lineDerivMeasure Ω f (Module.finBasis ℝ E i) := by
    conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr v]
    have := map_sum (lineDerivMeasureₗ Ω f)
      (fun i ↦ (Module.finBasis ℝ E).repr v i • Module.finBasis ℝ E i) Finset.univ
    simpa only [map_smul, lineDerivMeasureₗ_apply] using this
  filter_upwards [SignedMeasure.rnDeriv_sum_smul Finset.univ
    (fun i ↦ (Module.finBasis ℝ E).repr v i)
    (fun i ↦ lineDerivMeasure Ω f (Module.finBasis ℝ E i)) (Opens.leb Ω)] with x hx
  rw [lineDerivDensity, hv, hx]
  simp [derivDensity, lineDerivDensity, Finset.sum_apply, mul_comm]

omit [(volume : Measure E).IsAddHaarMeasure] in
theorem integrable_derivDensity (f : E → ℝ) : Integrable (derivDensity Ω f) (Opens.leb Ω) := by
  let Φ : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (coordCLM i)
  have hg : Integrable (fun x : Ω ↦ fun i ↦ lineDerivDensity Ω f (Module.finBasis ℝ E i) x)
      (Opens.leb Ω) :=
    integrable_pi_iff.2 fun i ↦ SignedMeasure.integrable_rnDeriv _ _
  refine (Φ.integrable_comp hg).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Φ, derivDensity]

variable (Ω) in
/-- The absolutely continuous part of `Df`: `∇f dx`. -/
def derivAbs (f : E → ℝ) : VectorMeasure Ω (E →L[ℝ] ℝ) :=
  (Opens.leb Ω).withDensityᵥ (derivDensity Ω f)

variable (Ω) in
/-- The singular part `D^s f = Df - ∇f dx`. -/
def derivSing (f : E → ℝ) : VectorMeasure Ω (E →L[ℝ] ℝ) :=
  derivMeasure Ω f - derivAbs Ω f

omit [(volume : Measure E).IsAddHaarMeasure] in
theorem derivMeasure_eq_derivAbs_add_derivSing (f : E → ℝ) :
    derivMeasure Ω f = derivAbs Ω f + derivSing Ω f := by
  rw [derivSing]; abel

theorem derivAbs_apply_apply (f : E → ℝ) {A : Set Ω} (hA : MeasurableSet A) (v : E) :
    derivAbs Ω f A v = ((Opens.leb Ω).withDensityᵥ (lineDerivDensity Ω f v)) A := by
  have hint := integrable_derivDensity (Ω := Ω) f
  unfold lineDerivDensity
  rw [derivAbs, withDensityᵥ_apply hint hA, withDensityᵥ_apply
    (SignedMeasure.integrable_rnDeriv _ _) hA,
    ContinuousLinearMap.integral_apply hint.integrableOn v]
  exact integral_congr_ae (ae_restrict_of_ae (derivDensity_apply_ae f v))

theorem derivSing_apply_apply (f : E → ℝ) {A : Set Ω} (hA : MeasurableSet A) (v : E) :
    derivSing Ω f A v = (lineDerivMeasure Ω f v).singularPart (Opens.leb Ω) A := by
  have h := congrArg (fun m : SignedMeasure Ω ↦ m A)
    ((lineDerivMeasure Ω f v).singularPart_add_withDensity_rnDeriv_eq (Opens.leb Ω))
  simp only [add_apply] at h
  rw [derivSing, sub_apply, sub_apply, derivAbs_apply_apply f hA]
  change lineDerivMeasure Ω f v A - _ = _
  rw [← h]
  simp [lineDerivDensity]

/-- `D^s f` is concentrated on a Lebesgue-null set. -/
theorem exists_null_set_derivSing (f : E → ℝ) :
    ∃ N : Set Ω, MeasurableSet N ∧ Opens.leb Ω N = 0 ∧
      (derivSing Ω f).variation (V := E →L[ℝ] ℝ) Nᶜ = 0 := by
  have h : ∀ i, ∃ u : Set Ω, MeasurableSet u ∧
      (∀ t ⊆ u, (lineDerivMeasure Ω f (Module.finBasis ℝ E i)).singularPart (Opens.leb Ω) t = 0) ∧
      ∀ t ⊆ uᶜ, (Opens.leb Ω).toENNRealVectorMeasure t = 0 := fun i ↦
    SignedMeasure.mutuallySingular_singularPart _ _
  choose u hu hs hl using h
  refine ⟨⋃ i, (u i)ᶜ, MeasurableSet.iUnion fun i ↦ (hu i).compl, ?_, ?_⟩
  · refine measure_iUnion_null fun i ↦ ?_
    have := hl i _ subset_rfl
    rwa [Measure.toENNRealVectorMeasure_apply_measurable (hu i).compl] at this
  · rw [VectorMeasure.variation_apply_eq_zero (V := E →L[ℝ] ℝ)
      (MeasurableSet.iUnion fun i ↦ (hu i).compl).compl]
    intro t ht htm
    have hti : ∀ i, t ⊆ u i := fun i x hx ↦ by
      by_contra hxu
      exact ht hx (Set.mem_iUnion.2 ⟨i, hxu⟩)
    have : (derivSing Ω f t : E →L[ℝ] ℝ) = 0 := by
      refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ E).ext fun i ↦ ?_)
      change derivSing Ω f t (Module.finBasis ℝ E i) = 0
      rw [derivSing_apply_apply f htm]
      exact hs i t (hti i)
    exact this

theorem totalVariation_eq_add (f : E → ℝ) :
    totalVariation Ω f = (Opens.leb Ω).withDensity (fun x ↦ ‖derivDensity Ω f x‖ₑ) +
      (derivSing Ω f).variation (V := E →L[ℝ] ℝ) := by
  obtain ⟨N, hN, hN0, hNs⟩ := exists_null_set_derivSing (Ω := Ω) f
  have hint := integrable_derivDensity (Ω := Ω) f
  have hA : (derivAbs Ω f).variation (V := E →L[ℝ] ℝ) N = 0 := by
    rw [derivAbs, Measure.variation_withDensityᵥ hint]
    exact withDensity_absolutelyContinuous _ _ hN0
  rw [totalVariation, derivMeasure_eq_derivAbs_add_derivSing f,
    variation_add_of_null hN hA hNs, derivAbs, Measure.variation_withDensityᵥ hint]

/-- **The variation splits** as `V(f, Ω) = ∫_Ω |∇f| dx + |D^s f|(Ω)`. -/
theorem MemBV.variation_eq_lintegral_add {f : E → ℝ} (hf : MemBV Ω f) :
    variation Ω f = ∫⁻ x, ‖derivDensity Ω f x‖ₑ ∂(Opens.leb Ω) +
      (derivSing Ω f).variation (V := E →L[ℝ] ℝ) Set.univ := by
  rw [← hf.totalVariation_univ_eq_variation, totalVariation_eq_add, add_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- **Uniqueness of the Lebesgue decomposition** `Df = g L^n + s` with `g ∈ L¹` and `s`
concentrated on a Lebesgue-null set: `g = ∇f` a.e. and `s = D^s f`. -/
theorem derivDensity_unique (f : E → ℝ) {g : Ω → (E →L[ℝ] ℝ)}
    (hg : Integrable g (Opens.leb Ω)) {s : VectorMeasure Ω (E →L[ℝ] ℝ)} {N : Set Ω}
    (hN : MeasurableSet N) (hN0 : Opens.leb Ω N = 0) (hs : s.variation Nᶜ = 0)
    (h : derivMeasure Ω f = (Opens.leb Ω).withDensityᵥ g + s) :
    g =ᵐ[Opens.leb Ω] derivDensity Ω f ∧ s = derivSing Ω f := by
  obtain ⟨N₀, hN₀, hN₀0, hN₀s⟩ := exists_null_set_derivSing (Ω := Ω) f
  set M := (N ∪ N₀)ᶜ
  have hM : MeasurableSet M := (hN.union hN₀).compl
  have hMc : Opens.leb Ω Mᶜ = 0 := by rw [compl_compl]; exact measure_union_null hN0 hN₀0
  have hint := integrable_derivDensity (Ω := Ω) f
  have hset (k : Ω → (E →L[ℝ] ℝ)) (A : Set Ω) :
      ∫ x in A ∩ M, k x ∂(Opens.leb Ω) = ∫ x in A, k x ∂(Opens.leb Ω) := by
    refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, measure_mono_null ?_ hMc⟩)
    · rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]
    · exact fun x hx hxM ↦ hx.2 ⟨hx.1, hxM⟩
  have hae : g =ᵐ[Opens.leb Ω] derivDensity Ω f := by
    refine hg.ae_eq_of_forall_setIntegral_eq _ _ hint fun A hA _ ↦ ?_
    have h1 := congrArg (fun m : VectorMeasure Ω (E →L[ℝ] ℝ) ↦ m (A ∩ M))
      (h.symm.trans (derivMeasure_eq_derivAbs_add_derivSing f))
    simp only [add_apply] at h1
    rw [VectorMeasure.apply_eq_zero_of_variation_eq_zero hs
        (inter_subset_right.trans (compl_subset_compl.2 subset_union_left)),
      VectorMeasure.apply_eq_zero_of_variation_eq_zero hN₀s
        (inter_subset_right.trans (compl_subset_compl.2 subset_union_right)),
      derivAbs, withDensityᵥ_apply hg (hA.inter hM), withDensityᵥ_apply hint (hA.inter hM),
      add_zero, add_zero] at h1
    rwa [hset g A, hset _ A] at h1
  refine ⟨hae, ?_⟩
  rw [derivSing, h, derivAbs, (hg.withDensityᵥ_eq_iff hint).2 hae, add_sub_cancel_left]

end BV
