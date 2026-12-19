/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import BV.Inequalities.BiLipschitz
import BV.Trace.OneSided
import BV.Trace.LipschitzDomain

/-!
# Extension by reflection across a Lipschitz graph

For `h` Lipschitz with `h (x + t e) = h x + t`, the map `R x = x - 2 h(x) e` is a Lipschitz
involution which exchanges `{h > 0}` and `{h < 0}` and fixes the graph `{h = 0}`. A function
`v ∈ BV({h > 0})` is extended to `E` by `v ∘ R` on `{h < 0}`; the two one-sided traces on the
graph agree.
## Main declarations

* `graphRefl h e`, `reflExt h e v`.
* `exists_bvNorm_reflExt_le`: the extension is bounded from `BV({h > 0})` to `BV(E)`.
* `HasTrace.reflExt`: if `v` has the trace `a` at `x`, `h x = 0`, then the extension has the
  approximate limit `a` at `x`.
-/

open MeasureTheory Distribution TopologicalSpace Set Metric Filter Topology
open scoped Distributions ENNReal NNReal

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {Ω W : Opens E}

namespace BV

/-! ### Locality of approximate limits and traces -/

theorem HasApproxLimitVec.congr_nhds {F : Type*} [NormedAddCommGroup F] {u w : E → F} {x : E}
    {z : F} (hz : HasApproxLimitVec u x z) (h : u =ᶠ[𝓝 x] w) : HasApproxLimitVec w x z := by
  refine hz.congr' ?_
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.1 h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr
  rw [setAverage_eq, setAverage_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
  have : u y = w y := hRs (closedBall_subset_ball hr hy)
  rw [this]

theorem HasTrace.congr_nhds {A A' : Set E} {f : E → ℝ} {x : E} {a : ℝ} (h : HasTrace A f x a)
    {U : Set E} (hU : U ∈ 𝓝 x) (hA : ∀ y ∈ U, y ∈ A ↔ y ∈ A') : HasTrace A' f x a := by
  refine HasApproxLimitVec.congr_nhds h ?_
  filter_upwards [hU] with y hy
  by_cases hyA : y ∈ A
  · rw [indicator_of_mem hyA, indicator_of_mem ((hA y hy).1 hyA)]
  · rw [indicator_of_notMem hyA, indicator_of_notMem fun h' ↦ hyA ((hA y hy).2 h')]

/-! ### The reflection -/

/-- The reflection across the graph `{h = 0}` in direction `e`. -/
def graphRefl (h : E → ℝ) (e : E) (x : E) : E := x + (-2 * h x) • e

variable {h : E → ℝ} {e : E} {K : ℝ≥0}

theorem apply_graphRefl (hh : IsGraphFun h e) (x : E) : h (graphRefl h e x) = -h x := by
  rw [graphRefl, hh]; ring

theorem graphRefl_graphRefl (hh : IsGraphFun h e) (x : E) :
    graphRefl h e (graphRefl h e x) = x := by
  conv_lhs => rw [graphRefl, apply_graphRefl hh, graphRefl]
  rw [add_assoc, ← add_smul]
  simp

theorem lipschitzWith_graphRefl (hK : LipschitzWith K h) (e : E) :
    LipschitzWith (1 + 2 * K * ‖e‖₊) (graphRefl h e) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 := hK.dist_le_mul x y
  rw [Real.dist_eq] at h1
  have e1 : graphRefl h e x - graphRefl h e y = (x - y) + (-2 * (h x - h y)) • e := by
    simp only [graphRefl]; module
  rw [dist_eq_norm, e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mul, norm_neg, Real.norm_ofNat, Real.norm_eq_abs, ← dist_eq_norm]
  push_cast
  calc dist x y + 2 * |h x - h y| * ‖e‖ ≤ dist x y + 2 * (K * dist x y) * ‖e‖ := by gcongr
    _ = _ := by ring

/-- The graph `{h = 0}` is a Lebesgue null set. -/
theorem volume_graph_eq_zero (hc : Continuous h) (hh : IsGraphFun h e) :
    volume {x | h x = 0} = 0 := by
  have hcount := Measure.countable_meas_level_set_pos (μ := (volume : Measure E)) hc.measurable
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ {t : ℝ | 0 < volume {x | h x = t}} := by
    by_contra hcon
    push Not at hcon
    exact Cardinal.not_countable_real (hcount.mono fun t _ ↦ hcon t)
  have h0 : volume {x | h x = t} = 0 := by simpa using ht
  have h1 : {x | h x = 0} = (fun x ↦ x + t • e) ⁻¹' {x | h x = t} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, hh x t]
    constructor <;> intro h' <;> linarith
  rw [h1, measure_preimage_add_right, h0]

/-- The extension of `v` from `{h > 0}` by reflection. -/
def reflExt (h : E → ℝ) (e : E) (v : E → ℝ) : E → ℝ :=
  {x | 0 < h x}.indicator v + {x | h x < 0}.indicator (v ∘ graphRefl h e)

theorem reflExt_of_pos {v : E → ℝ} {x : E} (hx : 0 < h x) : reflExt h e v x = v x := by
  rw [reflExt, Pi.add_apply, indicator_of_mem (show x ∈ {x | 0 < h x} from hx),
    indicator_of_notMem (show x ∉ {x | h x < 0} from fun h' ↦ lt_asymm hx h'), add_zero]

theorem reflExt_of_neg {v : E → ℝ} {x : E} (hx : h x < 0) :
    reflExt h e v x = v (graphRefl h e x) := by
  rw [reflExt, Pi.add_apply, indicator_of_notMem (show x ∉ {x | 0 < h x} from
    fun h' ↦ lt_asymm hx h'), indicator_of_mem (show x ∈ {x | h x < 0} from hx), zero_add]
  rfl

theorem measurable_reflExt (hc : Continuous h) {v : E → ℝ} (hv : Measurable v) :
    Measurable (reflExt h e v) := by
  refine (hv.indicator (isOpen_lt continuous_const hc).measurableSet).add
    ((hv.comp ?_).indicator (isOpen_lt hc continuous_const).measurableSet)
  unfold graphRefl
  fun_prop

theorem bvNorm_add_le {f g : E → ℝ} (hf : IntegrableOn f Ω) (hg : IntegrableOn g Ω) :
    bvNorm Ω (f + g) ≤ bvNorm Ω f + bvNorm Ω g := by
  have h1 := variation_add_le hf.locallyIntegrableOn hg.locallyIntegrableOn
  have h2 : ∫⁻ x in (Ω : Set E), ‖(f + g) x‖ₑ ≤
      (∫⁻ x in (Ω : Set E), ‖f x‖ₑ) + ∫⁻ x in (Ω : Set E), ‖g x‖ₑ := by
    rw [← lintegral_add_left' hf.1.eNorm]
    exact lintegral_mono fun x ↦ eNorm_add_le _ _
  calc _ ≤ _ := add_le_add h2 h1
    _ = _ := by rw [bvNorm, bvNorm]; ring

theorem memBV_of_bvNorm_lt_top {f : E → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (h : bvNorm Ω f < ∞) : MemBV Ω f :=
  ⟨⟨hf, (ENNReal.add_lt_top.1 h).1⟩, (ENNReal.add_lt_top.1 h).2⟩

/-- **The extension by reflection is bounded from `BV({h > 0})` to `BV(E)`.** -/
theorem exists_bvNorm_reflExt_le (hK : LipschitzWith K h) (hh : IsGraphFun h e) :
    ∃ C : ℝ≥0, ∀ {v : E → ℝ}, Measurable v → MemBV (epigraph hK.continuous) v →
      bvNorm (⊤ : Opens E) (reflExt h e v) ≤ C * bvNorm (epigraph hK.continuous) v := by
  obtain ⟨C, hC0, hC⟩ := exists_variation_indicator_epigraph_le (E := E)
  have hR := lipschitzWith_graphRefl hK e
  have hRR := graphRefl_graphRefl hh
  set lam := 1 + 2 * K * ‖e‖₊ with hlam
  have hK' : LipschitzWith K fun x ↦ -h x := hK.neg
  have hh' : IsGraphFun (fun x ↦ -h x) (-e) := fun x t ↦ by
    have := hh x (-t)
    beta_reduce
    rw [smul_neg, ← neg_smul, this]; ring
  set Ω₁ := epigraph hK.continuous with hΩ₁
  set Ω₂ := epigraph hK'.continuous with hΩ₂
  have hW : ∀ y, y ∈ Ω₂ ↔ graphRefl h e y ∈ Ω₁ := fun y ↦ by
    rw [hΩ₁, hΩ₂, mem_epigraph, mem_epigraph, apply_graphRefl hh]
  have hΩ₂' : (Ω₂ : Set E) = {x | h x < 0} := by
    ext x
    change 0 < -h x ↔ h x < 0
    exact neg_pos
  set A : ℝ≥0 := 1 + (1 + C * K * ‖e‖).toNNReal with hA
  set B : ℝ≥0 := (1 + lam) * lam ^ Module.finrank ℝ E with hB
  have hzero : ∀ {Ω' : Opens E} {w : E → ℝ}, MemBV Ω' w →
      variation (⊤ : Opens E) ((Ω' : Set E).indicator w) ≤
        (1 + C * K * ‖e‖).toNNReal * variation Ω' w →
      bvNorm (⊤ : Opens E) ((Ω' : Set E).indicator w) ≤ A * bvNorm Ω' w := by
    intro Ω' w hw hV
    have h1 : ∫⁻ x in ((⊤ : Opens E) : Set E), ‖(Ω' : Set E).indicator w x‖ₑ =
        ∫⁻ x in (Ω' : Set E), ‖w x‖ₑ := by
      rw [← lintegral_indicator Ω'.isOpen.measurableSet, Opens.coe_top, Measure.restrict_univ]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ (Ω' : Set E) <;> simp [hx]
    rw [bvNorm, h1, bvNorm, hA, mul_add]
    refine add_le_add ?_ (hV.trans ?_)
    · refine le_mul_of_one_le_left bot_le ?_
      push_cast; exact le_self_add
    · gcongr; exact le_add_self
  refine ⟨A + A * B, fun {v} hv hvBV ↦ ?_⟩
  obtain ⟨hwBV, hwV⟩ := hvBV.comp_biLipschitz hR hR hRR hRR hW hv
  have h1 := hzero hvBV (hC hK hh hvBV)
  have h2 := hzero hwBV (by
    have h := hC hK' hh' hwBV
    rw [norm_neg] at h
    exact h)
  have h3 : bvNorm Ω₂ (v ∘ graphRefl h e) ≤ B * bvNorm Ω₁ v := by
    have h4 := lintegral_comp_biLipschitz_le hR hR hRR hW (h := fun z ↦ ‖v z‖ₑ) hv.eNorm
    rw [bvNorm, bvNorm, hB, mul_add]
    push_cast
    refine add_le_add (h4.trans ?_) (hwV.trans ?_)
    · gcongr
      refine le_mul_of_one_le_left bot_le le_self_add
    · gcongr; exact le_add_self
  have e1 : reflExt h e v = (Ω₁ : Set E).indicator v +
      (Ω₂ : Set E).indicator (v ∘ graphRefl h e) := by
    rw [hΩ₂', reflExt]; rfl
  rw [e1]
  refine (bvNorm_add_le ((integrable_indicator_iff Ω₁.isOpen.measurableSet).2
      hvBV.1).integrableOn ((integrable_indicator_iff Ω₂.isOpen.measurableSet).2
        hwBV.1).integrableOn).trans ?_
  refine (add_le_add h1 (h2.trans (mul_le_mul_right h3 _))).trans (le_of_eq ?_)
  push_cast
  ring

/-- If `v` has the trace `a` from `{h > 0}` at a point of the graph, the extension by reflection has
the approximate limit `a`. -/
theorem HasTrace.reflExt [Nontrivial E] (hK : LipschitzWith K h) (hh : IsGraphFun h e) {v : E → ℝ}
    (hv : Measurable v) (hvi : IntegrableOn v {x | 0 < h x}) {x : E} (hx : h x = 0) {a : ℝ}
    (ha : HasTrace {x | 0 < h x} v x a) : HasApproxLimitVec (reflExt h e v) x a := by
  have hR := lipschitzWith_graphRefl hK e
  have hRR := graphRefl_graphRefl hh
  set lam := 1 + 2 * K * ‖e‖₊ with hlam
  have hlam0 : (0 : ℝ) < lam := by rw [hlam]; positivity
  have hc := hK.continuous
  set P : Set E := {x | 0 < h x} with hP
  set N : Set E := {x | h x < 0} with hN
  have hPm : MeasurableSet P := (isOpen_lt continuous_const hc).measurableSet
  have hNm : MeasurableSet N := (isOpen_lt hc continuous_const).measurableSet
  have hRx : graphRefl h e x = x := by rw [graphRefl, hx]; simp
  set n := Module.finrank ℝ E with hn
  rw [hasTrace_iff hPm] at ha
  set I : ℝ → ℝ := fun r ↦ ∫ y in P ∩ closedBall x r, |v y - a| with hI
  have hfinI : ∀ r, IntegrableOn (fun y ↦ v y - a) (P ∩ closedBall x r) := fun r ↦
    (hvi.mono_set inter_subset_left).sub (integrableOn_const
      ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne)
  -- change of variables on the other side
  have hJ : ∀ r : ℝ, 0 < r → ∫⁻ y in N ∩ closedBall x r, ‖v (graphRefl h e y) - a‖ₑ ≤
      ENNReal.ofReal ((lam : ℝ) ^ n * I (lam * r)) := fun r hr ↦ by
    have h1 := lintegral_comp_le_of_leftInverse (A := N ∩ closedBall x r)
      (T := P ∩ closedBall x (lam * r)) (hNm.inter measurableSet_closedBall)
      (hPm.inter measurableSet_closedBall) hR.continuous.measurable (hR.lipschitzOnWith)
      (fun y _ ↦ hRR y) (by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨?_, ?_⟩
        · change 0 < h (graphRefl h e y)
          rw [apply_graphRefl hh]; exact neg_pos.2 hy.1
        · rw [mem_closedBall]
          calc dist (graphRefl h e y) x = dist (graphRefl h e y) (graphRefl h e x) := by rw [hRx]
            _ ≤ lam * dist y x := hR.dist_le_mul _ _
            _ ≤ lam * r := by gcongr; exact hy.2)
      (h := fun z ↦ ‖v z - a‖ₑ) (hv.sub_const a).eNorm
    refine h1.trans (le_of_eq ?_)
    have h2 : ∫⁻ z in P ∩ closedBall x (lam * r), ‖v z - a‖ₑ = ENNReal.ofReal (I (lam * r)) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hfinI (lam * r))).symm
    rw [h2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hlam0.le,
      ENNReal.ofReal_coe_nnreal]
  -- the limit of the bound
  have hlim : Tendsto (fun r : ℝ ↦ (volume.real (closedBall x r))⁻¹ * I r +
      (lam : ℝ) ^ n * (lam : ℝ) ^ n * ((volume.real (closedBall x (lam * r)))⁻¹ * I (lam * r)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (lam : ℝ) * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ ↦ (lam : ℝ) * r) (𝓝 0) (𝓝 (lam * 0)) := tendsto_id.const_mul _
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hlam0 hr
    simpa using ha.add ((ha.comp h1).const_mul ((lam : ℝ) ^ n * (lam : ℝ) ^ n))
  refine squeeze_zero' (Eventually.of_forall fun r ↦ setAverage_norm_nonneg _ _ _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  have hV : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr0).ne' measure_closedBall_lt_top.ne
  have hVl : volume.real (closedBall x (lam * r)) =
      (lam : ℝ) ^ n * volume.real (closedBall x r) := by
    rw [Measure.real, Measure.real, Measure.addHaar_closedBall _ _ (by positivity),
      Measure.addHaar_closedBall _ _ hr0.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    ring
  have hI0 : ∀ s, 0 ≤ I s := fun s ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have key : ∫ y in closedBall x r, ‖BV.reflExt h e v y - a‖ ≤
      I r + (lam : ℝ) ^ n * I (lam * r) := by
    have h0 := volume_graph_eq_zero hc hh
    have hm : Measurable fun y ↦ BV.reflExt h e v y - a := (measurable_reflExt hc hv).sub_const a
    have h1 : ∫⁻ y in closedBall x r, ‖BV.reflExt h e v y - a‖ₑ ≤
        ENNReal.ofReal (I r + (lam : ℝ) ^ n * I (lam * r)) := by
      have h2 : closedBall x r ⊆ (P ∩ closedBall x r) ∪ (N ∩ closedBall x r) ∪ {x | h x = 0} := by
        intro y hy
        rcases lt_trichotomy (h y) 0 with h' | h' | h'
        · exact Or.inl (Or.inr ⟨h', hy⟩)
        · exact Or.inr h'
        · exact Or.inl (Or.inl ⟨h', hy⟩)
      refine (lintegral_mono_set h2).trans ((lintegral_union_le _ _ _).trans ?_)
      rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure, add_zero]
      refine (lintegral_union_le _ _ _).trans ?_
      rw [ENNReal.ofReal_add (hI0 r) (mul_nonneg (by positivity) (hI0 _))]
      refine add_le_add (le_of_eq ?_) ((le_of_eq ?_).trans (hJ r hr0))
      · refine Eq.trans ?_ (ofReal_integral_norm_eq_lintegral_eNorm (hfinI r)).symm
        refine setLIntegral_congr_fun (hPm.inter measurableSet_closedBall) fun y hy ↦ ?_
        rw [reflExt_of_pos hy.1]
      · refine setLIntegral_congr_fun (hNm.inter measurableSet_closedBall) fun y hy ↦ ?_
        rw [reflExt_of_neg hy.1]
    rw [integral_norm_eq_lintegral_eNorm hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (hI0 r) (mul_nonneg (by positivity) (hI0 _))) h1
  rw [setAverage_eq, smul_eq_mul]
  calc (volume.real (closedBall x r))⁻¹ * ∫ y in closedBall x r, ‖BV.reflExt h e v y - a‖
      ≤ (volume.real (closedBall x r))⁻¹ * (I r + (lam : ℝ) ^ n * I (lam * r)) := by gcongr
    _ = _ := by rw [hVl]; field_simp

end BV
