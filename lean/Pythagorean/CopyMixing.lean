import Pythagorean.CopyFactor
import Pythagorean.Ordinary

/-!
# Conditional pair estimates are inherited on rectangles

Pull the old coordinate out of the conditional expectation. The new
coordinate is sampled with its original conditional law. The resulting
pair norm is bounded by the one downstairs at exactly the same ratio.
-/

noncomputable section

namespace Pythagorean.Copy

open MeasureTheory Set Filter
open scoped Topology

variable {R Y ι : Type*} {U : MeasurableSpace Y} [m : MeasurableSpace R]
  [n : MeasurableSpace Y] [StandardBorelSpace Y]
  {η : Measure R} {μ : Measure Y} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
  {π : R → Y} {S : Action η} {T : Action μ} {u : ι → Weights} {F : Filter ι}

def tensor (C : Set R) (f : Y → ℝ) : R × Y → ℝ :=
  (Prod.fst ⁻¹' C).indicator (f ∘ Prod.snd)

theorem Base.integrable_tensor (h : Base η μ π U) {C : Set R} (hc : MeasurableSet C)
    {f : Y → ℝ} (hf : Integrable f μ) : Integrable (tensor C f) h.law :=
  (h.second.integrable_comp_of_integrable hf).indicator (measurable_fst hc)

theorem Base.tensor_bound (h : Base η μ π U) (hi : T.Invariant U)
    (he : ∀ q, ∀ᵐ w ∂η, π (S.T q w) = T.T q (π w))
    {A C : Set R} {B : Set Y} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) {f : Y → ℝ} (hf : Integrable f μ) (q : D) :
    pairNorm (h.action hi he) (A ×ˢ B) (tensor C f) q (factor R U) ≤
      pairNorm T B f q U := by
  let L : Set (R × Y) := Prod.fst ⁻¹' (A ∩ S.T q ⁻¹' C)
  have hl : MeasurableSet[factor R U] L := first_measurable
    (ha.inter ((S.preserves q).measurable hc))
  let g := pairTest T B f q
  have hg : Integrable g μ := ((T.preserves q).integrable_comp_of_integrable hf).indicator hb
  have hp : (μ[g | U]) ∘ Prod.snd =ᵐ[h.law] h.law[g ∘ Prod.snd | factor R U] :=
    h.preservesLaw.projection measurable_fst.comap_le le_rfl h.le h.second hg
  have heq : pairTest (h.action hi he) (A ×ˢ B) (tensor C f) q =
      L.indicator (g ∘ Prod.snd) := by
    funext v
    change (A ×ˢ B).indicator (fun v => tensor C f (S.T q v.1,T.T q v.2)) v = _
    by_cases h₁ : v.1 ∈ A <;> by_cases h₂ : v.2 ∈ B <;> by_cases h₃ : S.T q v.1 ∈ C <;>
      simp [L,tensor,g,pairTest,h₁,h₂,h₃]
  have hq : Integrable (μ[g | U]) μ := integrable_condExp
  have hm : Measurable (μ[g | U]) := stronglyMeasurable_condExp.measurable.mono h.le le_rfl
  have hmap : pairNorm T B f q U = ∫ v, ‖(μ[g | U]) v.2‖ ∂h.law := by
    have e := integral_map (μ := h.law) (φ := Prod.snd) (f := fun y => ‖(μ[g | U]) y‖)
      measurable_snd.aemeasurable hm.norm.aestronglyMeasurable
    rw [h.second.map_eq] at e
    exact e
  rw [hmap, pairNorm, heq]
  refine integral_mono_ae integrable_condExp.norm
    (h.second.integrable_comp_of_integrable hq).norm ?_
  filter_upwards [condExp_indicator (h.second.integrable_comp_of_integrable hg) hl, hp]
    with v hv hpv
  rw [hv]
  by_cases hv' : v ∈ L
  · rw [indicator_of_mem hv',← hpv]
    exact le_rfl
  · rw [indicator_of_notMem hv',norm_zero]
    exact norm_nonneg _

theorem Base.tensor_limit (h : Base η μ π U) (hi : T.Invariant U)
    (he : ∀ q, ∀ᵐ w ∂η, π (S.T q w) = T.T q (π w))
    (hm : RatioMixing T u F U) {A C : Set R} {B : Set Y} {D₀ : Set (R × Y)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (hd : MeasurableSet[factor R U] D₀) {f : Y → ℝ} (hf : Integrable f μ) (hz : Centered μ U f)
    (j : Param → ℕ) (hj : j = Param.second ∨ j = Param.third) :
    Tendsto (fun i => (u i).mean fun p =>
      ∫ v in (h.action hi he).sample p ⁻¹' ((A ×ˢ B) ×ˢ (D₀ ×ˢ D₀)),
        tensor C f ((h.action hi he).T (posNat (j p)) v) ∂h.law) F (𝓝 0) := by
  refine squeeze_zero_norm (fun i => ?_) (hm f hf hz B hb j hj)
  rw [Real.norm_eq_abs]
  refine ((u i).abs_mean _).trans ((u i).mean_mono ?_)
  intro p
  exact (relative_bound (factor_le h.le) (h.invariant hi he) (ha.prod hb) hd
    (h.integrable_tensor hc hf) j p).trans (h.tensor_bound hi he ha hb hc hf _)

end Pythagorean.Copy
