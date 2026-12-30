import Mathlib

/-!
# Uniform domination and convergence on measurable sets

This supplies the integrable test functions on a single coordinate of a
joining. The common dominating measure there is the fixed marginal.
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Filter
open scoped ENNReal Topology

variable {V ι : Type*} [MeasurableSpace V] {ν : Measure V}
  {u : ι → Measure V} {μ : Measure V} {F : Filter ι}

theorem simple_approximation {f : V → ℝ} (hf : Integrable f ν)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : SimpleFunc V ℝ, Integrable g ν ∧ (∫ v, ‖f v - g v‖ ∂ν) < ε := by
  obtain ⟨g,hg,hg'⟩ := (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr he).ne'
  have hi := memLp_one_iff_integrable.mp hg'
  refine ⟨g,hi,?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
    (hf.sub hi)] at hg
  exact lt_of_not_ge fun h => hg.not_ge (ENNReal.ofReal_le_ofReal h)

theorem integral_distance {f g : V → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hl : μ ≤ ν) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ∫ x, ‖f x - g x‖ ∂ν := by
  rw [dist_eq_norm, ← integral_sub (hf.mono_measure hl) (hg.mono_measure hl)]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_measure hl (Eventually.of_forall fun _ => norm_nonneg _) (hf.sub hg).norm)

variable [IsFiniteMeasure ν]

theorem tendsto_simple_setwise (hu : ∀ i, u i ≤ ν) (hμ : μ ≤ ν)
    (h : ∀ A : Set V, MeasurableSet A → Tendsto (fun i => u i A) F (𝓝 (μ A)))
    (g : SimpleFunc V ℝ) (hg : Integrable g ν) :
    Tendsto (fun i => ∫ v, g v ∂u i) F (𝓝 (∫ v, g v ∂μ)) := by
  have he (i : ι) := g.integral_eq_sum (hg.mono_measure (hu i))
  simp only [he, g.integral_eq_sum (hg.mono_measure hμ)]
  apply tendsto_finsetSum
  intro x _
  have hn : μ (g ⁻¹' {x}) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top ν _) (hμ _)
  have hm : MeasurableSet (g ⁻¹' {x}) := g.measurableSet_fiber x
  exact ((ENNReal.continuousAt_toReal hn).tendsto.comp (h _ hm)).smul tendsto_const_nhds

theorem tendsto_integral_setwise (hu : ∀ i, u i ≤ ν) (hμ : μ ≤ ν)
    (h : ∀ A : Set V, MeasurableSet A → Tendsto (fun i => u i A) F (𝓝 (μ A)))
    {f : V → ℝ} (hf : Integrable f ν) :
    Tendsto (fun i => ∫ v, f v ∂u i) F (𝓝 (∫ v, f v ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨g,hg,herr⟩ := simple_approximation hf he'
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_simple_setwise hu hμ h g hg) _ he']
    with i hi
  have ha := (integral_distance hf hg (hu i)).trans_lt herr
  have hb := (integral_distance hf hg hμ).trans_lt herr
  rw [dist_comm] at hb
  exact (dist_triangle4 _ (∫ v, g v ∂u i) (∫ v, g v ∂μ) _).trans_lt
    (by linarith only [ha,hi,hb])

end Pythagorean

