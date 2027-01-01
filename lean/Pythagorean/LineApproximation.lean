import Pythagorean.LineVectors

/-!
# Integrating a bounded factor on a fixed marginal

Convergence on inverse images of measurable sets suffices, even in
the presence of a fixed bounded complex coefficient.
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Set
open scoped Topology ENNReal Classical

variable {X Y ι : Type} [m : MeasurableSpace X] [n : MeasurableSpace Y]
  {μ : Measure Y} {ρ : Measure X} {π : X → Y} {f g : Y → ℂ} {c : X → ℂ}

theorem Disk.integrable [IsFiniteMeasure ρ] (hc : Disk m c) : Integrable c ρ :=
  (integrable_const (1:ℝ)).mono' hc.meas.aestronglyMeasurable
    (Eventually.of_forall hc.bound)

theorem Disk.comp (hf : Disk n f) (hp : Measurable π) : Disk m (f ∘ π) :=
  ⟨hf.meas.comp hp,fun _ => hf.bound _⟩

theorem complex_simple {ε : ℝ} (hf : Integrable f μ) (he : 0 < ε) :
    ∃ g : SimpleFunc Y ℂ, Integrable g μ ∧ (∫ y, ‖f y - g y‖ ∂μ) < ε := by
  obtain ⟨g,hg,hg'⟩ := (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr he).ne'
  have hi := memLp_one_iff_integrable.mp hg'
  refine ⟨g,hi,?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
    (hf.sub hi)] at hg
  exact lt_of_not_ge fun h => hg.not_ge (ENNReal.ofReal_le_ofReal h)

theorem slot_distance (hp : MeasurePreserving π ρ μ) (hc : Disk m c)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (∫ x, f (π x) * c x ∂ρ) (∫ x, g (π x) * c x ∂ρ) ≤ ∫ y, ‖f y - g y‖ ∂μ := by
  have hi {a : Y → ℂ} (ha : Integrable a μ) :
      Integrable (fun x => a (π x) * c x) ρ :=
    (hp.integrable_comp_of_integrable ha).mul_bdd (c := 1)
      hc.meas.aestronglyMeasurable (Eventually.of_forall hc.bound)
  rw [dist_eq_norm,← integral_sub (hi hf) (hi hg)]
  have he : (∫ x, ‖f (π x) - g (π x)‖ ∂ρ) = ∫ y, ‖f y - g y‖ ∂μ := by
    have ht : AEStronglyMeasurable (fun y => ‖f y - g y‖) (ρ.map π) := by
      rw [hp.map_eq]
      exact (hf.sub hg).norm.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable ht,hp.map_eq]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hi hf).sub (hi hg)).norm (hp.integrable_comp_of_integrable (hf.sub hg).norm) ?_).trans_eq he)
  intro x
  change ‖f (π x) * c x - g (π x) * c x‖ ≤ ‖f (π x) - g (π x)‖
  rw [← sub_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hc.bound _)

theorem slot_sum [IsFiniteMeasure ρ] (hp : Measurable π) (hc : Disk m c)
    (s : SimpleFunc Y ℂ) :
    (∫ x, s (π x) * c x ∂ρ) =
      ∑ z ∈ s.range, z * ∫ x in π ⁻¹' (s ⁻¹' {z}), c x ∂ρ := by
  let E (z : ℂ) := π ⁻¹' (s ⁻¹' {z})
  have hm (z) : MeasurableSet (E z) := hp (s.measurableSet_fiber z)
  have he : (fun x => s (π x) * c x) = fun x => ∑ z ∈ s.range, z * (E z).indicator c x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (s (π x)) (s.mem_range_self _)]
    · simp [E]
    intro z _ hz
    simp [E,Ne.symm hz]
  rw [he,integral_finsetSum _ (fun z _ => ((hc.integrable (ρ := ρ)).indicator (hm z)).const_mul z)]
  exact Finset.sum_congr rfl fun z _ => by rw [integral_const_mul,integral_indicator (hm z)]

theorem slot_tendsto [IsFiniteMeasure ρ] {ν : ι → Measure X} [∀ i, IsFiniteMeasure (ν i)]
    {P : Filter ι} (hp : MeasurePreserving π ρ μ) (hq : ∀ i, MeasurePreserving π (ν i) μ)
    (hc : Disk m c) (hf : Integrable f μ)
    (he : ∀ A : Set Y, MeasurableSet A → Tendsto (fun i => ∫ x in π ⁻¹' A, c x ∂ν i)
      P (𝓝 (∫ x in π ⁻¹' A, c x ∂ρ))) :
    Tendsto (fun i => ∫ x, f (π x) * c x ∂ν i) P (𝓝 (∫ x, f (π x) * c x ∂ρ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he' : 0 < ε/3 := by positivity
  obtain ⟨s,hs,herr⟩ := complex_simple hf he'
  have ht : Tendsto (fun i => ∫ x, s (π x) * c x ∂ν i) P (𝓝 (∫ x, s (π x) * c x ∂ρ)) := by
    simp only [slot_sum hp.measurable hc s]
    exact tendsto_finsetSum _ fun z _ => (he _ (s.measurableSet_fiber z)).const_mul z
  filter_upwards [Metric.tendsto_nhds.mp ht _ he'] with i hi
  have ha := (slot_distance (hq i) hc hf hs).trans_lt herr
  have hb := (slot_distance hp hc hf hs).trans_lt herr
  rw [dist_comm] at hb
  exact (dist_triangle4 _ (∫ x, s (π x) * c x ∂ν i) (∫ x, s (π x) * c x ∂ρ) _).trans_lt
    (by linarith only [ha,hi,hb])

end Pythagorean.Lines

