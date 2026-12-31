import Pythagorean.RemovalProjection
import Pythagorean.Setwise

/-!
# Uniform approximation of all restricted integrals by finite sums
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory
open scoped Classical

variable {Ω : Type} {L : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}

theorem decompose_simple (f : SimpleFunc Ω ℝ) :
    ∃ (t : Finset ℝ) (A : ℝ → Set Ω), (∀ r, MeasurableSet (A r)) ∧
      ∀ x, f x = ∑ r ∈ t, r * event (A r) x := by
  refine ⟨f.range,fun r => f ⁻¹' {r},f.measurableSet_fiber,fun x => ?_⟩
  rw [Finset.sum_eq_single_of_mem (f x) (f.mem_range_self x)]
  · simp [event]
  intro r _ hr
  simp [event,Ne.symm hr]

variable [IsFiniteMeasure μ]

theorem simple_integral (μ : Measure Ω) [IsFiniteMeasure μ] (t : Finset ℝ)
    {A : ℝ → Set Ω} (ha : ∀ r, MeasurableSet (A r)) (V : Set Ω) :
    (∫ x in V, ∑ r ∈ t, r * event (A r) x ∂μ) =
      ∑ r ∈ t, r * μ.real (A r ∩ V) := by
  rw [integral_finsetSum _ (fun r _ => ((event_integrable (μ := μ) (ha r)).const_mul r).integrableOn)]
  exact Finset.sum_congr rfl fun r _ => by rw [integral_const_mul,event_integral μ (ha r)]

theorem simple_tests {f : Ω → ℝ} (hl : L ≤ m)
    (hf : Integrable f μ) (hm : StronglyMeasurable[L] f) {ε : ℝ} (he : 0 < ε) :
    ∃ (t : Finset ℝ) (A : ℝ → Set Ω), (∀ r, MeasurableSet[L] (A r)) ∧
      ∀ V : Set Ω, |(∫ x in V, f x ∂μ) - ∑ r ∈ t, r * μ.real (A r ∩ V)| < ε := by
  obtain ⟨g,hg,h⟩ := @simple_approximation Ω L (μ.trim hl) f (hf.trim hl hm) ε he
  obtain ⟨t,A,ha,heq⟩ := @decompose_simple Ω L g
  have hg' := integrable_of_integrable_trim hl hg
  have hb : StronglyMeasurable[L] (fun x => ‖f x - g x‖) := (hm.sub g.stronglyMeasurable).norm
  rw [← integral_trim hl hb] at h
  refine ⟨t,A,ha,fun V => ?_⟩
  have hi := (integral_distance hf hg' (show μ.restrict V ≤ μ from Measure.restrict_le_self)).trans_lt h
  rw [Real.dist_eq] at hi
  have hu : (∫ x in V, g x ∂μ) = ∑ r ∈ t, r * μ.real (A r ∩ V) := by
    simp_rw [heq]
    exact simple_integral μ t (fun r => hl _ (ha r)) V
  rwa [hu] at hi

end Pythagorean.Removal

