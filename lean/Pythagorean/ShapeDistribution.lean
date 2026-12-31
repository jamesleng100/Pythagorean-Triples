import Pythagorean.FibreSpread
import Pythagorean.Invariant

/-!
# Distribution of a function of the shape and upper bounds on closed tests
-/

noncomputable section

namespace Pythagorean.Weights

open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

variable {X ι : Type} [MeasurableSpace X] {u : ι → Weights} {P : Ultrafilter ι}
  {ε : ℝ} {E : Set Param}

def distribution (w : Weights) (a : Param → X) : ProbabilityMeasure X :=
  ⟨∑ p ∈ w.shapes, w.mass p • Measure.dirac (a p),by
    constructor
    rw [Measure.finsetSum_apply]
    simpa using w.total⟩

theorem distribution_real (w : Weights) (a : Param → X) {C : Set X} (hc : MeasurableSet C) :
    (w.distribution a : Measure X).real C =
      w.mean ((a ⁻¹' C).indicator fun _ => (1:ℝ)) := by
  change (∑ p ∈ w.shapes, w.mass p • Measure.dirac (a p) : Measure X).real C = _
  unfold Measure.real
  rw [Measure.finsetSum_apply,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,Measure.dirac_apply' _ hc]
    by_cases hp : a p ∈ C <;> simp [hp]
  · intro p hp
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top (w.mass_finite hp) (measure_ne_top _ _)

variable [TopologicalSpace X] [BorelSpace X]

theorem distribution_test (w : Weights) (a : Param → X) (f : X →ᵇ ℝ) :
    Invariant.test f (w.distribution a) = w.mean (fun p => f (a p)) := by
  change (∫ x, f x ∂(∑ p ∈ w.shapes, w.mass p • Measure.dirac (a p))) = _
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro p _
    rw [integral_smul_measure,smul_eq_mul,integral_dirac' _ _ f.continuous.stronglyMeasurable]
  · intro p hp
    exact (BoundedContinuousFunction.integrable (Measure.dirac _) f).smul_measure (w.mass_finite hp)

variable [MetrizableSpace X]

theorem closed_probability {a : Param → X} {μ : ProbabilityMeasure X} {C : Set X}
    (h : Tendsto (fun i => (u i).distribution a) P (𝓝 μ)) (hc : IsClosed C)
    (hl : ¬ (∀ᶠ i in (P : Filter ι),
      (u i).mean (E.indicator fun _ => (1:ℝ)) < ε)) (hs : E ⊆ a ⁻¹' C) :
    ε ≤ (μ : Measure X).real C := by
  by_contra! hn
  have h₀ : (μ : Measure X) C < ENNReal.ofReal ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hn
  have hm := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hc
  apply hl
  filter_upwards [eventually_lt_of_limsup_lt (hm.trans_lt h₀)] with i hi
  have hh : (((u i).distribution a : Measure X).real C) < ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hi
  rw [distribution_real _ _ hc.measurableSet] at hh
  refine ((u i).mean_mono ?_).trans_lt hh
  intro p
  by_cases hp : p ∈ E
  · rw [indicator_of_mem hp,indicator_of_mem (hs hp)]
  · rw [indicator_of_notMem hp]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

end Pythagorean.Weights
