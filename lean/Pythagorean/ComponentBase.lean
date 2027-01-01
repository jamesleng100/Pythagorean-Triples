import Pythagorean.ComponentTower

/-!
# The component base of a stationary kernel

An ambient event belongs to the base when sampling one further point
from the kernel preserves membership almost surely. The outer law can
be singular with respect to the law used to construct the kernel.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set
open scoped ProbabilityTheory ENNReal

variable {X : Type} [m : MeasurableSpace X]
  {μ : Measure X} {K : Kernel X X} {A : Set X}

def fixed (μ : Measure X) (K : Kernel X X) : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet A ∧
    ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, y ∈ A ↔ x ∈ A
  measurableSet_empty := ⟨.empty,Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro A ⟨ha,h⟩
    refine ⟨ha.compl,?_⟩
    filter_upwards [h] with x hx
    exact hx.mono fun _ hy => not_congr hy
  measurableSet_iUnion := by
    intro f hf
    refine ⟨MeasurableSet.iUnion fun i => (hf i).1,?_⟩
    filter_upwards [ae_all_iff.mpr fun i => (hf i).2] with x hx
    filter_upwards [ae_all_iff.mpr hx] with y hy
    simp only [mem_iUnion,hy]

theorem fixed_le : fixed μ K ≤ m := fun _ h => h.1

theorem fixed_invariant {T : Action μ}
    (he : ∀ q, ∀ᵐ x ∂μ, MeasurePreserving (T.T q) (K x) (K (T.T q x))) :
    T.Invariant (fixed μ K) := by
  rintro q A ⟨ha,h⟩
  refine ⟨(T.preserves q).measurable ha,?_⟩
  filter_upwards [he q,(T.preserves q).quasiMeasurePreserving.ae h] with x hp hx
  exact hp.quasiMeasurePreserving.ae hx

variable [IsProbabilityMeasure μ] [IsMarkovKernel K]

theorem integral_fixed (hs : K ∘ₘ μ = μ) (ha : MeasurableSet[fixed μ K] A)
    {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x in A, f x ∂μ) = ∫ x in A, ∫ y, f y ∂K x ∂μ := by
  have hi : Integrable (A.indicator f) (K ∘ₘ μ) := hs.symm ▸ hf.indicator ha.1
  rw [← integral_indicator ha.1,← integral_indicator ha.1]
  have ht := integral_mixture K hi
  rw [hs] at ht
  refine ht.trans ?_
  apply integral_congr_ae
  filter_upwards [ha.2] with x hx
  by_cases hh : x ∈ A
  · rw [indicator_of_mem hh]
    exact integral_congr_ae (hx.mono fun _ hy => indicator_of_mem (hy.mpr hh) _)
  rw [indicator_of_notMem hh]
  exact integral_eq_zero_of_ae (hx.mono fun _ hy => indicator_of_notMem (mt hy.mp hh) _)

theorem stable_restriction (hs : K ∘ₘ μ = μ) (ha : MeasurableSet[fixed μ K] A) :
    K ∘ₘ μ.restrict A = μ.restrict A := by
  apply Measure.ext
  intro B hb
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (K ∘ₘ μ.restrict A).real B = (μ.restrict A).real B
  rw [real_mixture K hb,← ind_integral hb,integral_fixed hs ha (ind_integrable hb)]
  exact integral_congr_ae (Eventually.of_forall fun _ => (ind_integral hb).symm)

end Pythagorean.Components

