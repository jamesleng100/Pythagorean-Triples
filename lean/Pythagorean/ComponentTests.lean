import Mathlib

/-!
# Countable determining tests for probability kernels
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory MeasurableSpace Filter Set
open scoped ENNReal

variable {X Y : Type} [m : MeasurableSpace X] [CountablyGenerated X]

def samples (X : Type) [MeasurableSpace X] [CountablyGenerated X] : Set (Set X) :=
  generateSetAlgebra (countableGeneratingSet X)

theorem samples_countable (X : Type) [MeasurableSpace X] [CountablyGenerated X] :
    (samples X).Countable :=
  countable_generateSetAlgebra (countable_countableGeneratingSet X)

theorem samples_algebra (X : Type) [MeasurableSpace X] [CountablyGenerated X] :
    IsSetAlgebra (samples X) :=
  isSetAlgebra_generateSetAlgebra

theorem samples_pi (X : Type) [MeasurableSpace X] [CountablyGenerated X] :
    IsPiSystem (samples X) :=
  fun _ ha _ hb _ => (samples_algebra X).inter_mem ha hb

theorem samples_generate : generateFrom (samples X) = m := by
  rw [samples,generateFrom_generateSetAlgebra_eq,generateFrom_countableGeneratingSet]

theorem sample_meas {A : Set X} (ha : A ∈ samples X) : MeasurableSet A :=
  (samples_generate (X := X)).le _ (measurableSet_generateFrom ha)

theorem ext {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A ∈ samples X, μ A = ν A) : μ = ν := by
  apply Measure.ext
  refine MeasurableSpace.induction_on_inter (m := m) (C := fun A _ => μ A = ν A)
    samples_generate.symm (samples_pi X) (by simp) h ?_ ?_
  · intro A ha ih
    rw [measure_compl ha (measure_ne_top _ _),measure_compl ha (measure_ne_top _ _),
      h _ (samples_algebra X).univ_mem,ih]
  intro s hd hs ih
  rw [measure_iUnion hd hs,measure_iUnion hd hs]
  exact tsum_congr ih

theorem ae_ext [MeasurableSpace Y] {ρ : Measure Y} {μ ν : Y → Measure X}
    [∀ y, IsFiniteMeasure (μ y)] [∀ y, IsFiniteMeasure (ν y)]
    (h : ∀ A ∈ samples X, ∀ᵐ y ∂ρ, (μ y).real A = (ν y).real A) :
    ∀ᵐ y ∂ρ, μ y = ν y := by
  letI : Countable (samples X) := (samples_countable X).to_subtype
  filter_upwards [ae_all_iff.mpr fun A : samples X => h A.1 A.2] with y hy
  exact ext fun A ha => (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ _) (measure_ne_top _ _)).mp (hy ⟨A,ha⟩)

end Pythagorean.Components

