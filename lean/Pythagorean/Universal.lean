import Pythagorean.Extension

/-!
# Pair input and independence of a factor of the first coordinate

Both statements are about the sequence of weights, independently of
any finite colouring. Independence is formulated for pullbacks of events
from the original system, so the covering system need not be ergodic.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Reference

variable {ι X : Type} {B : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} {S : Action μ} {u : ι → Weights} {F : Filter ι}

def PairProperty (u : ι → Weights) (F : Filter ι) : Prop :=
  ∀ {V : Type} [TopologicalSpace V] [CompactSpace V] [TopologicalSpace.MetrizableSpace V]
    [n : MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) [IsProbabilityMeasure ν] (T : Action ν),
    ∃ M : MeasurableSpace V, M ≤ n ∧ PairLimit (m := n) T u F M

def FirstProperty (S : Action μ) (u : ι → Weights) (F : Filter ι)
    (B : MeasurableSpace X) : Prop :=
  letI : MeasurableSpace X := m
  ∀ {V : Type} [TopologicalSpace V] [CompactSpace V] [TopologicalSpace.MetrizableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    (ν : Measure V) [IsProbabilityMeasure ν] (T : Action ν) (π : V → X),
    MeasurePreserving π ν μ →
    (∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v)) →
    ∀ A : Set X, MeasurableSet[B] A → FirstLimit T u F (π ⁻¹' A)

variable [IsProbabilityMeasure μ] {r : ℕ} {C : X → Fin r}

def Reference.colourMeans (μ : Measure X) (B : MeasurableSpace X) (C : X → Fin r) :
    Fin r → X → ℝ :=
  letI : MeasurableSpace X := m
  fun i => μ[flag C i | B]

theorem Reference.colourMeans_spec (hB : B ≤ m) (hc : Measurable C) :
    Means μ B C (colourMeans μ B C) where
  measurable _ := stronglyMeasurable_condExp.measurable
  integrable _ := integrable_condExp
  integral i _ hE := (setIntegral_condExp hB (flag_integrable hc i) hE).symm

theorem Reference.colourMeans_nonneg (hB : B ≤ m) (hc : Measurable C) :
    ∀ᵐ x ∂μ, ∀ i, 0 ≤ colourMeans μ B C i x :=
  ae_all_iff.mpr fun i => (projection_bounds (ν := μ) hB hc i).mono fun _ h => h.1

omit [IsProbabilityMeasure μ] in
theorem FirstProperty.palette (h : FirstProperty S u F B)
    {V : Type} [TopologicalSpace V] [CompactSpace V] [TopologicalSpace.MetrizableSpace V]
    [MeasurableSpace V] [BorelSpace V] {ν : Measure V}
    [IsProbabilityMeasure ν] {T : Action ν} {π : V → X}
    (hp : MeasurePreserving π ν μ) (he : ∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v))
    {d : Fin r → X → ℝ} (hd : Means μ B C d) (I : Set (Fin r)) (δ : ℝ) :
    FirstLimit T u F (Reference.palette (fun i => d i ∘ π) I δ) :=
  h ν T π hp he (Reference.palette d I δ)
    (@measurable_palette X (Fin r) B _ d hd.measurable I δ)

end Pythagorean
