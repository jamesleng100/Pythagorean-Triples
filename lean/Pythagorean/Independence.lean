import Pythagorean.Opposite
import Pythagorean.Inverse

/-!
# Independence over the least relatively approximable factor
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Relative TopologicalSpace

variable {ι X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {S : Action μ} {w : ℕ → Weights} {u : ι → Weights} {P : Ultrafilter ι}

/-- The decomposition is tested on the opposite pair of each covering
    system. There is no relative approximation factor in this hypothesis. -/
def OppositeProperty (S : Action μ) (w : ℕ → Weights)
    (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {V : Type} [TopologicalSpace V] [CompactSpace V] [MetrizableSpace V]
    [MeasurableSpace V] [BorelSpace V] (ν : Measure V) [IsProbabilityMeasure ν]
    (T : Action ν) (π : V → X), MeasurePreserving π ν μ →
    (∀ q, ∀ᵐ v ∂ν, π (T.T q v) = S.T q (π v)) →
    ∀ (J : Joining ν) (h : WeightedLimit T u (P : Filter ι) J),
      PairDecomposition w π J h.pairAction

theorem OppositeProperty.first (h : OppositeProperty S w u P) :
    FirstProperty S u P (least S w) := by
  intro V _ _ _ _ _ ν _ T π hp he A ha
  obtain ⟨J,hJ,_⟩ := exists_weighted_joining T u P
  exact hJ.first_of_decomposition hp he (h ν T π hp he J hJ) ha

def LeastSquareProperty (w : ℕ → Weights) (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Action μ), (∀ a, Continuous (S.T a)) → Invariant.JointlyErgodic S.T μ →
    OppositeProperty S w u P ∧ Nonempty (SquareExtension (least S w) S u P)

theorem LeastSquareProperty.square (h : LeastSquareProperty w u P) :
    SquareFactorProperty u P := by
  intro X _ _ _ _ _ μ _ S hc he
  obtain ⟨ho,hs⟩ := h μ S hc he
  exact ⟨least S w,(least_closed S w).1,ho.first,hs⟩

theorem partitionRegular_of_least (hu : RespectsTriangles u P) (hp : PairProperty u P)
    (h : LeastSquareProperty w u P) : PartitionRegular :=
  partitionRegular_of_squares hu hp h.square

end Pythagorean
