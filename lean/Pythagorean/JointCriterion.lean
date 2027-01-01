import Pythagorean.JointFirst
import Pythagorean.LabelExtension

/-!
# Partition regularity from cyclic structure and a single extension problem

The same second-leg family defines the least factor for each action.
The opposite-pair independence, pair bound, compact rotation tests and
finite-orbit kernel no longer occur in the dynamical hypothesis.
-/

noncomputable section

namespace Pythagorean.Joint

open Filter MeasureTheory Relative Sieve Successive TopologicalSpace

def ExtensionProblem (P : Ultrafilter Five) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Action μ), (∀ a, Continuous (S.T a)) → Invariant.JointlyErgodic S.T μ →
    Nonempty (LabelExtension (base S) S weights P)

variable {P : Ultrafilter Five}

theorem factor_property (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (he : ExtensionProblem P) : SquareFactorProperty weights P := by
  intro X _ _ _ n _ μ _ S hc hg
  obtain ⟨e⟩ := he μ S hc hg
  exact ⟨base S,(Family.least_closed S secondFamily).1,hs.first_property hp hg,
    e.square (transfer.mono hp) (hs.kernel hp)⟩

theorem partitionRegular_of_extension (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (he : ExtensionProblem P) : PartitionRegular :=
  partitionRegular_of_structure_squares hp hs (factor_property hs hp he)

theorem partitionRegular_of_all_extensions (hs : Cube.Structure)
    (he : ∀ P : Ultrafilter Five, (P : Filter Five) ≤ five → ExtensionProblem P) :
    PartitionRegular :=
  partitionRegular_of_extension hs (Ultrafilter.of_le five)
    (he (Ultrafilter.of five) (Ultrafilter.of_le five))

end Pythagorean.Joint

