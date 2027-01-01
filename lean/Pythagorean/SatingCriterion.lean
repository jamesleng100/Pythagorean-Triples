import Pythagorean.SatingExists
import Pythagorean.SatingTests
import Pythagorean.JointCriterion

/-!
# Reduction to one phase for each surviving test on a sated system
-/

noncomputable section

namespace Pythagorean.Sating

open MeasureTheory Filter Relative Sieve Successive TopologicalSpace Joint

variable {P : Ultrafilter Five}

def SingleProblem (P : Ultrafilter Five) (G : Type) [CommGroup G] [MeasurableSpace G] : Prop :=
  ∀ B : System, B.Sated P → SingleTest B.T weights P G B.U

theorem System.mix (B : System) (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) :
    RatioMixing B.T weights P B.U := by
  have h := (hs.square_mixing B.closed).ratio B.closed.1
  exact fun f hf hz A ha j hj => (h f hf hz A ha j hj).mono_left hp

variable {G : Type} [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem factor_property (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (he : SingleProblem P G) : SquareFactorProperty weights P := by
  intro X _ _ _ n _ μ _ S _ hg
  letI : MetricSpace X := metrizableSpaceMetric X
  let A : System := {
    X := X, U := base S, μ := μ, T := S
    closed := Family.least_closed S secondFamily, ergodic := hg }
  obtain ⟨B,⟨e⟩,hb⟩ := exists_sated P A hs
  obtain ⟨F,hF⟩ := test_sequence B.closed.1 (he B hb)
  obtain ⟨Φ,hv,hc⟩ := hF.cancels
  refine ⟨base S,A.closed.1,hs.first_property hp hg,?_⟩
  exact SquareExtension.of_visible B.closed.1 e.mp
    (fun q => Eventually.of_forall (e.eqv q)) e.base e.law B.closed.2.1 (B.mix hs hp) hv hc

theorem partitionRegular_of_single (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (he : SingleProblem P G) : PartitionRegular :=
  partitionRegular_of_structure_squares hp hs (factor_property hs hp he)

theorem partitionRegular_of_all_single (hs : Cube.Structure)
    (he : ∀ P : Ultrafilter Five, (P : Filter Five) ≤ five → SingleProblem P G) :
    PartitionRegular :=
  partitionRegular_of_single hs (Ultrafilter.of_le five)
    (he (Ultrafilter.of five) (Ultrafilter.of_le five))

end Pythagorean.Sating

