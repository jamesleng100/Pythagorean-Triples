import Pythagorean.ExtractPair
import Pythagorean.Statement

/-!
# Reduction of partition regularity to the cyclic structure theorem

The analytic input is stated in CubeStructure. The pair criterion,
including the choice of the transport and both labels, is proved here.
-/

namespace Pythagorean

open Filter Sating Successive

theorem Lines.pair_problem (hs : Cube.Structure) {P : Ultrafilter Five}
    (hp : (P : Filter Five) ≤ five) : Lines.PairProblem P := by
  intro A hc f hf _ hb ht
  letI : Nonempty A.X := Codes.system_nonempty A
  obtain ⟨l⟩ := Codes.library_exists A hs hp hc
  exact l.pair hs hp hc hf hb ht

theorem partitionRegular_of_structure (hs : Cube.Structure) : PartitionRegular :=
  Lines.partitionRegular_of_all_pairs hs fun _ hp => Lines.pair_problem hs hp

theorem positiveForm_of_structure (hs : Cube.Structure) : PositiveForm :=
  partitionRegular_iff_positive.mp (partitionRegular_of_structure hs)

end Pythagorean

