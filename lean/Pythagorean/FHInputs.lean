import Pythagorean.FHConclusion
import Pythagorean.HKFiniteIff

/-!
# Equivalent additive inverse inputs for the partition-regularity implication
-/

namespace Pythagorean

theorem partitionRegular_of_module_inverse (hi : Cube.Scale.ModuleInverse) : PartitionRegular :=
  partitionRegular_of_inverse (Cube.Scale.module_iff.mp hi)

theorem partitionRegular_of_finite_inverse (hi : Cube.Scale.FiniteInverse) : PartitionRegular :=
  partitionRegular_of_inverse (Cube.Scale.finite_iff.mp hi)

theorem positiveForm_of_finite_inverse (hi : Cube.Scale.FiniteInverse) : PositiveForm :=
  positiveForm_of_inverse (Cube.Scale.finite_iff.mp hi)

end Pythagorean
