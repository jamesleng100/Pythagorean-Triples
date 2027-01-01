import Pythagorean.DriftUniform
import Pythagorean.AnnulusCriterion

/-!
# Partition criterion after discharging the additive estimates
-/

noncomputable section

namespace Pythagorean

open Filter Sieve Successive Labels Gaussian Principal

theorem Cube.Structure.additive_lines (hs : Cube.Structure) : AdditiveLines :=
  Bands.OneScale.additive_lines hs.one_scale hs

theorem partitionRegular_of_structure_representation {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (hs : Cube.Structure)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_structure_annulus_representation hp hs hs.one_scale hr

end Pythagorean

