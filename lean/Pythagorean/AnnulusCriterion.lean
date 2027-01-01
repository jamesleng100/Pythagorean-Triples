import Pythagorean.BandLines
import Pythagorean.CyclicLocalCriterion

/-!
# A partition criterion with a normalized one-scale input
-/

noncomputable section

namespace Pythagorean

open Filter Sieve Successive Labels Gaussian Principal

theorem partitionRegular_of_structure_annulus_representation {P : Ultrafilter Five}
    {w : ℕ → Weights} (hp : (P : Filter Five) ≤ five) (hs : Cube.Structure)
    (ha : Bands.OneScale) (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_structure_and_representation hp hs (ha.additive_lines hs) hr

end Pythagorean

