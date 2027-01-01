import Pythagorean.CyclicPrimeCriterion
import Pythagorean.ProfilePrime

/-!
# Removing the local Fourier profiles from the partition criterion
-/

noncomputable section

namespace Pythagorean

open Filter Sieve Successive Labels Gaussian Principal

theorem partitionRegular_of_structure_and_representation {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (hs : Cube.Structure) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_prime_profiles hp hs (fun _ _ => hs.prime_profile Fact.out) had hr

end Pythagorean

