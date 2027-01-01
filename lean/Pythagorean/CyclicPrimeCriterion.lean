import Pythagorean.CubeCriterion
import Pythagorean.LocalRational

/-!
# Only the positive-characteristic profiles remain among the local inputs
-/

noncomputable section

namespace Pythagorean

open Filter Sieve Successive Labels Gaussian Principal

theorem partitionRegular_of_prime_profiles {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (hs : Cube.Structure)
    (hu : ∀ p : ℕ, ∀ [Fact p.Prime], FourierProfile p) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_cyclic_structure hp hs hu hs.rational_profile had hr

end Pythagorean

