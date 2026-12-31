import Pythagorean.ClassifyComplex
import Pythagorean.LineCriterion

/-!
# Partition regularity after the characteristic-zero scalar classification
-/

noncomputable section

namespace Pythagorean

open Sieve Commuting Filter Successive Labels Gaussian

theorem partitionRegular_of_prime_scalar {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : LinearCancellation)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], ScalarProblem (1 : D →* (ZMod p)ˣ) weights P)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], PrincipalLines (ZMod p))
    (hu₂ : PrincipalLines ℚ) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_linear hp ha hs
    (Local.rational_scalar hp (cancellation_of_inputs tail_estimate (fixed_of_linear ha).estimate)
      hr.rotation) hu₁ hu₂ had hr

end Pythagorean

