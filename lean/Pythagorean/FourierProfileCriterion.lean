import Pythagorean.ProfileCriterion
import Pythagorean.PrincipalAnalytic

/-!
# The remaining input from principal units is a scalar Fourier statement
-/

noncomputable section

namespace Pythagorean

open Filter Sieve Successive Labels Gaussian Commuting PrimeScale Principal

theorem partitionRegular_of_fourier_profiles {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : LinearCancellation) (hd : LineDetection)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], FourierProfile p)
    (hu₂ : FourierProfile 1) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_profiles hp ha hd (fun p _ => prime_profiles (hu₁ p))
    (rational_profiles hu₂) had hr

end Pythagorean

