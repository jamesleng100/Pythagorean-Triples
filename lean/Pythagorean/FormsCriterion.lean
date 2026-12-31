import Pythagorean.ClassifyPrime
import Pythagorean.RationalCriterion

/-!
# Combining the linear-form inputs with the dynamical representation hypothesis
-/

noncomputable section

namespace Pythagorean

open Sieve Filter Successive Labels Gaussian

theorem partitionRegular_of_forms {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : LinearCancellation)
    (hl : ∀ p : ℕ, ∀ [Fact p.Prime], FieldLines p)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], PrincipalLines (ZMod p))
    (hu₂ : PrincipalLines ℚ) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_prime_scalar hp ha
    (fun p _ => Local.prime_scalar hp
      (cancellation_of_inputs tail_estimate (fixed_of_linear ha).estimate) hr.rotation (hl p))
    hu₁ hu₂ had hr

end Pythagorean

