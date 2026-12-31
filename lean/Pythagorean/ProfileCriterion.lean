import Pythagorean.PrincipalCriterion
import Pythagorean.PrincipalCosetAtoms
import Pythagorean.PrincipalImprove
import Pythagorean.PrincipalDiffuse

/-!
# From arithmetic profiles and a representation to the finite-colour assertion
-/

noncomputable section

namespace Pythagorean

open Filter Sieve Successive Labels Gaussian Commuting PrimeScale Principal

theorem partitionRegular_of_profiles {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : LinearCancellation)
    (hd : LineDetection)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], Profiles (Principal.models (ZMod p)))
    (hu₂ : Profiles (Principal.models ℚ)) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_principal hp ha
    (fun p _ => diffuse_principal (coset_atoms hd) (improvement (hu₁ p)))
    (diffuse_principal (coset_atoms hd) (improvement hu₂)) had hr

end Pythagorean

