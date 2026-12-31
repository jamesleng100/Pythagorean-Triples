import Pythagorean.ShiftLemma
import Pythagorean.GridShiftCriterion

/-!
# Discharging the face hypothesis of the finite-colour criterion
-/

noncomputable section

namespace Pythagorean

open Filter Sieve Successive Labels Gaussian Commuting PrimeScale

theorem Faces.field_input (p : ℕ) [Fact p.Prime] : Faces.FieldInput p :=
  Faces.field_of_grid_shifts Faces.grid_shifts p

theorem partitionRegular_of_principal {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : LinearCancellation)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], DiffusePrincipal (ZMod p))
    (hu₂ : DiffusePrincipal ℚ) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_grid_shifts hp ha Faces.grid_shifts hu₁ hu₂ had hr

end Pythagorean

