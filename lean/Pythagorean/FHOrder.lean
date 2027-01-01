import Pythagorean.FHThreshold

/-!
# Isolating the structure estimate needed at one order
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

/-- The threshold at one fixed moment index, for arbitrary accuracies.
Downstream arguments require only this single order. -/
def AtOrder (d : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → Available d ε

theorem of_inverse (hi : Scale.Inverse) (d : ℕ) : AtOrder d :=
  fun _ he => threshold hi d he

theorem order_two : AtOrder 1 := fun _ he => threshold_two he

end Pythagorean.Cube.FH
