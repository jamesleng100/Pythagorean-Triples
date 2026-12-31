import Pythagorean.PrimeBlocks
import Pythagorean.ReverseFatou

/-!
# A concrete family of weights and the transfer of zero density

For the real coordinate we mix rectangles with integer offsets.
The long side moves with a product of prime powers. Each fixed
choice of outer parameters uses only finitely many rectangles.
-/

noncomputable section

namespace Pythagorean.Sieve

open Finset Filter Successive

abbrev Angle (l : ℕ) := AtPrime l → Fin (l+1)

def stretch (l : ℕ) (j : Angle l) : ℕ := ∏ p : AtPrime l, p.val ^ (j p).val

theorem stretch_pos (l : ℕ) (j : Angle l) : 0 < stretch l j :=
  prod_pos fun p _ => pow_pos (prime p).pos _

def offset (l : ℕ) (j : Angle l) : ℕ := (l+2)^3 * stretch l j

theorem far (l : ℕ) (j : Angle l) : (l+2)^3 ≤ offset l j :=
  Nat.le_mul_of_pos_right _ (stretch_pos l j)

theorem ordered (l : ℕ) (j : Angle l) : l+1 ≤ offset l j := by
  apply le_trans _ (far l j)
  exact (Nat.le_succ _).trans <| Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _

def weights : Five → Weights :=
  fun ⟨l,r,k,y,n⟩ => (levels r k y).law (offset l) (l+1) (ordered l) n

theorem fixed_box (l r k y) :
    GridBound (fun n => weights (l,r,k,y,n)) atTop :=
  (levels r k y).law_bound (offset l) (l+1) (ordered l)

theorem transfer : RespectsTriangles weights five :=
  RespectsTriangles.curry (Eventually.of_forall fun l =>
    RespectsTriangles.curry (Eventually.of_forall fun r =>
      RespectsTriangles.curry (Eventually.of_forall fun k =>
        RespectsTriangles.curry (Eventually.of_forall fun y => (fixed_box l r k y).respects))))

end Pythagorean.Sieve
