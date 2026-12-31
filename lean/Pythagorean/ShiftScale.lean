import Pythagorean.ShiftBounds

/-!
# Direction lengths in the two experiments
-/

noncomputable section

namespace Pythagorean.Faces.Shift

open Finset
open scoped Classical

variable {J T R : Type} [Fintype J] [Fintype T] [Fintype R] {n D : ℕ}

def count (T : Type) [Fintype T] := Fintype.card (Option T)

theorem count_pos (T : Type) [Fintype T] : 1 ≤ count T := Fintype.card_pos

theorem room (T : Type) [Fintype T] (n : ℕ) :
    count T * (count T * scale (count T) n) ≤ n := by
  rw [← mul_assoc]
  exact Nat.mul_div_le _ _

theorem sum_box {a : R → Tuple J} (ha : ∀ r, a r ∈ cube J D n) (j : J) :
    |(∑ r, a r) j| ≤ (Fintype.card R * (D*n) : ℕ) := by
  rw [Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun r _ => mem_cube.mp (ha r) j)).trans_eq ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]

abbrev Small (J T : Type) [Fintype J] [Fintype T] (n : ℕ) :=
  Box J 1 (scale (count T) n)

abbrev Big (J T : Type) [Fintype J] [Fintype T] (n : ℕ) :=
  Box J (count T) (scale (count T) n)

def balanced (a : T → Small J T n) := balance (fun i => (a i).val)

theorem balanced_box (a : T → Small J T n) (q : Option T) :
    balanced a q ∈ cube J (count T) (scale (count T) n) := by
  cases q with
  | none =>
    apply mem_cube.mpr
    intro j
    change |(-(∑ i, (a i).val)) j| ≤ _
    rw [Pi.neg_apply,abs_neg]
    refine (sum_box (a := fun i => (a i).val) (fun i => (a i).property) j).trans ?_
    rw [one_mul]
    exact_mod_cast Nat.mul_le_mul_right (scale (count T) n)
      (show Fintype.card T ≤ count T by simp [count])
  | some i => exact box_increase (count_pos _) (a i).property

theorem full_box (v : Big J T n) : v.val ∈ cube J 1 n := by
  refine mem_cube.mpr fun j => (mem_cube.mp v.property j).trans ?_
  have h := Nat.mul_le_mul_right (count T * scale (count T) n) (count_pos T)
  rw [one_mul] at h ⊢
  exact_mod_cast h.trans (room T n)

theorem sum_range (a : Option T → Big J T n) : (∑ q, (a q).val) ∈ cube J 1 n := by
  apply mem_cube.mpr
  intro j
  refine (sum_box (a := fun q => (a q).val) (fun q => (a q).property) j).trans ?_
  rw [one_mul]
  exact_mod_cast room T n

end Pythagorean.Faces.Shift

