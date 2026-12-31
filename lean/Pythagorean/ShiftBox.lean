import Pythagorean.FreezeCube
import Pythagorean.ShiftComparison

/-!
# Box sizes at two comparable scales
-/

noncomputable section

namespace Pythagorean.Faces.Shift

open Finset
open scoped Classical

abbrev Box (I : Type) [Fintype I] (C n : ℕ) := ↥(cube I C n)

scoped instance box_nonempty (I : Type) [Fintype I] (C n : ℕ) : Nonempty (Box I C n) :=
  let h := cube_nonempty I C n
  ⟨⟨h.choose,h.choose_spec⟩⟩

def volume (I : Type) [Fintype I] (C : ℕ) := (2*(C:ℝ)+1)^Fintype.card I

variable {I : Type} [Fintype I] {C D d n : ℕ}

theorem volume_pos (I : Type) [Fintype I] (C : ℕ) : 0 < volume I C := by
  unfold volume
  positivity

theorem box_upper (I : Type) [Fintype I] (C n : ℕ) :
    (Fintype.card (Box I C n) : ℝ) ≤ volume I C * total I n := by
  rw [show Fintype.card (Box I C n) = (cube I C n).card from Fintype.card_coe _]
  exact cube_estimate I C n

theorem box_lower (I : Type) [Fintype I] (n : ℕ) (h : 1 ≤ C) :
    total I n ≤ (Fintype.card (Box I C n) : ℝ) := by
  have hc : (Icc (-(↑(C*n:ℕ):ℤ)) (C*n:ℕ)).card = 2*(C*n)+1 := by
    rw [Int.card_Icc]
    omega
  rw [show Fintype.card (Box I C n) = (cube I C n).card from Fintype.card_coe _,
    cube,Fintype.card_piFinset,prod_const,card_univ,hc,total]
  have hh : n + 1 ≤ 2 * (C*n) + 1 := by
    have := Nat.mul_le_mul_right n h
    omega
  exact_mod_cast Nat.pow_le_pow_left hh (Fintype.card I)

theorem box_increase {x : Tuple I} (h : C ≤ D) (hx : x ∈ cube I C n) :
    x ∈ cube I D n :=
  mem_cube.mpr fun i => (mem_cube.mp hx i).trans (by exact_mod_cast Nat.mul_le_mul_right n h)

def scale (d n : ℕ) := n / (d*d)

theorem scaled_lower (I : Type) [Fintype I] (n : ℕ) (hd : 1 ≤ d) :
    total I n ≤ ((d:ℝ)*d)^Fintype.card I * (Fintype.card (Box I d (scale d n)) : ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (box_lower I (scale d n) hd) (by positivity))
  have hh : n + 1 ≤ d*d*(scale d n + 1) := by
    apply Nat.succ_le_of_lt
    rw [scale,mul_add,mul_one]
    have hl := Nat.mod_lt n (show 0 < d*d by positivity)
    have he := Nat.mod_add_div n (d*d)
    omega
  rw [total,total,← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left hh (Fintype.card I)

end Pythagorean.Faces.Shift

