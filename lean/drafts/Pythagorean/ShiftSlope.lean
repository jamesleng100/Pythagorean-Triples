import Pythagorean.ShiftMass
import Pythagorean.ShiftTiles

/-!
# The triangular law is uniformly bounded and has small first differences
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration Finset Filter
open scoped Topology ComplexConjugate

namespace Shift

variable {L d M : ℕ} [Fact M.Prime]

def row (d L : ℕ) (x : ZMod M) (i : ℕ) :=
  ∑ j : Fin L, if x = (d:ZMod M) * ((i:ZMod M) + j.val) then (1:ℂ) else 0

theorem row_bound (hd : (d:ZMod M) ≠ 0) (hL : L ≤ M) (x : ZMod M) (i : ℕ) :
    ‖row d L x i‖ ≤ 1 := by
  classical
  let p (j : Fin L) := x = (d:ZMod M) * ((i:ZMod M) + j.val)
  by_cases hp : ∃ j, p j
  · obtain ⟨j,hj⟩ := hp
    have hu (k : Fin L) (hk : p k) : k = j := by
      have ht : (k.val:ZMod M) = j.val :=
        add_left_cancel (mul_left_cancel₀ hd (hk.symm.trans hj))
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt (k.isLt.trans_le hL),
        ZMod.val_natCast_of_lt (j.isLt.trans_le hL)] using congrArg ZMod.val ht
    unfold row
    rw [sum_eq_single j]
    · simp [show x = _ from hj]
    · intro k hk h
      exact if_neg (fun he => h (hu k he))
    simp
  unfold row
  rw [sum_eq_zero (fun j _ => if_neg (fun h => hp ⟨j,h⟩))]
  simp

theorem step_mass (d L : ℕ) (x : ZMod M) :
    mass M (step d L) x = (M:ℂ) * (cmean fun i : Fin L => row d L x i.val) / L := by
  simp only [mass,cmean,row,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,step,Nat.cast_add,Tile]
  ring

theorem step_bound (hd : (d:ZMod M) ≠ 0) (hL : L ≤ M) (hp : 0 < L) (x : ZMod M) :
    ‖mass M (step d L) x‖ ≤ (M:ℝ)/L := by
  letI : NeZero L := ⟨hp.ne'⟩
  rw [step_mass,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Sieve.mean_bound fun _ => row_bound hd hL x _)) (Nat.cast_nonneg _)

theorem step_slope (hd : (d:ZMod M) ≠ 0) (hL : L ≤ M) (hp : 0 < L) (x : ZMod M) :
    ‖mass M (step d L) (x+(d:ZMod M)) - mass M (step d L) x‖ * M ≤ 2*((M:ℝ)/L)^2 := by
  let f := row d L (x+(d:ZMod M))
  have he (i : ℕ) : row d L x i = f (i+1) := by
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_add,Nat.cast_one,add_right_comm (i:ZMod M),mul_add _ _ 1,mul_one,
      add_left_inj]
  rw [step_mass,step_mass]
  simp_rw [he]
  rw [← sub_div,← mul_sub,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    norm_sub_rev]
  have ht := telescoping hp (f := f) (row_bound hd hL _)
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg M)) (Nat.cast_nonneg L))
    (Nat.cast_nonneg M)).trans_eq ?_
  ring

end Shift
end Pythagorean.Cube

