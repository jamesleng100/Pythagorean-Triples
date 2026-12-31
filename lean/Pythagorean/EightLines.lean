import Pythagorean.GaussianResidue
import Pythagorean.ArithRelation

/-!
# The four linear factors in each of two distinct dilations
-/

noncomputable section

namespace Pythagorean.Gaussian

inductive Slot
  | x
  | y
  | minus
  | plus
  deriving DecidableEq

def positive (a : ℤ) := posNat a.toNat

def radius (z : Lattice) := positive (normSq z)

namespace Turn

open Slot

variable {p : ℕ} (t : Turn p)

def line (j : Slot) (z : Lattice) : ℤ := match j with
  | .x => (t.apply z).1
  | .y => (t.apply z).2
  | .minus => (t.apply z).1 - (t.apply z).2
  | .plus => (t.apply z).1 + (t.apply z).2

def input (j : Slot) (z : Lattice) := positive (t.line j z)

def sector (N : ℕ) (z : Lattice) :=
  0 < (t.apply z).2 ∧ (t.apply z).2 < (t.apply z).1 ∧ (t.apply z).1 ≤ N

variable {z : Lattice} {a : Param}

theorem shape_sector {N : ℕ} (ha : a ∈ triangle N) (h : location a = t.apply z) :
    t.sector N z := by
  simp only [sector,← h,location]
  exact ⟨by exact_mod_cast a.hn,by exact_mod_cast a.hnm,by exact_mod_cast (mem_triangle a N).mp ha⟩

theorem shape_inputs (h : location a = t.apply z) :
    t.input x z = posNat a.m ∧ t.input y z = posNat a.n ∧
    t.input minus z = posNat (a.m-a.n) ∧ t.input plus z = posNat (a.m+a.n) := by
  simp only [input,positive,line,← h,location,Int.toNat_natCast,← Nat.cast_sub a.hnm.le,
    ← Nat.cast_add,and_self]

theorem shape_radius (h : location a = t.apply z) :
    posNat a.third = posNat p * radius z := by
  have hh : (a.third:ℤ) = p * normSq z := by
    rw [← t.norm_apply,← h,location,normSq,Param.third]
    push_cast
    rfl
  have hn : 0 < normSq z := pos_of_mul_pos_right
    (hh ▸ (by exact_mod_cast a.third_pos : (0:ℤ) < a.third)) (by positivity)
  have he : a.third = p*(normSq z).toNat := by
    rw [← Int.toNat_of_nonneg hn.le] at hh
    exact_mod_cast hh
  rw [he,posNat_mul t.prime.pos (by omega : 0 < (normSq z).toNat)]
  rfl

theorem shape_product (h : location a = t.apply z) :
    posNat a.first = posNat 2 * t.input x z * t.input y z ∧
    posNat a.second = t.input minus z * t.input plus z ∧
    posNat a.third = posNat p * radius z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := t.shape_inputs h
  refine ⟨?_,?_,t.shape_radius h⟩
  · have hm := a.hn.trans a.hnm
    rw [Param.first,h₁,h₂,posNat_mul (by positivity) a.hn,posNat_mul (by decide) hm]
  · rw [Param.second,Nat.sq_sub_sq,mul_comm,h₃,h₄,
      posNat_mul (Nat.sub_pos_of_lt a.hnm) (Nat.add_pos_right _ a.hn)]

end Turn

end Pythagorean.Gaussian

