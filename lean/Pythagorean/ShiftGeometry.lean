import Pythagorean.RemovalCylinder
import Pythagorean.GridShifts

/-!
# Encoding shifts by events that each ignore one coordinate

The additional index none stands for the zero homomorphism.
-/

noncomputable section

namespace Pythagorean.Faces.Shift

open Removal Finset
open scoped Classical

abbrev Point (I J T : Type) := Raw (Tuple I) (Option T) (Tuple J)

variable {I J T : Type} [Fintype T]

def coeff (F : T → Tuple J →+ Tuple I) (q : Option T) : Tuple J →+ Tuple I :=
  q.elim 0 F

def offset (F : T → Tuple J →+ Tuple I) (a : Option T → Tuple J) :=
  ∑ i, coeff F i (a i)

def read (F : T → Tuple J →+ Tuple I) (q : Option T)
    (b : Tuple I) (a : Option T → Tuple J) :=
  (b - offset F a) + coeff F q (∑ i, a i)

def accepts (F : T → Tuple J →+ Tuple I) (A : Set (Sample I)) (q : Option T) : Set (Point I J T) :=
  {p | (p.1,read F q p.2.1 p.2.2) ∈ A}

def exceptAt (q : Option T) := univ.erase q

theorem read_formula (F : T → Tuple J →+ Tuple I) (q : Option T)
    (b : Tuple I) (a : Option T → Tuple J) :
    read F q b a = b + ∑ i, (coeff F q (a i) - coeff F i (a i)) := by
  rw [read,offset,map_sum,sum_sub_distrib]
  abel

theorem ignores (F : T → Tuple J →+ Tuple I) (A : Set (Sample I)) (q : Option T) :
    Uses (exceptAt q) (accepts F A q) := by
  intro n b a c h
  have he : read F q b a = read F q b c := by
    rw [read_formula,read_formula]
    refine congrArg (b + ·) (sum_congr rfl ?_)
    intro i hi
    by_cases hh : i = q
    · subst i
      rw [sub_self,sub_self]
    rw [h i (mem_erase.mpr ⟨hh,hi⟩)]
  change (n,read F q b a) ∈ A ↔ (n,read F q b c) ∈ A
  rw [he]

def balance (a : T → Tuple J) (q : Option T) := q.elim (-∑ i, a i) a

theorem balance_sum (a : T → Tuple J) : ∑ q, balance a q = 0 := by
  simp [Fintype.sum_option,balance,Option.elim]

theorem balance_read (F : T → Tuple J →+ Tuple I) (q : Option T)
    (x : Tuple I) (a : T → Tuple J) :
    read F q (x + offset F (balance a)) (balance a) = x := by
  rw [read,add_sub_cancel_right,balance_sum,map_zero,add_zero]

theorem balance_unique (q : Option T) {a c : T → Tuple J}
    (h : ∀ i ∈ exceptAt q, balance a i = balance c i) : a = c := by
  have he : ∑ i ∈ exceptAt q, balance a i = ∑ i ∈ exceptAt q, balance c i := sum_congr rfl h
  have hh (v : T → Tuple J) : (∑ i ∈ exceptAt q, balance v i) + balance v q = 0 :=
    (sum_erase_add _ _ (mem_univ q)).trans (balance_sum v)
  have hq := hh a
  rw [he] at hq
  have ht := add_left_cancel (hq.trans (hh c).symm)
  funext i
  by_cases hi : some i = q
  · subst q
    exact ht
  exact h _ (mem_erase.mpr ⟨hi,mem_univ _⟩)

end Pythagorean.Faces.Shift

