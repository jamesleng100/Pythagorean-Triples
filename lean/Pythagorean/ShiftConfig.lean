import Pythagorean.ShiftMarginal
import Pythagorean.ShiftFrequency

/-!
# Recovering a configuration and bounding its multiplicity
-/

noncomputable section

namespace Pythagorean.Faces.Shift

open Concentration
open scoped Classical

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] {M C n : ℕ}

def shifts (F : T → Tuple J →+ Tuple I) (A : Set (Sample I)) :=
  {p : Sample (I ⊕ J) | ∀ i, shiftRow (F i) p ∈ A}

def directions (y : Full I J T M n) (q : Option T) := (y.2 q).val

def Records (F : T → Tuple J →+ Tuple I)
    (y : Full I J T M n) (p : Config I J T C n) :=
  p.1.val ∘ Sum.inl = y.1.val - offset F (directions y) ∧
    p.1.val ∘ Sum.inr = ∑ q, directions y q ∧
    ∀ i, p.2 i = y.2 (some i)

theorem records_unique (F : T → Tuple J →+ Tuple I) (y y' : Full I J T M n)
    (p : Config I J T C n) (h : Records F y p) (h' : Records F y' p) : y = y' := by
  have he (i : T) := (h.2.2 i).symm.trans (h'.2.2 i)
  have hs := h.2.1.symm.trans h'.2.1
  have hd (i : T) : directions y (some i) = directions y' (some i) :=
    congrArg Subtype.val (he i)
  simp only [Fintype.sum_option,hd] at hs
  have ha : y.2 = y'.2 := funext fun i => by
    cases i with
    | none => exact Subtype.ext (add_right_cancel hs)
    | some j => exact he j
  have hx := h.1.symm.trans h'.1
  have ha' : directions y = directions y' := by unfold directions; rw [ha]
  rw [ha',sub_eq_add_neg,sub_eq_add_neg] at hx
  exact Prod.ext (Subtype.ext (add_right_cancel hx)) ha

theorem record_hits (F : T → Tuple J →+ Tuple I) (A : Set (Sample I))
    (y : Full I J T M n) (hy : draw M n y ∈ ⋂ q, accepts F (clipped C A) q) :
    ∃ p : Config I J T C n, (n,p.1.val) ∈ shifts F A ∧ Records F y p := by
  let x := y.1.val - offset F (directions y)
  let h := ∑ q, directions y q
  have he (q : Option T) : (n,x + coeff F q h) ∈ clipped C A := Set.mem_iInter.mp hy q
  have hx : x ∈ cube I C n := by
    have hn : x + coeff F none h ∈ cube I C n := (he none).1
    simpa [coeff,Option.elim] using hn
  have hh : h ∈ cube J 1 n := sum_range y.2
  have hb : Sum.elim x h ∈ cube (I ⊕ J) (C+1) n := by
    apply mem_cube.mpr
    rintro (i|j)
    · exact mem_cube.mp (box_increase (Nat.le_succ C) hx) i
    exact mem_cube.mp (box_increase (Nat.succ_pos C) hh) j
  refine ⟨(⟨_,hb⟩,fun i => y.2 (some i)),?_,rfl,rfl,fun _ => rfl⟩
  intro i
  exact (he (some i)).2

set_option maxHeartbeats 800000 in
theorem compare_config (F : T → Tuple J →+ Tuple I) (A : Set (Sample I)) (M C n : ℕ) :
    avg (fun y => flag (draw M n y ∈ ⋂ q, accepts F (clipped C A) q)) ≤
      configCost I J T C * occurrence (C+1) (shifts F A) n := by
  have he := compare_averages (X := Full I J T M n) (Y := Config I J T C n)
    (fun y => draw M n y ∈ ⋂ q, accepts F (clipped C A) q)
    (fun p : Config I J T C n => (n,p.1.val) ∈ shifts F A)
    (Records F) (config_size I J T M C n)
    (record_hits F A) (records_unique F)
  rw [avg_first (Y := T → Big J T n)
    (fun x : Box (I ⊕ J) (C+1) n => flag ((n,x.val) ∈ shifts F A))] at he
  exact he

end Pythagorean.Faces.Shift

