import Pythagorean.ShiftSizes

/-!
# Dominating every proper marginal

Fill the ignored position with a fresh independent direction. The
original balanced sample and that direction can both be recovered.
-/

noncomputable section

namespace Pythagorean.Faces.Shift

open Finset Removal Concentration Function
open scoped Classical

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] {M C n : ℕ}
    {F : T → Tuple J →+ Tuple I}

def Fits (C M : ℕ) (F : T → Tuple J →+ Tuple I) :=
  ∀ n x a, valid I J T (C+1) n (x,a) → x + offset F a ∈ cube I (M+1) n

def draw (M n : ℕ) (p : Full I J T M n) : Point I J T :=
  (n,p.1.val,fun q => (p.2 q).val)

def tie (F : T → Tuple J →+ Tuple I) (C n : ℕ) (p : Tied I J T C n) : Point I J T :=
  (n,p.1.val + offset F (balanced p.2),balanced p.2)

theorem tie_event (F : T → Tuple J →+ Tuple I) (A : Set (Sample I)) (p : Tied I J T C n) :
    tie F C n p ∈ ⋂ q, accepts F A q ↔ (n,p.1.val) ∈ A := by
  rw [Set.mem_iInter]
  have he (q : Option T) : tie F C n p ∈ accepts F A q ↔ (n,p.1.val) ∈ A := by
    change (n,read F q (p.1.val + offset F (balanced p.2)) (balanced p.2)) ∈ A ↔ _
    rw [balanced,balance_read]
  exact ⟨fun h => (he none).mp (h none),fun h q => (he q).mpr h⟩

def Encodes (F : T → Tuple J →+ Tuple I) (q : Option T)
    (p : Tied I J T C n × Big J T n) (y : Full I J T M n) :=
  y.1.val = p.1.1.val + offset F (balanced p.1.2) ∧ y.2 q = p.2 ∧
    ∀ i ∈ exceptAt q, (y.2 i).val = balanced p.1.2 i

theorem fill (hf : Fits C M F) (q : Option T) (p : Tied I J T C n × Big J T n) :
    ∃ y : Full I J T M n, Encodes F q p y := by
  let a := fun i => (⟨balanced p.1.2 i,balanced_box p.1.2 i⟩ : Big J T n)
  have hb := hf n p.1.1.val (balanced p.1.2) ⟨p.1.1.property,fun i => full_box (a i)⟩
  refine ⟨(⟨_,hb⟩,update a q p.2),rfl,?_,fun i hi => ?_⟩
  · change update a q p.2 q = p.2
    rw [update_self]
  change (update a q p.2 i).val = _
  rw [update_of_ne (mem_erase.mp hi).1]
  rfl

theorem encode_unique (F : T → Tuple J →+ Tuple I) (q : Option T)
    (p p' : Tied I J T C n × Big J T n) (y : Full I J T M n)
    (h : Encodes F q p y) (h' : Encodes F q p' y) : p = p' := by
  have ha : p.1.2 = p'.1.2 := by
    have he := balance_unique q (a := fun i => (p.1.2 i).val) (c := fun i => (p'.1.2 i).val)
      (fun i hi => (h.2.2 i hi).symm.trans (h'.2.2 i hi))
    exact funext fun i => Subtype.ext (congrFun he i)
  have hx := h.1.symm.trans h'.1
  rw [ha] at hx
  exact Prod.ext (Prod.ext (Subtype.ext (add_right_cancel hx)) ha) (h.2.1.symm.trans h'.2.1)

set_option maxHeartbeats 800000 in
theorem compare_marginal (hf : Fits C M F) (n : ℕ) (q : Option T) {U : Set (Point I J T)}
    (hu : Uses (exceptAt q) U) :
    avg (fun p => flag (tie F C n p ∈ U)) ≤
      marginalCost I J T M * avg (fun y => flag (draw M n y ∈ U)) := by
  rw [← avg_first (Y := Big J T n) (fun p => flag (tie F C n p ∈ U))]
  refine compare_averages (X := Tied I J T C n × Big J T n) (Y := Full I J T M n)
    (fun p => tie F C n p.1 ∈ U) (fun y => draw M n y ∈ U)
    (Encodes F q) (marginal_size I J T M C n) ?_ (encode_unique F q)
  intro p hp
  obtain ⟨y,hy⟩ := fill hf q p
  refine ⟨y,?_,hy⟩
  change (n,y.1.val,fun i => (y.2 i).val) ∈ U
  rw [hy.1]
  exact (hu _ _ _ _ hy.2.2).mpr hp

end Pythagorean.Faces.Shift

