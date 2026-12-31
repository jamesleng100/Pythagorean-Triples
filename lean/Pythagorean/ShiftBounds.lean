import Pythagorean.ShiftGeometry
import Pythagorean.ProbeCoordinates
import Pythagorean.ShiftBox

/-!
# Linear growth of the base point in the balanced experiment
-/

noncomputable section

namespace Pythagorean.Faces.Shift

open Finset
open scoped Classical

variable {I J T X : Type} [Fintype J] [Fintype T]

def unitVec (j : J) : Tuple J := fun k => if j = k then 1 else 0

theorem linear_formula (F : Tuple J →+ Tuple I) (x : Tuple J) (i : I) :
    F x i = ∑ j, x j * F (unitVec j) i := by
  have he : ∑ j, x j • unitVec j = x := by
    ext k
    simp only [Finset.sum_apply,Pi.smul_apply]
    simp [unitVec,zsmul_eq_mul]
  calc
    F x i = F (∑ j, x j • unitVec j) i := by rw [he]
    _ = _ := by
      rw [map_sum,Finset.sum_apply]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_zsmul,Pi.smul_apply,zsmul_eq_mul]

theorem linear_growth {S : ℕ → X → Prop} {f : X → Tuple J}
    (h : ∀ j, Grows S (fun x => f x j)) (F : Tuple J →+ Tuple I) (i : I) :
    Grows S (fun x => F (f x) i) := by
  rw [show (fun x => F (f x) i) = (fun x => ∑ j, f x j * F (unitVec j) i) from
    funext fun x => linear_formula F (f x) i]
  exact Grows.sum fun j => (h j).right_mul (F (unitVec j) i)

variable [Fintype I]

def valid (I J T : Type) [Fintype I] [Fintype J] (C n : ℕ)
    (p : Tuple I × (Option T → Tuple J)) :=
  p.1 ∈ cube I C n ∧ ∀ q, p.2 q ∈ cube J 1 n

theorem base_bound (C : ℕ) (F : T → Tuple J →+ Tuple I) :
    ∃ M : ℕ, ∀ n x a, valid I J T C n (x,a) → x + offset F a ∈ cube I (M+1) n := by
  have hx (i : I) : Grows (valid I J T C) (fun p => p.1 i) :=
    ⟨C,fun n _ hp => by simpa only [Nat.cast_mul] using mem_cube.mp hp.1 i⟩
  have ha (q : Option T) (j : J) : Grows (valid I J T C) (fun p => p.2 q j) :=
    ⟨1,fun n _ hp => by simpa using mem_cube.mp (hp.2 q) j⟩
  have ho (i : I) : Grows (valid I J T C) (fun p => offset F p.2 i) := by
    simp only [offset,Finset.sum_apply]
    exact Grows.sum fun q => linear_growth (f := fun p : Tuple I × (Option T → Tuple J) => p.2 q) (ha q) (coeff F q) i
  obtain ⟨M,hm⟩ := Grows.cube_bound (f := fun p : Tuple I × (Option T → Tuple J) =>
    p.1 + offset F p.2) (fun i => (hx i).plus (ho i))
  exact ⟨M,fun n x a hp => box_increase (Nat.le_succ M) (hm n (x,a) hp)⟩

end Pythagorean.Faces.Shift

