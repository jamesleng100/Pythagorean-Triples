import Pythagorean.ProbePositions
import Pythagorean.DenseImage

/-!
# Recording enough coordinates to undo the change of probes
-/

noncomputable section

namespace Pythagorean.Faces.Expand

open Set Function

variable {d s : ℕ}

def record (i : Fin d) (j : Option (Fin s)) (x : Tuple (Expanded d s)) : Tuple (Core d s)
  | .inl none => x (.inl (.inl none))
  | .inl (some k) => (recenter i j (0,x)).x k
  | .inr (k,l) => (recenter i j (0,x)).a k l

def spare (i : Fin d) (x : Tuple (Expanded d s)) : Tuple (Fin s) :=
  fun l => x (.inl (.inr (i,l)))

theorem decode_relabel (i : Fin d) (j : Option (Fin s)) (x : Sample (Expanded d s)) :
    decode (relabelSample (record i j) x) = recenter i j x := rfl

def readPlace (i : Fin d) (x : Tuple (Core d s)) (j : Option (Fin s)) :=
  j.elim (x (.inl (some i))) fun l => x (.inr (i,l))

theorem read_position (i : Fin d) (j l : Option (Fin s)) (x : Tuple (Expanded d s)) :
    readPlace i (record i j x) l = valueAt i (rotate j l) (0,x) := by
  cases l with
  | none =>
    rw [rotate,Equiv.swap_apply_right]
    change update (old (0,x)).x i (valueAt i j (0,x)) i = _
    rw [update_self]
  | some k =>
    change update (old (0,x)).a i (fun n => valueAt i (rotate j (some n)) (0,x)) i k = _
    rw [update_self]

theorem encode_injective (i : Fin d) (j : Option (Fin s)) (x y : Tuple (Expanded d s))
    (ha : spare i x = spare i y) (he : record i j x = record i j y) : x = y := by
  have hh (l : Option (Fin s)) : valueAt i l (0,x) = valueAt i l (0,y) := by
    obtain ⟨k,rfl⟩ := (rotate j).surjective l
    rw [← read_position,← read_position,he]
  have hx : (old (0,x)).x i = (old (0,y)).x i := by
    simpa only [valueAt,delta,Option.elim,add_zero] using hh none
  funext a
  rcases a with ((_ | k) | ⟨k,l⟩) | l
  · exact congrFun he (.inl none)
  · by_cases hk : k = i
    · subst k
      exact hx
    have ht := congrFun he (.inl (some k))
    simpa only [record,recenter,place,update_of_ne hk,old,decode,comp_apply] using ht
  · by_cases hk : k = i
    · subst k
      exact congrFun ha l
    have ht := congrFun he (.inr (k,l))
    simpa only [record,recenter,place,update_of_ne hk,old,decode,comp_apply] using ht
  have ht := hh (some l)
  rw [valueAt,valueAt,hx] at ht
  exact add_left_cancel ht

end Pythagorean.Faces.Expand

