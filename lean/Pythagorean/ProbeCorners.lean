import Pythagorean.Recenter
import Pythagorean.GridShifts

/-!
# The finite list of corner shifts used for one probe row
-/

noncomputable section

namespace Pythagorean.Faces.Expand

open Set Function Filter

variable {d s C : ℕ} {E : Set (Probe d s)}

def component (j : Option (Fin s)) (x : Tuple (Fin s)) := j.elim 0 x

theorem component_add (j : Option (Fin s)) (x y : Tuple (Fin s)) :
    component j (x+y) = component j x + component j y := by
  cases j <;> simp [component]

theorem component_zero (j : Option (Fin s)) : component j 0 = 0 := by
  cases j <;> rfl

def increments (i : Fin d) (j k : Option (Fin s)) (x : Tuple (Fin s)) : Tuple (Core d s)
  | .inl none => component k x - component j x
  | .inl (some l) => if l = i then component j x else 0
  | .inr _ => 0

def moving (i : Fin d) (j k : Option (Fin s)) : Tuple (Fin s) →+ Tuple (Core d s) where
  toFun := increments i j k
  map_zero' := by
    funext u
    rcases u with (_|l)|p <;> simp [increments,component_zero]
  map_add' := by
    intro a b
    funext u
    rcases u with (_|l)|p
    · simp only [increments,component_add,Pi.add_apply]
      abel
    · by_cases hl : l = i <;> simp [increments,component_add,hl]
    rfl

theorem shift_corner (i : Fin d) (j k : Option (Fin s)) (x : Sample (Expanded d s)) :
    decode (shiftRow (moving i j k) x) = corner i j k x := by
  have hx : (fun l => (old x).x l + if l = i then delta j x else 0) =
      update (old x).x i (valueAt i j x) := by
    funext l
    by_cases hl : l = i <;> simp [hl,valueAt]
  have hz : (old x).z + (delta k x - delta j x) =
      (old x).z + delta k x - delta j x := by abel
  change (⟨x.1,fun l => (old x).x l + if l = i then delta j x else 0,
    (old x).z + (delta k x - delta j x),fun m n => (old x).a m n + 0⟩ : Probe d s) = _
  simp only [hx,hz,add_zero] <;> rfl

theorem corners (h : GridShifts) (ha : ¬ Thin C (decode ⁻¹' E)) (i : Fin d) :
    ∃ Q : Ultrafilter (Sample (Expanded d s)), (Q : Filter (Sample (Expanded d s))) ≤ typical (Expanded d s) (C+1) ∧
      conditions E i ∈ Q := by
  obtain ⟨Q,hq,he⟩ := GridShifts.sample h (Fin s) ha
  refine ⟨Q,hq,?_⟩
  change ∀ᶠ x in (Q : Filter (Sample (Expanded d s))), ∀ j k, corner i j k x ∈ E
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  filter_upwards [he (moving i j k)] with x hx
  rw [← shift_corner]
  exact hx

end Pythagorean.Faces.Expand

