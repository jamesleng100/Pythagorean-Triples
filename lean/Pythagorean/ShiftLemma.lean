import Pythagorean.ShiftTransfer

/-!
# Simultaneous shifts for arbitrary finite families of lattice homomorphisms
-/

noncomputable section

namespace Pythagorean.Faces

open Removal MeasureTheory
open scoped Classical Pythagorean.Faces.Shift

theorem Shift.simultaneous {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    {C : ℕ} {A : Set (Sample I)} (ha : ¬ Thin C A) (F : T → Tuple J →+ Tuple I) :
    ¬ Thin (C+1) (Shift.shifts F A) := by
  obtain ⟨P,ε,hP,he,hf⟩ := Shift.frequent ha
  obtain ⟨M,hM⟩ := Shift.base_bound (C+1) F
  obtain ⟨μ,hμ⟩ := exists_limit P (Shift.draw (I := I) (J := J) (T := T) M)
  obtain ⟨ν,hν⟩ := exists_limit P (Shift.tie F C)
  have hv := Shift.tie_positive hν he hf
  exact Shift.config_dense hP hμ (Shift.draw_positive (F := F) (C := C) hM hμ hν hv)

theorem grid_shifts : GridShifts := by
  intro I J _ _ C A ha L
  let F := fun i : L => i.val
  have h := Shift.simultaneous ha F
  intro ht
  exact h (ht.mono fun _ hx f hf => hx ⟨f,hf⟩)

end Pythagorean.Faces

