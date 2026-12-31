import Pythagorean.DirectionGrid

/-!
# Inversion with some coordinates held fixed

The new free coordinate need not be in the projected lattice. The
fallback must preserve every other coordinate even in that case,
since the omission property is tested on the whole box.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Function

variable {A B C I : Type} [Nonempty A]

open Classical in
def restore (f : A → B) (g : A → C) (b : B) (c : C) :=
  if h : ∃ x, f x = b ∧ g x = c then h.choose else invFun f b

theorem restore_at {f : A → B} {g : A → C}
    (hi : ∀ x y, f x = f y → g x = g y → x = y) (x : A) :
    restore f g (f x) (g x) = x := by
  have h : ∃ y, f y = f x ∧ g y = g x := ⟨x,rfl,rfl⟩
  rw [restore,dif_pos h]
  exact hi _ x h.choose_spec.1 h.choose_spec.2

theorem restore_constant (f : A → B) (g : A → C) (b : B) (c : C) :
    f (restore f g b c) = f (invFun f b) := by
  unfold restore
  split
  next h =>
    exact h.choose_spec.1.trans (invFun_eq ⟨_,h.choose_spec.1⟩).symm
  next => rfl

def exceptAt (i : I) (f : A → I → B) (a : A) := fun j : {j // j ≠ i} => f a j.val

def restoreAt (i : I) (f : A → I → B) :=
  restore (exceptAt i f) (fun a => f a i)

theorem restore_inj {f : A → I → B} (hf : Injective f) (i : I) (a : A) :
    restoreAt i f (exceptAt i f a) (f a i) = a := by
  refine restore_at (fun x y h g => hf ?_) a
  funext j
  by_cases hj : j = i
  · subst j
    exact g
  exact congrFun h ⟨j,hj⟩

theorem restore_other {i j : I} (hj : j ≠ i) (f : A → I → B)
    (b : {k // k ≠ i} → B) (c c' : B) :
    f (restoreAt i f b c) j = f (restoreAt i f b c') j :=
  congrFun ((restore_constant (exceptAt i f) (fun a => f a i) b c).trans
    (restore_constant (exceptAt i f) (fun a => f a i) b c').symm) ⟨j,hj⟩

def directionMap (t : Fin 3 → Axis) (a : Axis) := fun i => ∑ j, t i j * a j

theorem direction_injective {t : Fin 3 → Axis} (ht : Lin3 (t 0) (t 1) (t 2)) :
    Injective (directionMap t) := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of t
  have hi : LinearIndependent ℤ t := by
    apply Fintype.linearIndependent_iff.mpr
    intro z h i
    rw [Fin.sum_univ_three] at h
    obtain ⟨ha,hb,hc⟩ := ht _ _ _ h
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> assumption
  have hc : LinearIndependent ℤ A.col := Matrix.linearIndependent_col_iff_row.mpr hi
  exact Matrix.mulVec_injective_iff.mpr hc

theorem restore_direction {t : Fin 3 → Axis} (ht : Lin3 (t 0) (t 1) (t 2))
    (i : Fin 3) (a : Axis) :
    restoreAt i (directionMap t) (exceptAt i (directionMap t) a) (directionMap t a i) = a :=
  restore_inj (direction_injective ht) i a

end Pythagorean.Faces

