import Pythagorean.FreezeIndex

/-!
# Reconstruction of all the variables from a row and the frozen coordinates
-/

noncomputable section

namespace Pythagorean.Faces.Site

open Function

variable {d s r : ℕ} {D e : ℤ} {j : Fin r} {z : Fin d → Fin 3}
  {t : DirectionsAt (Fin d)}

def restoreStep (e : ℤ) (w : Tuple (Frozen s j z)) (y : Tuple (Variables d)) (l : Fin r) :=
  if h : l = j then
    (y none + ∑ i : Fin d, w (.inl (.inl (some i)))) / e - w (.inl (.inl none))
  else w (.inr (.inl ⟨l,h⟩))

def restoreVec (D : ℤ) (t : DirectionsAt (Fin d))
    (w : Tuple (Frozen s j z)) (y : Tuple (Variables d)) (i : Fin d) : Axis :=
  restoreAt (z i) (directionMap (t i)) (fun l => w (.inr (.inr ⟨i,l⟩)))
    ((y (some i) - w (.inl (.inl (some i)))) / D)

def thaw (D e : ℤ) (t : DirectionsAt (Fin d)) (j : Fin r) (z : Fin d → Fin 3)
    (w : Tuple (Frozen s j z)) (y : Tuple (Variables d)) : Tuple (Site d s r)
  | .inl u => w (.inl u)
  | .inr (.inl l) => restoreStep e w y l
  | .inr (.inr (i,k)) => restoreVec D t w y i k

theorem restoreStep_at (he : e ≠ 0) (D : ℤ) (t : DirectionsAt (Fin d)) (j : Fin r)
    (z : Fin d → Fin 3) (x : Tuple (Site d s r)) (l : Fin r) :
    restoreStep e (freezeVars t j z x) (rowVars D e (atGrid t z) j x) l = step x l := by
  by_cases h : l = j
  · subst l
    rw [restoreStep,dif_pos rfl]
    change (e * (time x + step x j) - (∑ i, center x i) + (∑ i, center x i)) / e -
      time x = step x j
    rw [sub_add_cancel,Int.mul_ediv_cancel_left _ he,add_sub_cancel_left]
  rw [restoreStep,dif_neg h]
  rfl

theorem restoreVec_at (hD : D ≠ 0) (e : ℤ) (ht : BasisDirections t) (j : Fin r)
    (z : Fin d → Fin 3) (x : Tuple (Site d s r)) (i : Fin d) :
    restoreVec D t (freezeVars t j z x) (rowVars D e (atGrid t z) j x) i = vec x i := by
  change restoreAt (z i) (directionMap (t i)) (exceptAt (z i) (directionMap (t i)) (vec x i))
    ((center x i + D * directionMap (t i) (vec x i) (z i) - center x i) / D) = vec x i
  rw [add_sub_cancel_left,Int.mul_ediv_cancel_left _ hD]
  exact restore_direction (ht i) _ _

theorem thaw_after_freeze (hD : D ≠ 0) (he : e ≠ 0) (ht : BasisDirections t) (j : Fin r)
    (z : Fin d → Fin 3) (x : Tuple (Site d s r)) :
    thaw D e t j z (freezeVars t j z x) (rowVars D e (atGrid t z) j x) = x := by
  funext u
  rcases u with u|l|⟨i,k⟩
  · rfl
  · exact restoreStep_at he D t j z x l
  exact congrFun (restoreVec_at hD e ht j z x i) k

end Pythagorean.Faces.Site

