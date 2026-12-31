import Pythagorean.OldProbes
import Pythagorean.ProbeCoordinates

/-!
# Recentering the new row of probes

Index none is the old position. The selected dependent position
exchanges indices with none, and the other positions become probes.
-/

noncomputable section

namespace Pythagorean.Faces

abbrev Expanded (d s : ℕ) := Core d s ⊕ Fin s

namespace Expand

open Set Function

variable {d s : ℕ} {K : Type}

def old (x : Sample (Expanded d s)) : Probe d s := decode (x.1,x.2 ∘ Sum.inl)
def delta (j : Option (Fin s)) (x : Sample (Expanded d s)) : ℤ :=
  j.elim 0 fun l => x.2 (.inr l)
def valueAt (i : Fin d) (j : Option (Fin s)) (x : Sample (Expanded d s)) :=
  (old x).x i + delta j x

def place (i : Fin d) (j : Option (Fin s)) (x : Sample (Expanded d s)) : Probe d s :=
  {old x with x := update (old x).x i (valueAt i j x)}

def corner (i : Fin d) (j k : Option (Fin s)) (x : Sample (Expanded d s)) : Probe d s :=
  {place i j x with z := (old x).z + delta k x - delta j x}

def rotate (j : Option (Fin s)) := Equiv.swap j none

def recenter (i : Fin d) (j : Option (Fin s)) (x : Sample (Expanded d s)) : Probe d s :=
  {place i j x with a := update (old x).a i (fun l => valueAt i (rotate j (some l)) x)}

def positions (i : Fin d) (j : Option (Fin s)) := Probe.main ∘ place (s := s) i j

variable (i : Fin d) (j : Option (Fin s)) (x : Sample (Expanded d s))

theorem corner_same : corner i j j x = place i j x := by
  simp only [corner,add_sub_cancel_right]
  rfl

theorem hit_main : (place i j x).main = (recenter i j x).main := rfl

theorem keep {k : Fin d} (hk : k ≠ i) : Agree k (place i j x) (recenter i j x) :=
  ⟨rfl,rfl,rfl,(update_of_ne hk _ _).symm⟩

theorem hit_probe (l : Fin s) :
    Probe.test i l (recenter i j x) = positions i (rotate j (some l)) x := by
  simp only [Probe.test,recenter,place,positions,comp_apply,Probe.main,update_self,update_idem]

theorem hit_others (l : Option (Fin s)) :
    Probe.places i l (recenter i j x) = positions i (rotate j l) x := by
  cases l with
  | none =>
    rw [rotate,Equiv.swap_apply_right]
    rfl
  | some l => exact hit_probe i j x l

theorem hit_slide (l : Fin s) :
    Probe.slide i l (recenter i j x) = (corner i j (rotate j (some l)) x).main := by
  simp only [Probe.slide,recenter,place,corner,Probe.main,update_self,valueAt]
  congr 1
  abel

theorem independent_of_place (f : Sample (Variables d) → K) (hf : Omits (some i) f) :
    f ∘ positions (s := s) i j = f ∘ positions i none := by
  funext y
  apply omit_row (u := positions i j y) (v := positions i none y) hf rfl
  rintro (_|k) hk
  · rfl
  have ht : k ≠ i := fun he => hk (congrArg some he)
  simp only [positions,comp_apply,place,Probe.main,row,Option.elim,update_of_ne ht]

end Expand

end Pythagorean.Faces

