import Pythagorean.ProbeCoordinates
import Pythagorean.DenseImage
import Pythagorean.BoxOverlap

/-!
# Making the sum of the coordinates into a separate variable

The congruent dilations apply to this variable alone, with the
remaining coordinates and every probe position fixed.
-/

noncomputable section

namespace Pythagorean.Faces

open Function Filter Set SieveBox

variable {d s C : ℕ} {E : Set (Probe d s)}

def column (x : Tuple (Core d s)) := fun i => x (.inl (some i))

def sumPlace (d s : ℕ) : Core d s := .inl none

def addTotal (x : Tuple (Core d s)) :=
  update x (sumPlace d s) (x (sumPlace d s) + ∑ i, column x i)

def baseProbe (e : ℤ) (x : Sample (Core d s)) : Probe d s :=
  ⟨x.1,column x.2,e * x.2 (sumPlace d s) - ∑ i, column x.2 i,fun i j => x.2 (.inr (i,j))⟩

theorem column_update (x : Tuple (Core d s)) (a : ℤ) :
    column (update x (sumPlace d s) a) = column x := by
  funext i
  exact update_of_ne (by simp [sumPlace]) _ _

theorem base_probe_pre (e : ℕ) (x : Sample (Core d s)) :
    x ∈ pre (sumPlace d s) (baseProbe 1 ⁻¹' E) e ↔ baseProbe e x ∈ E := by
  change baseProbe 1 (x.1,timesAt (sumPlace d s) e x.2) ∈ E ↔ _
  have ha (y : Tuple (Core d s)) (a : ℤ) (i : Fin d) (j : Fin s) :
      update y (sumPlace d s) a (.inr (i,j)) = y (.inr (i,j)) :=
    update_of_ne (by simp [sumPlace]) _ _
  simp only [baseProbe,timesAt,column_update,ha,update_self,one_mul]

theorem total_inverse (x : Sample (Core d s)) :
    baseProbe 1 (relabelSample addTotal x) = decode x := by
  have ha (y : Tuple (Core d s)) (a : ℤ) (i : Fin d) (j : Fin s) :
      update y (sumPlace d s) a (.inr (i,j)) = y (.inr (i,j)) :=
    update_of_ne (by simp [sumPlace]) _ _
  simp only [baseProbe,relabelSample,addTotal,column_update,ha,update_self,one_mul,
    add_sub_cancel_right]
  rfl

theorem total_injective : Injective (addTotal (d := d) (s := s)) := by
  intro x y he
  have hh := congrArg (baseProbe 1) (show relabelSample addTotal (0,x) =
    relabelSample addTotal (0,y) from Prod.ext rfl he)
  rw [total_inverse,total_inverse] at hh
  funext u
  rcases u with (_|i)|⟨i,j⟩
  · exact congrArg Probe.z hh
  · exact congrArg (fun a => a.x i) hh
  exact congrArg (fun a => a.a i j) hh

theorem dense_total (he : ¬ Thin C (decode ⁻¹' E)) :
    ∃ L, ¬ Thin L (baseProbe 1 ⁻¹' E) := by
  refine large_under he addTotal ?_ total_injective rfl (by
    intro x hx
    change baseProbe 1 (relabelSample addTotal x) ∈ E
    rwa [total_inverse])
  intro k
  by_cases hk : k = sumPlace d s
  · subst k
    simp only [addTotal,update_self]
    exact (Grows.coordinate (I := Core d s) C _).plus
      (Grows.sum (f := fun i x => column x i) fun i => Grows.coordinate (I := Core d s) C (.inl (some i)))
  simp only [addTotal,update_of_ne hk]
  exact Grows.coordinate (I := Core d s) C k

theorem probe_overlap {p : ℕ} (hp : p.Prime) (m : ℕ) (he : ¬ Thin C (decode ⁻¹' E)) :
    ∃ l n L : ℕ, 0 < l ∧ l < n ∧ ¬ p ∣ n ∧ l ≡ n [MOD p^m] ∧
      ¬ Thin L (baseProbe l ⁻¹' E ∩ baseProbe n ⁻¹' E) := by
  obtain ⟨L,hL⟩ := dense_total he
  obtain ⟨l,n,hl,hn,hu,hc,hh⟩ := overlap (sumPlace d s) hp m hL
  refine ⟨l,n,L,hl,hn,hu,hc,fun ht => hh (ht.mono ?_)⟩
  intro x hx
  exact ⟨(base_probe_pre _ _).mp hx.1,(base_probe_pre _ _).mp hx.2⟩

end Pythagorean.Faces

