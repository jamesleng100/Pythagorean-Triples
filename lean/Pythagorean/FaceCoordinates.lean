import Pythagorean.Sampling
import Pythagorean.ShiftDilation
import Pythagorean.RecoverFiber

/-!
# The sampling variables of the face argument

The first block stores X, T and the probes. The other coordinates
are one t per output and three independent integer shifts per axis.
-/

noncomputable section

namespace Pythagorean.Faces

abbrev Core (d s : ℕ) := Variables d ⊕ (Fin d × Fin s)
abbrev ExtraVars (d r : ℕ) := Fin r ⊕ (Fin d × Fin 3)
abbrev Site (d s r : ℕ) := Core d s ⊕ ExtraVars d r

variable {d s r : ℕ}

def decode (u : Sample (Core d s)) : Probe d s :=
  ⟨u.1,fun i => u.2 (.inl (some i)),u.2 (.inl none),fun i j => u.2 (.inr (i,j))⟩

namespace Site

open Function

def base (x : Tuple (Site d s r)) : Tuple (Core d s) := x ∘ Sum.inl
def center (x : Tuple (Site d s r)) : Tuple (Fin d) := fun i => x (.inl (.inl (some i)))
def time (x : Tuple (Site d s r)) := x (.inl (.inl none))
def step (x : Tuple (Site d s r)) (j : Fin r) := x (.inr (.inl j))
def vec (x : Tuple (Site d s r)) (i : Fin d) : Axis := fun k => x (.inr (.inr (i,k)))

def last (e : ℤ) (x : Tuple (Site d s r)) (j : Fin r) :=
  e * (time x + step x j) - ∑ i, center x i

def fixed (e : ℤ) (u : Sample (Site d s r)) : Backdrop d s r :=
  ⟨u.1,center u.2,fun i j => u.2 (.inl (.inr (i,j))),last e u.2⟩

def travel (D : ℤ) (v : GridIndex d) (x : Tuple (Site d s r)) (i : Fin d) :=
  D * ∑ k, v i k * vec x i k

def shifts (D : ℤ) : Shifts d (Sample (Site d s r)) :=
  fun v u => travel D v u.2

def changes : Changes d (Sample (Site d s r)) :=
  fun i u v => u.1 = v.1 ∧ base u.2 = base v.2 ∧ step u.2 = step v.2 ∧
    ∀ k, k ≠ i → vec u.2 k = vec v.2 k

theorem clean (e : ℤ) : Clean (changes (d := d) (s := s) (r := r)) (fixed e) := by
  intro i u v h
  have hc : center u.2 = center v.2 := funext fun j => congrFun h.2.1 (.inl (some j))
  have ht : time u.2 = time v.2 := congrFun h.2.1 (.inl none)
  have ha : (fun i j => u.2 (.inl (.inr (i,j)))) = (fun i j => v.2 (.inl (.inr (i,j)))) :=
    funext fun i => funext fun j => congrFun h.2.1 (.inr (i,j))
  simp only [fixed,last,h.1,hc,ht,h.2.2.1,ha]

theorem split (D : ℤ) (v : GridIndex d) :
    SplitShift (changes (s := s) (r := r)) (shifts D v) := by
  intro i k hk x y h
  dsimp only [shifts,travel]
  rw [h.2.2.2 k hk]

theorem off (D : ℤ) (v : GridIndex d) (i : Fin d) (a t : Axis)
    (u : Sample (Site d s r)) (k : Fin d) (hk : k ≠ i) :
    shifts D (update v i a) u k = shifts D (update v i t) u k := by
  simp only [shifts,travel,update_of_ne hk]

theorem add (D : ℤ) (v : GridIndex d) (i : Fin d) (a t : Axis)
    (u : Sample (Site d s r)) :
    shifts D (update v i (a+t)) u = update (shifts D (update v i a) u) i
      (shifts D (update v i a) u i + shifts D (update v i t) u i) := by
  funext k
  by_cases hk : k = i
  · subst k
    simp only [update_self,shifts,travel,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
  rw [update_of_ne hk]
  exact off D v i _ _ u k hk

theorem scale_argument (D : ℤ) (e : ℕ) (v : GridIndex d) (j : Fin r)
    (u : Sample (Site d s r)) :
    labelArg (fixed e) (shifts D (e • v)) j u =
      e * (time u.2 + step u.2 j + ∑ i, shifts D v u i) := by
  have hs (i) : shifts D (e • v) u i = e * shifts D v u i := by
    simp only [shifts,travel,Pi.smul_apply,nsmul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring
  simp only [labelArg,fixed,last,Pi.add_apply,Finset.sum_add_distrib,hs,← Finset.mul_sum]
  ring

end Site

end Pythagorean.Faces

