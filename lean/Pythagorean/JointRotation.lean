import Pythagorean.JointResample
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Rotating one exponent in a product of uniform boxes

The only loss is at one endpoint, with probability exactly the
reciprocal of the length of the affected coordinate.
-/

noncomputable section

namespace Pythagorean.Joint

open Sieve Concentration Function Finset

variable {I : Type} {X : I → Type}

def coordinates (u : ∀ i, Equiv.Perm (X i)) : Equiv.Perm (∀ i, X i) where
  toFun f i := u i (f i)
  invFun f i := (u i).symm (f i)
  left_inv f := funext fun i => (u i).symm_apply_apply _
  right_inv f := funext fun i => (u i).apply_symm_apply _

section
variable [DecidableEq I]

def pick (i : I) : ((∀ j, X j) × X i) ≃ ((∀ j, X j) × X i) :=
  let f := fun p : (∀ j, X j) × X i => (update p.1 i p.2,p.1 i)
  have h : LeftInverse f f := by
    rintro ⟨x,a⟩
    simp [f]
  ⟨f,f,h,h⟩

theorem marginal [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (i : I) (f : X i → ℝ) : avg (fun x : ∀ j, X j => f (x i)) = avg f := by
  have h := avg_equiv (pick (X := X) i) (fun p => f (p.1 i))
  rw [avg_prod,avg_prod (fun p : (∀ j, X j) × X i => f (p.1 i))] at h
  have he (x : ∀ j, X j) (a : X i) : (pick i (x,a)).1 i = a := update_self _ _ _
  simp only [he,avg_const] at h
  exact h.symm

end

theorem boundary_probability {X : Type} [Fintype X] (z : X) :
    avg (fun x => flag (x = z)) = 1 / (Fintype.card X:ℝ) := by
  rw [avg_flag]
  congr 1
  norm_cast
  exact card_eq_one.mpr ⟨z,by ext; simp⟩

theorem fin_step {n : ℕ} [NeZero n] (x : Fin n) (hx : x ≠ (finRotate n).symm 0) :
    (finRotate n x).val = x.val+1 := by
  have hz : finRotate n x ≠ 0 := fun h => hx ((finRotate n).eq_symm_apply.mpr h)
  have hh := coe_finRotate_symm_of_ne_zero hz
  rw [Equiv.symm_apply_apply] at hh
  have := Fin.val_ne_zero_iff.mpr hz
  omega

variable {l : ℕ}

def tilt (P : AtPrime l) : Equiv.Perm (Angle l) :=
  coordinates (X := fun _ : AtPrime l => Fin (l+1))
    (fun q => if q = P then (finRotate (l+1)).symm else Equiv.refl _)

theorem angle_step (P : AtPrime l) (j : Angle l) (h : j P ≠ 0) :
    P.val * offset l (tilt P j) = offset l j := by
  have hh (q : AtPrime l) : q.val ^ (j q).val =
      (if q = P then P.val else 1) * q.val ^ (tilt P j q).val := by
    change _ = _ * q.val ^ ((if q = P then (finRotate (l+1)).symm
      else Equiv.refl _) (j q)).val
    by_cases he : q = P
    · subst q
      rw [if_pos rfl,if_pos rfl,coe_finRotate_symm_of_ne_zero h,← pow_succ']
      have := Fin.val_ne_zero_iff.mpr h
      rw [Nat.sub_add_cancel (by omega : 1 ≤ (j P).val)]
    rw [if_neg he,if_neg he,one_mul,Equiv.refl_apply]
  have ht : stretch l j = P.val * stretch l (tilt P j) := by
    unfold stretch
    rw [prod_congr rfl (fun q _ => hh q),prod_mul_distrib]
    simp
  rw [offset,offset,ht,mul_left_comm]

end Pythagorean.Joint

