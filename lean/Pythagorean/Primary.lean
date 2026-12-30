import Pythagorean.OperatorEscape

/-!
# Nilpotence of the difference of a prime-power order automorphism

Only the starting vector is assumed killed by the prime. We use the
endomorphism ring of the subgroup killed by that prime.
-/

noncomputable section

namespace Pythagorean.Labels

variable {A : Type} [AddCommGroup A] {p : ℕ}

def killed (p : ℕ) (A : Type) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | p • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change p • (x+y) = 0
    rw [smul_add,show p • x = 0 from hx,show p • y = 0 from hy,zero_add]
  neg_mem' := by
    intro x hx
    change p • (-x) = 0
    rw [smul_neg,show p • x = 0 from hx,neg_zero]

def restrictKilled (p : ℕ) (f : AddAut A) : AddMonoid.End (killed p A) where
  toFun v := ⟨f v.val,by
    change p • f v.val = 0
    rw [← map_nsmul,show p • v.val = 0 from v.2,map_zero]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

theorem restrictKilled_pow (f : AddAut A) (v : killed p A) (n : ℕ) :
    ((restrictKilled p f ^ n) v).val = (f ^ n) v.val := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact congrArg f ih

theorem restrictKilled_difference (f : AddAut A) (v : killed p A) (n : ℕ) :
    (((restrictKilled p f - 1) ^ n) v).val =
      (fun a => f a - a)^[n] v.val := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',Function.iterate_succ_apply']
    exact congrArg (fun a => f a - a) ih

theorem difference_nilpotent (hp : p.Prime) (f : AddAut A) {e : ℕ} (hf : f^(p^e) = 1)
    {x : A} (hx : p • x = 0) (hn : x ≠ 0) :
    (fun a => f a - a)^[p^e] x = 0 := by
  let v : killed p A := ⟨x,hx⟩
  have hv : v ≠ 0 := fun h => hn (congrArg Subtype.val h)
  haveI : Nontrivial (AddMonoid.End (killed p A)) :=
    ⟨1,0,fun he => hv (congrArg (fun j : AddMonoid.End (killed p A) => j v) he)⟩
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (AddMonoid.End (killed p A)) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← nsmul_one]
    apply AddMonoidHom.ext
    intro w
    apply Subtype.ext
    exact w.2
  have he : restrictKilled p f ^ (p^e) = 1 := by
    apply AddMonoidHom.ext
    intro w
    apply Subtype.ext
    have hw := restrictKilled_pow f w (p^e)
    rw [hf] at hw
    exact hw
  have h₀ : (restrictKilled p f - 1) ^ (p^e) = 0 := by
    rw [sub_pow_char_pow_of_commute p e (Commute.one_right _),he,one_pow,sub_self]
  change (fun a => f a - a)^[p^e] v.val = 0
  rw [← restrictKilled_difference,h₀]
  rfl

end Pythagorean.Labels
