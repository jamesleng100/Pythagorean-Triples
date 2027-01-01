import Pythagorean.JointRotation

/-!
# Realizing multiplication by a prime in the low block

At the chosen prime, advance just the valuation. At all other small
primes, multiply the unit by the chosen prime. Each map is bijective.
-/

noncomputable section

namespace Pythagorean.Sieve.Scales

open Joint Finset

variable (s : Scales) (P : AtPrime s.Y)

def multiplier (q : AtPrime s.Y) : (ZMod (power q))ˣ :=
  if h : q = P then 1 else ZMod.unitOfCoprime P.val
    (((Nat.coprime_primes (prime P) (prime q)).mpr
      (fun he => h (Subtype.ext he.symm))).pow_right _)

def raiseBy : Equiv.Perm s.Draw :=
  coordinates (X := s.LocalDraw) fun q =>
    (if q = P then finRotate (s.width q) else Equiv.refl (Fin (s.width q))).prodCongr
      (Equiv.mulLeft (s.multiplier P q))

variable (z : s.Draw)

def wraps : Prop := (z P).1 = (finRotate (s.width P)).symm 0

theorem raise_exponent (hz : ¬s.wraps P z) (q : AtPrime s.Y) :
    s.exponent (s.raiseBy P z) q =
      s.exponent z q + if q = P then 1 else 0 := by
  have hh : (s.raiseBy P z q).1 =
      (if q = P then finRotate (s.width q) else Equiv.refl _) (z q).1 := rfl
  rw [exponent,exponent,hh]
  by_cases hq : q = P
  · subst q
    rw [if_pos rfl,if_pos rfl,fin_step _ hz]
    omega
  rw [if_neg hq,if_neg hq,Equiv.refl_apply,add_zero]

theorem raise_unit (q : AtPrime s.Y) :
    s.unit (s.raiseBy P z) q ≡ (if q = P then 1 else P.val) * s.unit z q [MOD power q] := by
  have hh : (s.raiseBy P z q).2 = s.multiplier P q * (z q).2 := rfl
  rw [← ZMod.natCast_eq_natCast_iff,unit,unit,hh,Nat.cast_mul,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Units.val_mul]
  by_cases he : q = P
  · rw [multiplier,dif_pos he,if_pos he,Units.val_one,Nat.cast_one]
  rw [multiplier,dif_neg he,if_neg he,ZMod.coe_unitOfCoprime]

theorem raise_residue (hz : ¬s.wraps P z) (q : AtPrime s.Y) (hq : q.val ≤ s.R) :
    P.val * s.residue z q ≡ s.residue (s.raiseBy P z) q [MOD power q] := by
  rw [residue,residue,if_pos hq,if_pos hq,s.raise_exponent P z hz]
  refine Nat.ModEq.trans ?_ (((s.raise_unit P z q).symm).mul_left _)
  by_cases he : q = P
  · subst q
    rw [if_pos rfl,if_pos rfl,pow_succ',one_mul,mul_assoc]
  rw [if_neg he,if_neg he,add_zero,mul_left_comm]

theorem raise_low (hl : P.val ≤ s.R) (hz : ¬s.wraps P z) (δ : D →* Circle) :
    s.lowProduct (s.raiseBy P z) δ = δ (posNat P.val) * s.lowProduct z δ := by
  let r (q : AtPrime s.Y) := Nat.factorization 2 q.val +
    if q.val ≤ s.R then s.exponent z q else 0
  have hh (q : AtPrime s.Y) :
      δ (posNat q.val) ^ (Nat.factorization 2 q.val +
        if q.val ≤ s.R then s.exponent (s.raiseBy P z) q else 0) =
      (if q = P then δ (posNat P.val) else 1) * δ (posNat q.val) ^ r q := by
    rw [s.raise_exponent P z hz]
    by_cases he : q = P
    · subst q
      simp only [r,if_pos hl,if_pos rfl,← add_assoc,pow_succ']
    simp only [r,if_neg he,add_zero,one_mul]
  unfold lowProduct
  rw [prod_congr rfl (fun q _ => hh q),prod_mul_distrib]
  simp [r]

end Pythagorean.Sieve.Scales

