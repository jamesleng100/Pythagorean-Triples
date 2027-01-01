import Pythagorean.ProfileEvaluate

/-!
# Unit parts at prime powers

The residue of the unit part, including at the prime itself, is
multiplicative on positive integers.
-/

noncomputable section

namespace Pythagorean.Profiles

open Finset
open scoped Classical

variable {p H K m n : ℕ}

def strip (p n : ℕ) := n / p ^ n.factorization p

theorem strip_spec (hp : p.Prime) (hn : 0 < n) :
    p^n.factorization p * strip p n = n :=
  Nat.mul_div_cancel' ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)

theorem strip_coprime (hp : p.Prime) (hn : 0 < n) : (strip p n).Coprime p := by
  refine (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro h
  have hh : p^(n.factorization p+1) ∣ n := by
    rw [pow_succ]
    have he := mul_dvd_mul_left (p ^ n.factorization p) h
    rwa [strip_spec hp hn] at he
  exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hn.ne').mp hh)

theorem strip_mul (hp : p.Prime) (hm : 0 < m) (hn : 0 < n) :
    strip p (m*n) = strip p m * strip p n := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos ((m*n).factorization p))
  rw [strip_spec hp (mul_pos hm hn),Nat.factorization_mul hm.ne' hn.ne',
    Finsupp.add_apply,pow_add,mul_mul_mul_comm,strip_spec hp hm,strip_spec hp hn]

theorem strip_prime {q : ℕ} (hp : p.Prime) (he : p ≠ q) : strip q p = p := by
  simp [strip,hp.factorization,Finsupp.single_apply,he]

def localUnit (p H n : ℕ) := resUnit (p^H) (strip p n)

theorem localUnit_val (hp : p.Prime) (hn : 0 < n) :
    (localUnit p H n : ZMod (p^H)) = strip p n :=
  resUnit_val ((strip_coprime hp hn).pow_right H)

theorem localUnit_cast (hp : p.Prime) (hn : 0 < n) (hk : K ≤ H) :
    ZMod.unitsMap (pow_dvd_pow p hk) (localUnit p H n) = localUnit p K n := by
  apply Units.ext
  rw [ZMod.unitsMap_val,localUnit_val hp hn,localUnit_val hp hn,
    ZMod.cast_natCast (pow_dvd_pow p hk)]

theorem localUnit_mul (hp : p.Prime) (hm : 0 < m) (hn : 0 < n) :
    localUnit p H (m*n) = localUnit p H m * localUnit p H n := by
  apply Units.ext
  rw [Units.val_mul,localUnit_val hp (mul_pos hm hn),localUnit_val hp hm,
    localUnit_val hp hn,strip_mul hp hm hn,Nat.cast_mul]

theorem localUnit_one (hp : p.Prime) : localUnit p H 1 = 1 := by
  apply Units.ext
  rw [localUnit_val hp Nat.zero_lt_one,Units.val_one]
  simp [strip]

end Pythagorean.Profiles

