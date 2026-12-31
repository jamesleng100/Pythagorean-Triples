import Pythagorean.PrimeBlocks
import Pythagorean.Valuation

/-!
# The exponent on the middle block is exactly the valuation of m − n
-/

noncomputable section

namespace Pythagorean.Sieve.Scales

variable (s : Scales) (z : s.Draw) (p : AtPrime s.Y)

theorem prime_dvd_power : p.val ∣ power p :=
  dvd_pow_self _ (by have := s.high; omega)

theorem unit_prime : ¬p.val ∣ s.unit z p := by
  have hc : (s.unit z p).Coprime (power p) := ZMod.val_coe_unit_coprime _
  exact (prime p).coprime_iff_not_dvd.mp
    (hc.symm.of_dvd_left (s.prime_dvd_power p))

theorem exp_pos : 0 < s.exponent z p :=
  lt_of_lt_of_le (lt_trans (by decide : 0 < 6) (s.width_bounds p).1) (s.exponent_bounds z p).1

theorem exp_lt : s.exponent z p < 4*s.Y := by
  have h := (s.exponent_bounds z p).2
  have h' := (s.width_bounds p).2
  omega

theorem middle_val (hl : s.R < p.val) (hk : p.val ≤ s.K)
    {A B : ℕ} (ho : B ≤ A) {N} (x : Grid.Square N) :
    let a := (s.grid z A B ho).shape x
    (a.m-a.n).factorization p.val = s.exponent z p := by
  have hn := s.realized_n z ho x p
  rw [residue,if_neg hl.not_ge,if_pos hk] at hn
  exact ord_neg_unit (prime p) (Nat.sub_pos_of_lt (Param.hnm _)) (s.exp_lt z p)
    (s.unit_prime z p) (difference_congr (s.realized_m z ho x p) hn)

theorem middle_n (hl : s.R < p.val) (hk : p.val ≤ s.K)
    {A B : ℕ} (ho : B ≤ A) {N} (x : Grid.Square N) :
    ((s.grid z A B ho).shape x).n ≡ 1 [MOD p.val] := by
  have hn := (s.realized_n z ho x p).of_dvd (s.prime_dvd_power p)
  rw [residue,if_neg hl.not_ge,if_pos hk] at hn
  have ht : p.val ∣ p.val ^ s.exponent z p * s.unit z p :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (s.exp_pos z p).ne') _
  exact hn.trans (by simpa only [add_zero] using
    (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr ht))

end Pythagorean.Sieve.Scales
