import Pythagorean.PrimeUnits

/-!
# Exact valuations at primes below the tail cutoff
-/

noncomputable section

namespace Pythagorean.Sieve

theorem avoid {p a b : ℕ} (h : a ≡ b [MOD p]) (hl : 0 < b) (hu : b < p) :
    ¬p ∣ a := mt (h.dvd_iff dvd_rfl).mp (Nat.not_dvd_of_pos_of_lt hl hu)

theorem low_second {a : Param} {p : ℕ}
    (hm : a.m ≡ 1 [MOD p]) (hn : a.n ≡ 0 [MOD p]) : a.second ≡ 1 [MOD p] := by
  have hh : a.n^2 ≡ 0 [MOD p] := by simpa using hn.pow 2
  have hl := (Nat.ModEq.refl a.second).add hh.symm
  rw [Nat.add_zero,show a.second + a.n^2 = a.m^2 from Nat.sub_add_cancel a.sq_lt.le] at hl
  exact hl.trans (by simpa using hm.pow 2)

theorem high_second {a : Param} {p : ℕ} (hp : 3 < p)
    (hm : a.m ≡ 1 [MOD p]) (hn : a.n ≡ 2 [MOD p]) : ¬p ∣ a.second := by
  intro h
  have he := (Nat.modEq_zero_iff_dvd.mpr h).add (hn.pow 2)
  rw [show a.second + a.n^2 = a.m^2 from Nat.sub_add_cancel a.sq_lt.le] at he
  have hx : 1 ≡ 4 [MOD p] := by simpa using (hm.pow 2).symm.trans he
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hp hx.dvd'

namespace Scales

variable (s : Scales) (z : s.Draw) (p : AtPrime s.Y)
  {A B : ℕ} (ho : B ≤ A) {N} (x : Grid.Square N)

theorem block_residues :
    ((s.grid z A B ho).shape x).m ≡ 1 [MOD p.val] ∧
    ((s.grid z A B ho).shape x).n ≡
      (if p.val ≤ s.R then 0 else if p.val ≤ s.K then 1 else 2) [MOD p.val] := by
  refine ⟨(s.realized_m z ho x p).of_dvd (s.prime_dvd_power p),?_⟩
  have ht : p.val ∣ p.val ^ s.exponent z p * s.unit z p :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (s.exp_pos z p).ne') _
  have hn := (s.realized_n z ho x p).of_dvd (s.prime_dvd_power p)
  rw [residue] at hn
  split
  next h => rw [if_pos h] at hn; exact hn.trans ht.modEq_zero_nat
  next h =>
    split
    next h' => exact s.middle_n z p (lt_of_not_ge h) h' ho x
    next h' => rwa [if_neg h,if_neg h'] at hn

theorem second_order :
    ((s.grid z A B ho).shape x).second.factorization p.val =
      if s.R < p.val ∧ p.val ≤ s.K then s.exponent z p else 0 := by
  obtain ⟨hm,hn⟩ := s.block_residues z p ho x
  have ht := s.low
  by_cases hr : p.val ≤ s.R
  · rw [if_pos hr] at hn
    rw [if_neg (by omega)]
    exact ord_zero (avoid (low_second hm hn) Nat.zero_lt_one (prime p).one_lt)
  rw [if_neg hr] at hn
  by_cases hk : p.val ≤ s.K
  · rw [if_pos hk] at hn
    rw [if_pos ⟨by omega,hk⟩,second_split,s.middle_val z p (by omega) hk ho x]
    rw [ord_zero (avoid (hm.add hn) (by decide) (by omega)),add_zero]
  rw [if_neg hk] at hn
  rw [if_neg (by omega)]
  exact ord_zero (high_second (by omega) hm hn)

theorem third_order :
    ((s.grid z A B ho).shape x).third.factorization p.val = 0 := by
  obtain ⟨hm,hn⟩ := s.block_residues z p ho x
  apply ord_zero
  have h := (hm.pow 2).add (hn.pow 2)
  have ht := s.low
  split at h
  · exact avoid h (by decide) (by simpa using (prime p).one_lt)
  · split at h
    · exact avoid h (by decide) (by norm_num; omega)
    · exact avoid h (by decide) (by norm_num; omega)

end Scales

end Pythagorean.Sieve
