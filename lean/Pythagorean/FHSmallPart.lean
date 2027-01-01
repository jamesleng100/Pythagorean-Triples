import Pythagorean.FHDivisors

/-!
# The factor of an integer supported on small primes
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

namespace Sampling

variable {K N n d r : ℕ}

def truncated (K n : ℕ) := n.factorization.filter fun p => p ≤ K

theorem truncated_le (K n : ℕ) : truncated K n ≤ n.factorization := by
  intro p
  rw [truncated,Finsupp.filter_apply]
  split <;> simp

def smallPart (K n : ℕ) : ℕ := (truncated K n).prod (· ^ ·)

theorem small_part_dvd (K n : ℕ) : smallPart K n ∣ n :=
  Nat.prod_pow_dvd_of_le_factorization (truncated_le K n)

theorem small_part_pos (K : ℕ) (hn : 0 < n) : 0 < smallPart K n :=
  Nat.pos_of_dvd_of_pos (small_part_dvd K n) hn

theorem small_part_order (K n p : ℕ) :
    (smallPart K n).factorization p = if p ≤ K then n.factorization p else 0 := by
  rw [smallPart,Nat.factorization_prod_pow_eq_self_of_le_factorization (truncated_le K n),
    truncated,Finsupp.filter_apply]

theorem small_part_coprime (K : ℕ) (hn : 0 < n) :
    (n / smallPart K n).Coprime K.factorial := by
  by_contra h
  obtain ⟨p,hp,hd,hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hl : p ≤ K := by
    by_contra! hh
    exact (hp.factorization_pos_of_dvd (Nat.factorial_ne_zero K) hf).ne'
      (Nat.factorization_factorial_eq_zero_of_lt hh)
  have hn' : 0 < n / smallPart K n :=
    Nat.div_pos (Nat.le_of_dvd hn (small_part_dvd K n)) (small_part_pos K hn)
  have ht := hp.factorization_pos_of_dvd hn'.ne' hd
  rw [Nat.factorization_div (small_part_dvd K n),Finsupp.tsub_apply,small_part_order,
    if_pos hl,tsub_self] at ht
  exact (lt_irrefl _ ht)

theorem small_part_mul (hd : 0 < d) (hr : 0 < r) (hc : r.Coprime K.factorial) :
    smallPart K (d*r) = smallPart K d := by
  apply Nat.eq_of_factorization_eq (small_part_pos K (Nat.mul_pos hd hr)).ne'
    (small_part_pos K hd).ne'
  intro p
  rw [small_part_order,small_part_order,Nat.factorization_mul hd.ne' hr.ne',
    Finsupp.add_apply]
  split
  · rename_i h
    have ht : r.factorization p = 0 := by
      by_cases hp : p.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        exact fun h' => Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨p,hp,h',Nat.dvd_factorial hp.pos h⟩ hc
      exact Nat.factorization_eq_zero_of_not_prime _ hp
    rw [ht,add_zero]
  rfl

theorem small_part_small (hd : 0 < d) (h : d ≤ K) : smallPart K d = d := by
  apply Nat.eq_of_factorization_eq (small_part_pos K hd).ne' hd.ne'
  intro p
  rw [small_part_order]
  split
  · rfl
  rename_i hn
  exact (Nat.factorization_eq_zero_of_lt (show d < p by omega)).symm

end Sampling

end Pythagorean.Cube.FH
