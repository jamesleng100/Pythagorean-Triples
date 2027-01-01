import Pythagorean.EighthRoot
import Pythagorean.LargePrime
import Pythagorean.PrimeTail

/-!
# Counting large prime factors with multiplicity

Once the grid is fixed, all form values are at most (N+1)³ for
sufficiently large N. Each large prime is strictly bigger than the
integer eighth root of N+1.
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset Sieve

theorem factorization_through {n U : ℕ} (hn : 0 < n) (hu : n ≤ U) :
    (∏ p ∈ primes U, p ^ n.factorization p) = n := by
  have hs : n.primeFactors ⊆ primes U := by
    intro p hp
    have he := Nat.mem_primeFactors.mp hp
    exact (place he.1 ((Nat.le_of_dvd hn he.2.1).trans hu)).property
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  symm
  refine prod_subset hs ?_
  intro p hp h
  have hd : ¬p ∣ n := fun he => h (Nat.mem_primeFactors.mpr
    ⟨(mem_filter.mp hp).2,he,hn.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]

theorem prime_above {p Y : ℕ} (hp : p.Prime) (hy : Y < p) : p.Coprime (modulus Y) := by
  unfold modulus
  generalize (Finset.univ : Finset (AtPrime Y)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s h ih =>
    rw [prod_insert h]
    exact (((Nat.coprime_primes hp (prime q)).mpr (ne_of_gt
      ((at_most q).trans_lt hy))).pow_right _).mul_right ih

theorem small_range (g : Grid) {Y : ℕ} (hg : g.Q = modulus Y) (hy : 2 ≤ Y) (N : ℕ) :
    Range g N (root N) (band Y (root N)) where
  small := root_square N
  prime _ hp := (band_member.mp hp).1
  odd _ hp := hy.trans_lt (band_member.mp hp).2.1
  units _ hp := hg.symm ▸ prime_above (band_member.mp hp).1 (band_member.mp hp).2.1
  size _ hp := (band_member.mp hp).2.2

def upper (N : ℕ) := (N+1)^3
def big (N : ℕ) := band (root N) (upper N)

theorem large_count {n N : ℕ} (hn : 0 < n) (hu : n ≤ upper N) :
    (∑ p ∈ big N, n.factorization p) ≤ 24 := by
  have hs : big N ⊆ primes (upper N) := sdiff_subset
  have hd : (∏ p ∈ big N, p ^ n.factorization p) ∣
      ∏ p ∈ primes (upper N), p ^ n.factorization p :=
    Finset.prod_dvd_prod_of_subset _ _ _ hs
  rw [factorization_through hn hu] at hd
  have he : (root N + 1)^(∑ p ∈ big N, n.factorization p) ≤ n := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine le_trans ?_ (Nat.le_of_dvd hn hd)
    exact Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left (band_member.mp hp).2.1 _
  have hh : upper N < (root N + 1)^24 := by
    rw [show 24 = 8 * 3 by decide,pow_mul]
    exact Nat.pow_lt_pow_left (root_upper N) (by decide)
  by_contra! h
  exact (not_le.mpr hh) ((Nat.pow_le_pow_right (Nat.succ_pos _) h.le).trans (he.trans hu))

theorem ShapeForm.within_cutoff (f : ShapeForm) (g : Grid) {N : ℕ}
    (hg : 2*g.size^2 ≤ N+1) (x : Grid.Square N) :
    f.value (g.shape x) ≤ upper N := by
  refine (f.value_le _).trans ?_
  calc
    _ ≤ 2*(g.size*(N+1))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (g.shape_bound x) _)
    _ = (2*g.size^2)*(N+1)^2 := by rw [mul_pow,mul_assoc]
    _ ≤ (N+1)*(N+1)^2 := Nat.mul_le_mul_right _ hg
    _ = upper N := by unfold upper; ring

end Pythagorean.Concentration

