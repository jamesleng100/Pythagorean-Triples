import Mathlib

/-!
# An elementary upper bound for the prime mass of short intervals

A prime in the open left interval (n-k,n] divides the binomial
coefficient as long as it is greater than k. We bound the latter
using the k-th term of the binomial expansion with a small parameter.
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Finset Real

variable {n k : ℕ} {s : Finset ℕ} {x : ℝ}

theorem binomial_bound (hk : k ≤ n) (hx : 0 < x) :
    log (n.choose k : ℝ) ≤ n*x + k*|log x| := by
  have hp : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h : x^k * (n.choose k:ℝ) ≤ (x+1)^n := by
    rw [add_pow]
    simpa only [one_pow,mul_one] using
      single_le_sum (f := fun i => x^i * (1:ℝ)^(n-i) * (n.choose i:ℝ))
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hu := log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hp.ne',Real.log_pow,Real.log_pow] at hu
  have hv : log (x+1) ≤ x := by linarith [Real.log_le_sub_one_of_pos (show 0 < x+1 by positivity)]
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left (neg_le_abs (log x)) (Nat.cast_nonneg (α := ℝ) k)]

theorem prime_product_bound (hk : k ≤ n) (hx : 0 < x)
    (h : ∀ p ∈ s, Nat.Prime p ∧ k < p ∧ n-k < p ∧ p ≤ n) :
    ∑ p ∈ s, log (p:ℝ) ≤ n*x + k*|log x| := by
  have hd : (∏ p ∈ s, p) ∣ n.choose k :=
    prod_primes_dvd _ (fun p hp => (h p hp).1.prime) fun p hp =>
      (h p hp).1.dvd_choose (h p hp).2.1 (h p hp).2.2.1 (h p hp).2.2.2
  have hp (p) (hh : p ∈ s) : 0 < (p:ℝ) := by exact_mod_cast (h p hh).1.pos
  refine le_trans ?_ (binomial_bound hk hx)
  rw [← Real.log_prod (fun p hh => (hp p hh).ne')]
  apply Real.log_le_log (prod_pos hp)
  have hle := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd (Nat.choose_pos hk) hd)
  rw [Nat.cast_prod] at hle
  exact hle

theorem close_ratio {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {δ : ℝ}
    (h : log (b:ℝ) - log (a:ℝ) ≤ δ) : (b:ℝ) - a ≤ δ*b := by
  have ha' : 0 < (a:ℝ) := by positivity
  have hb' : 0 < (b:ℝ) := by positivity
  have hu := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at hu
  have ht : 1-δ ≤ (a:ℝ)/b := by linarith
  linarith [(le_div_iff₀ hb').mp ht]

end Pythagorean.PrimeScale

