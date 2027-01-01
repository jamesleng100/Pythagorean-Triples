import Pythagorean.LargeFactors

/-!
# Mean square contribution from the primes above the eighth root
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset Sieve

def amount (θ : ℕ → ℝ) (s : Finset ℕ) (n : ℕ) :=
  ∑ p ∈ s, θ p * n.factorization p

theorem count_cauchy {n N : ℕ} (hn : 0 < n) (hu : n ≤ upper N) (θ : ℕ → ℝ) :
    (amount θ (big N) n)^2 ≤ 576 * ∑ p ∈ big N, (θ p)^2 * flag (p ∣ n) := by
  let w := fun p => (n.factorization p:ℝ)
  have hw (p) : 0 ≤ w p := Nat.cast_nonneg _
  have hh : ∑ p ∈ big N, w p ≤ 24 := by
    unfold w
    exact_mod_cast large_count hn hu
  have hp (p) (h : p ∈ big N) : w p ≤ 24 * flag (p ∣ n) := by
    by_cases hd : p ∣ n
    · rw [flag,if_pos hd,mul_one]
      exact (single_le_sum (f := w) (fun i _ => hw i) h).trans hh
    · simp [w,Nat.factorization_eq_zero_of_not_dvd hd,flag,hd]
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul (big N)
    (r := fun p => θ p * w p) (f := w) (g := fun p => (θ p)^2 * w p)
    (fun i _ => hw i) (fun i _ => mul_nonneg (sq_nonneg _) (hw i))
    (fun i _ => le_of_eq (by ring))
  refine hc.trans ?_
  have ht : (∑ p ∈ big N, (θ p)^2 * w p) ≤
      24 * ∑ p ∈ big N, (θ p)^2 * flag (p ∣ n) := by
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    exact (mul_le_mul_of_nonneg_left (hp p h) (sq_nonneg _)).trans_eq (by ring)
  exact (mul_le_mul hh ht (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hw _))
    (by norm_num)).trans_eq (by ring)

theorem ShapeForm.large_energy (f : ShapeForm) (g : Grid) {Y N : ℕ}
    (hg : g.Q = modulus Y) (hu : 2*g.size^2 ≤ N+1) (hy : Y ≤ root N)
    (θ : ℕ → ℝ) :
    avg (fun x : Grid.Square N => (amount θ (big N) (f.value (g.shape x)))^2) ≤
      (576 * packing g.size) * ∑ p ∈ big N, cost θ p := by
  have he (x : Grid.Square N) :
      (amount θ (big N) (f.value (g.shape x)))^2 ≤
        576 * ∑ p ∈ big N, (θ p)^2 * f.indicator g p x :=
    count_cauchy (f.value_pos _) (f.within_cutoff g hu x) θ
  refine (avg_mono he).trans ?_
  simp only [avg_mul,avg_sum]
  rw [mul_assoc]
  gcongr
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := band_member.mp hp
  have : Fact p.Prime := ⟨h.1⟩
  have hq : p.Coprime g.Q := by rw [hg]; exact prime_above h.1 (hy.trans_lt h.2.1)
  refine (mul_le_mul_of_nonneg_left (f.large_prime_bound (N := N) g hq) (sq_nonneg _)).trans ?_
  rw [show (θ p)^2 * (packing g.size / p) = packing g.size * ((θ p)^2 / p) by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(p:ℝ)^2))
    (by unfold packing; positivity)

end Pythagorean.Concentration

