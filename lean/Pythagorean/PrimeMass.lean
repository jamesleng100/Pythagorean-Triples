import Mathlib

/-!
# A lower bound for the prime mass in every sufficiently large block
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Finset Real Chebyshev

theorem theta_lower : ∃ Y : ℕ, ∀ n : ℕ, Y ≤ n → 3*(n:ℝ)/8 ≤ θ n := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  obtain ⟨Y,hY⟩ := exists_nat_gt ((8*(2+|C|))^2)
  refine ⟨Y,?_⟩
  intro n hn
  have hx : 8*(2+|C|) ≤ √(n:ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr
      (hY.le.trans (by exact_mod_cast hn))
  have hy : (2+C)*√(n:ℝ) ≤ n/8 := by
    have hh : 8*(2+C) ≤ √(n:ℝ) := by linarith [le_abs_self C]
    nlinarith [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (n:ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hs : log ((n:ℝ)+1) ≤ 2*√(n:ℝ) := by
    have h : (n:ℝ)+1 ≤ (√(n:ℝ)+1)^2 := by
      nlinarith [Real.sqrt_nonneg (n:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
    have hv := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at hv
    norm_num at hv
    linarith [Real.log_le_sub_one_of_pos (show 0 < √(n:ℝ)+1 by positivity)]
  have hl : (1:ℝ)/2 ≤ log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hh
    linarith
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n),psi_ge n,hC n]

def block (m : ℕ) := Nat.primesLE (16*m) \ Nat.primesLE m

theorem block_mem {m p : ℕ} :
    p ∈ block m ↔ p.Prime ∧ m < p ∧ p ≤ 16*m := by
  simp only [block,mem_sdiff,Nat.mem_primesLE]
  grind

theorem block_lower : ∃ Y : ℕ, ∀ m : ℕ, Y ≤ m →
    3*(m:ℝ) ≤ ∑ p ∈ block m, log (p:ℝ) := by
  obtain ⟨Y,hY⟩ := theta_lower
  refine ⟨Y,?_⟩
  intro m hm
  have hu := theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) m)
  have hv := hY (16*m) (by omega)
  have hw : (∑ p ∈ block m, log (p:ℝ)) + (∑ p ∈ Nat.primesLE m, log (p:ℝ)) =
      ∑ p ∈ Nat.primesLE (16*m), log (p:ℝ) :=
    sum_sdiff (f := fun p : ℕ => log (p:ℝ))
      (Nat.primesLE_mono (show m ≤ 16*m by omega))
  rw [← theta_eq_sum_primesLE_log,← theta_eq_sum_primesLE_log] at hw
  change (∑ p ∈ block m, log (p:ℝ)) + θ m = θ (↑(16*m:ℕ)) at hw
  push_cast at hv hw
  have hh : log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) m)]

end Pythagorean.PrimeScale

