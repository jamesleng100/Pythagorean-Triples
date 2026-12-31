import Pythagorean.ShortPrime

/-!
# Uniform smallness of one logarithmic cluster of primes
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Finset Real

theorem small_cluster {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Y : ℕ, ∀ (s : Finset ℕ) (X : ℝ), 0 ≤ X →
      (∀ p ∈ s, Nat.Prime p ∧ Y ≤ p ∧ (p:ℝ) ≤ X) →
      (∀ p ∈ s, ∀ q ∈ s, log (q:ℝ) - log p ≤ δ) →
      ∑ p ∈ s, log (p:ℝ) ≤ ε*X := by
  let x := ε/2
  have hx : 0 < x := half_pos he
  let δ := min (1/8) (x/(2*(|log x|+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1/8 := min_le_left _ _
  have hv : 2*δ*|log x| ≤ x := by
    have h := (le_div_iff₀ (show 0 < 2*(|log x|+1) by positivity)).mp
      (show δ ≤ x/(2*(|log x|+1)) from min_le_right _ _)
    linarith
  obtain ⟨Y,hY⟩ := exists_nat_gt (1/δ)
  refine ⟨δ,hδ,Y,?_⟩
  intro s X hX hs hh
  rcases s.eq_empty_or_nonempty with rfl|hn
  · rw [sum_empty]
    positivity
  let a := s.min' hn
  let b := s.max' hn
  have ha : a ∈ s := min'_mem _ _
  have hb : b ∈ s := max'_mem _ _
  have hab : a ≤ b := le_max' _ _ ha
  have ha' := (hs a ha).1.pos
  have hb' := (hs b hb).1.pos
  have h₁ : 1 < δ * b := (div_lt_iff₀' hδ).mp
    (hY.trans_le (by exact_mod_cast (hs b hb).2.1))
  let k := b+1-a
  have hk : k ≤ b := by unfold k; omega
  have hka : (k:ℝ) ≤ 2*δ*b := by
    rw [show k = b+1-a from rfl,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith [close_ratio ha' hb' (hh a ha b hb)]
  have hkb : k < a := by
    have hc : (k:ℝ) ≤ b/4 := by
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) b)]
    have hd : 4*k ≤ b := by exact_mod_cast (show 4*(k:ℝ) ≤ b by linarith)
    unfold k at *
    omega
  have hh' (p) (hp : p ∈ s) : Nat.Prime p ∧ k < p ∧ b-k < p ∧ p ≤ b := by
    have h := min'_le s p hp
    change a ≤ p at h
    exact ⟨(hs p hp).1,hkb.trans_le h,by unfold k; omega,le_max' s p hp⟩
  refine (prime_product_bound hk hx hh').trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hs b hb).2.2 he.le))
  have ht := mul_le_mul_of_nonneg_right hka (abs_nonneg (log x))
  have ht' := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) b)
  have : ε = 2*x := by unfold x; ring
  rw [this]
  linarith

end Pythagorean.PrimeScale

