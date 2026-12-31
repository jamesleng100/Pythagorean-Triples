import Pythagorean.Action

/-!
# A nonzero real homomorphism supplies separated translates
-/

noncomputable section

namespace Pythagorean.Labels

variable {U : D → ℝ} (hU : ∀ q r, U (q*r) = U q + U r)

include hU

theorem scaled_powers (q : D) (i : ℕ) : U (q^i) = (i:ℝ) * U q := by
  induction i with
  | zero =>
    have h := hU 1 1
    rw [one_mul] at h
    rw [pow_zero,Nat.cast_zero,zero_mul]
    linarith
  | succ i ih =>
    rw [pow_succ,hU,ih,Nat.cast_succ]
    ring

theorem separated_real {q : D} (h : U q ≠ 0) {C : ℝ} (hc : 0 ≤ C) (n : ℕ) :
    ∃ a : Fin n → D, ∀ i j, i ≠ j → ∀ x y : ℝ, |x| ≤ C → |y| ≤ C →
      U (a i) + x ≠ U (a j) + y := by
  obtain ⟨v,hv⟩ : ∃ v, 0 < U v := by
    rcases lt_or_gt_of_ne h with hh | hh
    · have h₀ := hU q (q⁻¹)
      rw [mul_inv_cancel] at h₀
      have h₁ := hU 1 1
      rw [one_mul] at h₁
      exact ⟨q⁻¹,by linarith⟩
    · exact ⟨q,hh⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (2*C/U v)
  have hh : 2*C < U (v^m) := by
    rw [scaled_powers hU]
    exact (div_lt_iff₀ hv).mp hm
  let a := fun i : Fin n => (v^m)^i.val
  have ht (i j : Fin n) (he : i < j) : U (a i) + 2*C < U (a j) := by
    have hi : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from he)
    unfold a
    rw [scaled_powers hU (v^m) i.val,scaled_powers hU (v^m) j.val]
    nlinarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ U (v^m) by linarith)]
  refine ⟨a,?_⟩
  intro i j hn x y hx hy he
  rcases lt_or_gt_of_ne hn with h₁ | h₁
  · linarith [ht i j h₁,abs_le.mp hx,abs_le.mp hy]
  · linarith [ht j i h₁,abs_le.mp hx,abs_le.mp hy]

end Pythagorean.Labels
