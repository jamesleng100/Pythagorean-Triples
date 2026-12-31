import Pythagorean.FlagTranslation

/-!
# The four auxiliary pairs and recovery of the diagonal

Scale the first dual vector by n(n+1), avoiding fractions in the
choice of dual bases.
-/

namespace Pythagorean.Faces.Flags

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  (R : Flags A B) {a s c : A} {b t w : B}

theorem recover_diagonal (h₁ : R.holds a b) (h₂ : R.holds s b)
    (h₃ : R.holds a t) (h₄ : R.holds (a+s) (b-t)) : R.holds s t := by
  have h := R.subR (R.addL h₁ h₂) h₄
  rw [sub_sub_cancel] at h
  simpa using R.subL h h₃

theorem four (n : ℕ) (hn : 0 < n)
    (hr : ∀ {a b} {m : ℕ}, 0 < m → R.holds a (m • b) → R.holds a b)
    (h : R.Seeds a (s - n • a) c ((n*(n+1)) • b) (n • b - t) w) :
    R.holds (n • a - s) b ∧ R.holds s (b+t) ∧ R.holds (a+s) t ∧ R.holds a (n • b-t) := by
  have h₁ := R.subL (R.zeroL _) (hr (Nat.mul_pos hn (Nat.succ_pos n)) h.ub)
  rw [zero_sub,neg_sub] at h₁
  have h₂ := R.all_nat h n
  have h₃ := R.all_nat h (n+1)
  rw [show n • a + (s - n • a) = s by abel,
    show (n*(n+1)) • b - n • (n • b - t) = n • (b+t) by
      rw [mul_smul,succ_nsmul,smul_sub,smul_add,smul_add]; abel] at h₂
  rw [show (n+1) • a + (s - n • a) = a+s by rw [succ_nsmul]; abel,
    show (n*(n+1)) • b - (n+1) • (n • b - t) = (n+1) • t by
      rw [Nat.mul_comm,mul_smul,smul_sub]; abel] at h₃
  exact ⟨h₁,hr hn h₂,hr (Nat.succ_pos n) h₃,h.av⟩

end Pythagorean.Faces.Flags

