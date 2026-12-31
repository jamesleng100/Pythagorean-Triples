import Pythagorean.LocalPower
import Pythagorean.PowerZeros
import Pythagorean.GridSlopes
import Pythagorean.ScalarRow

/-!
# Testing a normalized scalar equation at the squared first ratio
-/

noncomputable section

namespace Pythagorean.Local

open Set Commuting Labels

variable {f : D → ℂˣ} {γ a b c : ℂ} {p : Param} {E : Set Param}

def correction (f : D → ℂˣ) (γ : ℂ) (q : D) := f q / power γ q

theorem error_defect (h : FiniteDefect f) (γ : ℂ) : FiniteDefect (correction f γ) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun q r => ?_⟩
  obtain ⟨d,hd,he⟩ := hB q r
  refine ⟨d,hd,?_⟩
  unfold correction
  rw [he,map_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

theorem term_power (a γ : ℂ) (q : D) :
    term (a * correction f γ q) (γ/2) ((((q.val:ℝ)^2):ℝ):ℂ) = a * f q := by
  have h : γ/2 * Complex.log ((((q.val:ℝ)^2):ℝ):ℂ) = γ * arch q := by
    rw [← Complex.ofReal_log (sq_nonneg _),Real.log_pow,Complex.ofReal_mul,arch]
    push_cast
    ring
  rw [term,h,← power_val,mul_assoc,← Units.val_mul,correction,div_mul_cancel]

theorem other_level (p : Param) :
    1-level p = ((((legTwo p).val:ℝ)^2:ℝ):ℂ) := by
  rw [squared_level,sub_eq_iff_eq_add,← Complex.ofReal_add,add_comm,sum_squared,
    Complex.ofReal_one]

theorem sample_zero (h : Row f E a b c) (hp : p ∈ E) (γ : ℂ) :
    powerTest (a * correction f γ (legOne p)) (b * correction f γ (legTwo p))
      c (γ/2) (level p) = 0 := by
  rw [powerTest,other_level,term_power,squared_level,term_power]
  exact h p hp

def bad (f : D → ℂˣ) (a c γ : ℂ) (E : Set Param) :=
  {p | p ∈ E ∧ ¬(γ = 0 ∨ (γ = 2 ∧ a * correction f γ (legOne p) = -c))}

theorem bad_test {K : Set ℂ} (h : Row f E a b c) (hp : p ∈ bad f a c γ E) (hk : level p ∈ K) :
    level p ∈ exceptionalZeros K (a * correction f γ (legOne p))
      (b * correction f γ (legTwo p)) c (γ/2) := by
  refine ⟨hk,sample_zero h hp.1 _,fun he => hp.2 ?_⟩
  rcases he with hh | ⟨hh,ht⟩
  · exact Or.inl (by linear_combination 2*hh)
  exact Or.inr ⟨by linear_combination 2*hh,ht⟩

end Pythagorean.Local

