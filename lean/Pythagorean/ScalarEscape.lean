import Pythagorean.RealModulus

/-!
# A positive complex equation of infinite image approaches one target
-/

noncomputable section

namespace Pythagorean.Commuting

open Bohr Labels Set

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}
  {E : Set Param} {f : D → ℂˣ} {a b c x y : ℂ}

theorem modulus_compare (h : x+y+c = 0) (hc : 2*‖c‖ ≤ ‖x‖) :
    ‖x‖ ≤ 2*‖y‖ ∧ ‖y‖ ≤ 2*‖x‖ := by
  have h₁ := norm_add_le y c
  have h₂ := norm_add_le x c
  rw [show y+c = -x by linear_combination h,norm_neg] at h₁
  rw [show x+c = -y by linear_combination h,norm_neg] at h₂
  constructor <;> linarith [norm_nonneg x]

theorem log_compare (hx : x ≠ 0) (hy : y ≠ 0)
    (hh : ‖x‖ ≤ 2*‖y‖ ∧ ‖y‖ ≤ 2*‖x‖) :
    |Real.log ‖x‖ - Real.log ‖y‖| ≤ Real.log 2 := by
  have h₁ := Real.log_le_log (norm_pos_iff.mpr hx) hh.1
  have h₂ := Real.log_le_log (norm_pos_iff.mpr hy) hh.2
  rw [Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr hy)] at h₁
  rw [Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr hx)] at h₂
  rw [abs_le]
  constructor <;> linarith

theorem large_first_log {s t : ℂˣ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a*(s:ℂ) + b*(t:ℂ) + c = 0) (hc : 2*‖c‖ ≤ ‖a*(s:ℂ)‖) :
    |logSize s - logSize t| ≤ Real.log 2 + |Real.log ‖a‖ - Real.log ‖b‖| := by
  have hh := log_compare (mul_ne_zero ha s.ne_zero) (mul_ne_zero hb t.ne_zero)
    (modulus_compare h hc)
  rw [norm_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr s.ne_zero),
    Real.log_mul (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr t.ne_zero)] at hh
  unfold logSize
  rw [abs_le]
  have ht := abs_le.mp hh
  have hz := abs_le.mp (le_refl |Real.log ‖a‖ - Real.log ‖b‖|)
  constructor <;> linarith

theorem Row.small_first (h : Row f E a b c) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : RotationTest u P) (hd : FiniteDefect f) (he : ¬ Rare u P E)
    (hi : (range f).Infinite) {ε : ℝ} (hε : 0 < ε) :
    Rare u P {p | p ∈ E ∧ ε ≤ ‖lhs f p‖} := by
  obtain ⟨U,C,hU⟩ := logarithm hd
  have hn := h.nonzero_drift ha ht hd he hi hU
  let K := 2 * ‖c‖ / ‖a‖
  apply ((hU.first_escape hn ht (max (-Real.log ε) (Real.log K))).union
    (hU.ratio_escape hn ht (Real.log 2 + |Real.log ‖a‖ - Real.log ‖b‖|))).mono
  rintro p ⟨hp,hp'⟩
  by_cases h₁ : 2 * ‖c‖ ≤ ‖a * lhs f p‖
  · exact Or.inr (large_first_log ha hb (h _ hp) h₁)
  rw [norm_mul,← div_le_iff₀' (norm_pos_iff.mpr ha)] at h₁
  have hx : ‖lhs f p‖ ≤ K := (lt_of_not_ge h₁).le
  left
  change |Real.log ‖lhs f p‖| ≤ _
  rw [abs_le]
  exact ⟨by linarith [Real.log_le_log hε hp',le_max_left (-Real.log ε) (Real.log K)],
    (Real.log_le_log (hε.trans_le hp') hx).trans (le_max_right _ _)⟩

def Target (f : D → ℂˣ) (u : ι → Weights) (P : Ultrafilter ι) (E : Set Param) (v : ℂ) :=
  ∀ ε : ℝ, 0 < ε → Rare u P {p | p ∈ E ∧ ε ≤ ‖rhs f p - v‖}

theorem Row.target (h : Row f E a b c) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : RotationTest u P) (hd : FiniteDefect f) (he : ¬ Rare u P E)
    (hi : (range f).Infinite) : Target f u P E (-c/b) := by
  intro ε hε
  have ha' := norm_pos_iff.mpr ha
  have hb' := norm_pos_iff.mpr hb
  apply (h.small_first ha hb ht hd he hi (ε := ‖b‖*ε/‖a‖) (by positivity)).mono
  rintro p ⟨hp,hp'⟩
  have heq : b * (rhs f p - -c/b) = -(a * lhs f p) := by
    rw [mul_sub,mul_div_cancel₀ _ hb]
    linear_combination h p hp
  refine ⟨hp,(div_le_iff₀' ha').mpr ?_⟩
  rw [← norm_mul,← norm_neg (a * lhs f p),← heq,norm_mul]
  exact mul_le_mul_of_nonneg_left hp' hb'.le

end Pythagorean.Commuting

