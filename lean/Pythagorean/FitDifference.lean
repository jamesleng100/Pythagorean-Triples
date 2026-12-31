import Pythagorean.AdditiveInput

/-!
# Removing a common offset from two approximate equations
-/

noncomputable section

namespace Pythagorean.Infinitesimal

variable {a b ε x y c : ℝ}

theorem residual_size (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) (x y : ℝ) :
    |x| + |y| ≤ 2*|a*x+b*y| + |x-y| := by
  have h₁ : |x| ≤ |a*x+b*y| + b*|x-y| := by
    have he : a*x+b*y + b*(x-y) = x := by linear_combination x*h
    simpa only [he,abs_mul,abs_of_nonneg hb] using abs_add_le (a*x+b*y) (b*(x-y))
  have h₂ : |y| ≤ |a*x+b*y| + a*|x-y| := by
    have he : a*x+b*y - a*(x-y) = y := by linear_combination y*h
    simpa only [he,abs_mul,abs_of_nonneg ha] using abs_sub (a*x+b*y) (a*(x-y))
  linarith [congrArg (· * |x-y|) h]

theorem residual_lt (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (he : 0 ≤ ε) (hs : 4*ε ≤ 1) (hf : fit ε a b (x-c) (y-c)) :
    |b*y+a*x-c| < 2*ε*|x-y| := by
  have hid : a*(x-c)+b*(y-c) = b*y+a*x-c := by linear_combination -c*h
  have ht := residual_size ha hb h (x-c) (y-c)
  rw [hid,sub_sub_sub_cancel_right] at ht
  unfold fit at hf
  rw [hid] at hf
  have hh := hf.trans_le (mul_le_mul_of_nonneg_left ht he)
  nlinarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (b*y+a*x-c))]

def evalRow (a x y : ℝ) := y + a*(x-y)

def rowSize (x y u v : ℝ) := |x-y| + |u-v| + |y-v|

theorem fit_difference {a' b' u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (h' : a'+b' = 1)
    (he : 0 ≤ ε) (hs : 4*ε ≤ 1) (hf : fit ε a b (x-c) (y-c))
    (hf' : fit ε a' b' (u-c) (v-c)) :
    |evalRow a x y - evalRow a' u v| < 2*ε*rowSize x y u v := by
  have h₁ := residual_lt ha hb h he hs hf
  have h₂ := residual_lt ha' hb' h' he hs hf'
  have hw : evalRow a x y - evalRow a' u v =
      (b*y+a*x-c) - (b'*v+a'*u-c) := by
    unfold evalRow
    linear_combination -y*h + v*h'
  rw [hw,rowSize]
  refine (abs_sub _ _).trans_lt ?_
  nlinarith [mul_nonneg he (abs_nonneg (y-v))]

end Pythagorean.Infinitesimal

