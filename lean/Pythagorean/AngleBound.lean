import Mathlib

/-!
# Two estimates on angular distance in the unit circle
-/

noncomputable section

namespace Pythagorean.Concentration

open Real
open scoped InnerProductSpace

def wave (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem wave_arg (z : Circle) : wave (Complex.arg z) = z := by
  have he := Complex.norm_mul_exp_arg_mul_I (z:ℂ)
  rw [Circle.norm_coe,Complex.ofReal_one,one_mul] at he
  exact he

theorem chord (x : ℝ) : ‖wave x - 1‖^2 = 4 * (Real.sin (x/2))^2 := by
  have he : ⟪wave x,(1:ℂ)⟫_ℝ = Real.cos x := by
    rw [real_inner_comm,Complex.inner,map_one,mul_one]
    exact Complex.exp_ofReal_mul_I_re _
  have hh := Real.cos_two_mul_eq_one_sub (x/2)
  rw [show 2*(x/2) = x by ring] at hh
  rw [norm_sub_sq_real,wave_norm,norm_one,he,hh]
  ring

theorem arc_upper (x y : ℝ) : ‖wave x - wave y‖ ≤ |x-y| := by
  have he : wave x - wave y = (wave (x-y)-1) * wave y := by
    rw [sub_mul,one_mul,← wave_add,sub_add_cancel]
  rw [he,norm_mul,wave_norm,mul_one]
  have hh := Real.sin_sq_le_sq (x := (x-y)/2)
  have hs : ‖wave (x-y) - 1‖^2 ≤ |x-y|^2 := by
    rw [chord,sq_abs]
    nlinarith
  exact le_of_sq_le_sq hs (abs_nonneg _)

theorem angle_bound (z : Circle) :
    |Complex.arg z| ≤ Real.pi / 2 * ‖(z:ℂ)-1‖ := by
  let x := Complex.arg z
  have hh : |x/2| ≤ Real.pi/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
  have hs := Real.mul_abs_le_abs_sin hh
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
  have he : ‖(z:ℂ)-1‖ = 2 * |Real.sin (x/2)| := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ (by positivity)
      rw [← wave_arg z,chord,mul_pow,sq_abs]
      unfold x
      norm_num
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [← wave_arg z,chord,mul_pow,sq_abs]
      unfold x
      norm_num
  rw [he]
  change |x| ≤ _
  have hp := Real.pi_pos
  field_simp at hs
  nlinarith

theorem angle_sq_bound (z : Circle) :
    (Complex.arg z)^2 ≤ (Real.pi/2)^2 * ‖(z:ℂ)-1‖^2 := by
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (angle_bound z) 2

end Pythagorean.Concentration
