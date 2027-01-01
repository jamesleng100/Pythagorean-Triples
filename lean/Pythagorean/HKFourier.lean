import Pythagorean.FejerWave
import Pythagorean.HKMoment

/-!
# Normalized Fourier coefficients on a prime cycle
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset
open scoped ComplexConjugate

namespace Fejer

variable {M : ℕ} [Fact M.Prime]

open Sieve

theorem wave_sum (a : ZMod M) : ∑ x, wave a x = if a = 0 then (M:ℂ) else 0 := by
  split_ifs with h
  · simp only [wave,h,zero_mul,AddChar.map_zero_eq_one,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,mul_one]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M h)

theorem wave_avg (a : ZMod M) : cmean (wave a) = if a = 0 then (1:ℂ) else 0 := by
  rw [cmean,wave_sum,ZMod.card]
  split
  · exact div_self (Nat.cast_ne_zero.mpr (Fact.out : M.Prime).ne_zero)
  exact zero_div _

theorem wave_sub (a x y : ZMod M) : wave a (x-y) = wave a x * conj (wave a y) := by
  simp only [wave,mul_sub,ZMod.stdAddChar_apply,AddChar.map_sub_eq_div,div_eq_mul_inv,
    Circle.coe_mul,Circle.coe_inv_eq_conj]
  rw [← Circle.coe_inv_eq_conj,Circle.coe_inv]

theorem wave_plus (a b x : ZMod M) : wave (a+b) x = wave a x * wave b x := by
  rw [wave,add_mul,AddChar.map_add_eq_mul]
  rfl

def fourier (f : ZMod M → ℂ) (a : ZMod M) := cmean fun x => f x * wave a x

def corr (f : ZMod M → ℂ) (x : ZMod M) := cmean (diff x f)

theorem fourier_corr (f : ZMod M → ℂ) (a : ZMod M) :
    fourier (corr f) a = (‖fourier f a‖^2 : ℝ) := by
  let g x := f x * wave a x
  have hh (x t : ZMod M) : diff t f x * wave a t = g (x+t) * conj (g x) := by
    have hu : wave a t = wave a (x+t) * conj (wave a x) := by
      rw [← wave_sub,add_sub_cancel_left]
    rw [diff,hu]
    unfold g
    rw [map_mul]
    ring
  change cmean (fun t => cmean (diff t f) * wave a t) = (‖cmean g‖^2 : ℝ)
  simp_rw [← mean_mul_right,hh]
  exact Scale.diff_mean g

theorem fourier_sum (f : ZMod M → ℂ) : ∑ a, fourier f a = f 0 := by
  have he (x : ZMod M) : ∑ a, wave a x = if x = 0 then (M:ℂ) else 0 := by
    simpa only [wave,mul_comm x] using wave_sum x
  simp only [fourier,cmean,← sum_div]
  rw [sum_comm]
  simp only [← mul_sum,he,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,ZMod.card]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Fact.out : M.Prime).ne_zero)

end Fejer
end Pythagorean.Cube
