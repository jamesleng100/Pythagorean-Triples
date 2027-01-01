import Pythagorean.HKFourier

/-!
# Distance of a residue from zero and a lower bound for the chord
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset
open scoped ComplexConjugate

namespace Fejer

variable {M : ℕ} [Fact M.Prime]

def length (a : ZMod M) := min a.val (-a).val

theorem length_neg (a : ZMod M) : length (-a) = length a := by
  rw [length,length,neg_neg,min_comm]

theorem length_mul (k : ℕ) (a : ZMod M) : length ((k:ZMod M)*a) ≤ k * length a := by
  have hk : (k:ZMod M).val ≤ k := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  have he (b : ZMod M) : ((k:ZMod M)*b).val ≤ k*b.val :=
    (ZMod.val_mul_le _ _).trans (Nat.mul_le_mul_right _ hk)
  rw [length,length,← mul_neg,mul_min_of_nonneg _ _ (Nat.zero_le _)]
  exact min_le_min (he _) (he _)

theorem wave_neg (a x : ZMod M) : wave (-a) x = conj (wave a x) := by
  have h := wave_sub a 0 x
  rw [zero_sub,show wave a 0 = 1 by simp [wave],one_mul] at h
  rw [← h,wave,wave,neg_mul,mul_neg]

theorem chord_half (a : ZMod M) (ha : 2*a.val ≤ M) :
    4 * (a.val:ℝ) ≤ ‖wave a 1 - 1‖ * M := by
  have hm : 0 < M := (Fact.out : M.Prime).pos
  have hm' : 0 < (M:ℝ) := by positivity
  let t := 2 * (a.val:ℝ) / M
  have ht : t ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast ha)
  have he : wave a 1 = Complex.exp (Complex.I * ((Real.pi * t : ℝ):ℂ)) := by
    rw [wave,mul_one]
    have hh : ZMod.stdAddChar (↑(a.val:ℤ) : ZMod M) =
        Complex.exp (Complex.I * ((Real.pi * t : ℝ):ℂ)) := by
      rw [ZMod.stdAddChar_coe]
      unfold t
      push_cast
      ring_nf
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hh
  have h₁ : t ≤ |Real.sin (Real.pi*t/2)| := by
    rw [show Real.pi*t/2 = Real.pi/2*t by ring]
    exact (Real.le_sin_mul (by unfold t; positivity) ht).trans (le_abs_self _)
  have h₂ : ‖wave a 1 - 1‖ = 2 * |Real.sin (Real.pi*t/2)| := by
    rw [he,Complex.norm_exp_I_mul_ofReal_sub_one]
    simp
  rw [h₂]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ zero_le_two) hm'.le)
  unfold t
  rw [mul_assoc,div_mul_cancel₀ _ hm'.ne']
  exact le_of_eq (by ring)

theorem chord (a : ZMod M) : 4 * (length a:ℝ) ≤ ‖wave a 1 - 1‖ * M := by
  by_cases h : 2*a.val ≤ M
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _))
      (by norm_num : (0:ℝ) ≤ 4)).trans (chord_half a h)
  haveI : NeZero a := ⟨fun he => by simp [he] at h⟩
  have ht : 2*(-a).val ≤ M := by rw [ZMod.val_neg_of_ne_zero]; omega
  have he := chord_half (-a) ht
  rw [wave_neg,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj] at he
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _))
    (by norm_num : (0:ℝ) ≤ 4)).trans he

end Fejer
end Pythagorean.Cube
