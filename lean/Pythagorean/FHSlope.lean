import Pythagorean.FHMultiplier

/-!
# Fourier support and preservation of small frequencies
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset
open scoped ComplexConjugate

namespace Fejer

variable {M : ℕ} [Fact M.Prime]

open Sieve Concentration
variable {Q W : ℕ}

theorem slope (hQ : (Q:ZMod M) ≠ 0) (hw : 2*W ≤ M) (hp : 0 < W) (a : ZMod M) :
    ‖1 - fourier (weight Q W) a‖ ≤ (length ((Q:ZMod M)*a):ℝ) / W := by
  let k := length ((Q:ZMod M)*a)
  rw [multiplier hQ hw]
  have hm : (W:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [← div_self hm,← sub_div]
  rw [norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_sub (Nat.sub_le W k),Complex.norm_natCast]
  exact Nat.cast_le.mpr (show W-(W-k) ≤ k by omega)

theorem support (hQ : (Q:ZMod M) ≠ 0) (hw : 2*W ≤ M) (a : ZMod M)
    (ha : fourier (weight Q W) a ≠ 0) : length ((Q:ZMod M)*a) < W := by
  by_contra! hh
  apply ha
  rw [multiplier hQ hw,Nat.sub_eq_zero_of_le hh,Nat.cast_zero,zero_div]

theorem multiplier_norm (hQ : (Q:ZMod M) ≠ 0) (hw : 2*W ≤ M) (hp : 0 < W)
    (a : ZMod M) : ‖fourier (weight Q W) a‖ ≤ 1 := by
  rw [multiplier hQ hw,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact (div_le_one (by positivity : (0:ℝ) < W)).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))

end Fejer
end Pythagorean.Cube
