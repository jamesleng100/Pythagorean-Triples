import Pythagorean.CubeStructure

/-!
# A low frequency after a fixed change of variables on the prime cycle
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset
open scoped ComplexConjugate

namespace Fejer

section
variable {M : ℕ} [NeZero M]

def wave (a x : ZMod M) := ZMod.stdAddChar (a*x)

theorem wave_norm (a x : ZMod M) : ‖wave a x‖ = 1 :=
  Circle.norm_coe _

theorem wave_add (a x y : ZMod M) : wave a (x+y) = wave a x * wave a y := by
  rw [wave,mul_add,AddChar.map_add_eq_mul]
  rfl

theorem wave_shift (a x y : ZMod M) :
    ‖wave a (x+y) - wave a x‖ = ‖wave a y - 1‖ := by
  rw [wave_add,← mul_sub_one,norm_mul,wave_norm,one_mul]

end

variable {M : ℕ} [Fact M.Prime]

theorem small_angle (k : ℤ) :
    ‖ZMod.stdAddChar (k : ZMod M) - 1‖ * M ≤ 2 * Real.pi * |(k:ℝ)| := by
  have hp : 0 < M := (Fact.out : M.Prime).pos
  have he : ZMod.stdAddChar (k : ZMod M) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k:ℝ) / M : ℝ):ℂ)) := by
    rw [ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  rw [he]
  refine (mul_le_mul_of_nonneg_right Real.norm_exp_I_mul_ofReal_sub_one_le
    (Nat.cast_nonneg M)).trans_eq ?_
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M),div_mul_cancel₀ _ (by positivity)]

def freq (Q i j : ℕ) : ZMod M := ((i:ZMod M) - j) / Q

theorem wave_slow {Q W i j : ℕ} (hQ : (Q:ZMod M) ≠ 0) (hi : i < W) (hj : j < W)
    (x : ZMod M) :
    ‖wave (freq Q i j) (x+(Q:ZMod M)) - wave (freq Q i j) x‖ * M ≤ 2 * Real.pi * W := by
  rw [wave_shift,wave,freq,div_mul_cancel₀ _ hQ]
  have h := small_angle (M := M) ((i:ℤ) - j)
  push_cast at h
  refine h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (by positivity))
  · linarith [Nat.cast_nonneg (α := ℝ) i,show (j:ℝ) < W by exact_mod_cast hj]
  linarith [Nat.cast_nonneg (α := ℝ) j,show (i:ℝ) < W by exact_mod_cast hi]

end Fejer
end Pythagorean.Cube

