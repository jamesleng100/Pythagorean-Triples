import Pythagorean.SeparateCharacters
import Pythagorean.Action

/-!
# Wrapping a bounded interval injectively into the circle
-/

noncomputable section

namespace Pythagorean.CompactCharacters

open Set

theorem wrap_eq {x y : ℝ} (h : wrap x = wrap y) (hd : |x-y| < 1) : x = y := by
  obtain ⟨n,hn⟩ := (wrap_zero (x-y)).mp (by rw [map_sub,h,sub_self])
  rw [← hn] at hd
  have hh : |n| < (1:ℤ) := by exact_mod_cast hd
  rw [abs_lt] at hh
  have he : n = 0 := by omega
  rw [he,Int.cast_zero] at hn
  exact sub_eq_zero.mp hn.symm

def scale (C : ℝ) (x : ℝ) : Torus := Multiplicative.ofAdd (wrap (x/(2*C+1)))

theorem continuous_scale (C : ℝ) : Continuous (scale C) :=
  continuous_wrap.comp (continuous_id.div_const _)

theorem scale_add (C x y : ℝ) : scale C (x+y) = scale C x * scale C y := by
  unfold scale
  rw [add_div,map_add]
  rfl

theorem scale_injective {C x y : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C)
    (he : scale C x = scale C y) : x = y := by
  have hc : 0 < 2*C+1 := by linarith [abs_nonneg x]
  suffices h : x/(2*C+1) = y/(2*C+1) by
    have hh := congrArg (fun v : ℝ => v*(2*C+1)) h
    simpa only [div_mul_cancel₀ _ hc.ne'] using hh
  apply wrap_eq (congrArg Multiplicative.toAdd he)
  rw [← sub_div,abs_div,abs_of_pos hc,div_lt_one hc]
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp hx,abs_le.mp hy]

def real_character (C : ℝ) (U : D → ℝ) (hU : ∀ q r, U (q*r) = U q + U r) :
    D →* Torus where
  toFun q := scale C (U q)
  map_one' := by
    have hh := hU 1 1
    rw [one_mul] at hh
    have he : U 1 = 0 := by linarith
    simp [he,scale]
  map_mul' q r := by rw [hU,scale_add]

end Pythagorean.CompactCharacters
