import Pythagorean.SignalWindow
import Pythagorean.SignalSparse

/-!
# A nonzero mean forces the limiting prime phase to be pretentious
-/

noncomputable section

namespace Pythagorean.Signal.Data

open Real Sieve Finset

variable {ι : Type} (d : Signal.Data ι) (h : d.value 0 ≠ 0)

theorem deviation_eq {p : ℕ} (hp : 0 < p) :
    d.deviation 0 p = (((d.χ / d.archPhase h) (posNat p):ℂ)-1)*d.value 0 := by
  have hu : (d.archPhase h (posNat p):ℂ) * d.value (-log p) = d.value 0 := by
    rw [d.archPhase_prime h hp,div_mul_eq_mul_div,← d.product_eq h,add_neg_cancel,
      mul_div_cancel_right₀ _ h]
  have hw : (d.archPhase h (posNat p):ℂ) ≠ 0 := by simp
  rw [deviation,zero_sub,MonoidHom.div_apply,Circle.coe_div,sub_mul,one_mul,
    div_mul_eq_mul_div,div_eq_mul_inv]
  have he := (eq_div_iff_mul_eq hw).mpr (by rw [mul_comm]; exact hu :
    d.value (-log p) * (d.archPhase h (posNat p):ℂ) = d.value 0)
  rw [he,div_eq_mul_inv]
  ring

theorem discrepancy : SmallDiscrepancy (d.χ / d.archPhase h) := by
  have hp := norm_pos_iff.mpr h
  refine summable_outside d.sparse _ (M := 2/‖d.value 0‖^2) ?_
  intro s hs
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans (sum_le_sum fun p hmem => ?_) (d.bessel 0 s hs)
  rw [d.deviation_eq h (hs p hmem).1.pos,norm_mul,mul_pow]
  exact le_of_eq (by ring)

include h in
theorem pretends : Pretends d.χ := ⟨d.archPhase h,d.local_phase h,d.discrepancy h⟩

end Pythagorean.Signal.Data

