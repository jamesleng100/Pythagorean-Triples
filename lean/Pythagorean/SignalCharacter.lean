import Pythagorean.SignalGram
import Pythagorean.LocalCells

/-!
# Recovering the Archimedean character without choosing a frequency
-/

noncomputable section

namespace Pythagorean.Signal.Data

open Local
open scoped ComplexConjugate

variable {ι : Type} (d : Signal.Data ι) (h : d.value 0 ≠ 0)

theorem norm_value (t : ℝ) : ‖d.value t‖ = ‖d.value 0‖ := by
  have he := d.gram_eq 0 t
  rw [add_zero,Complex.mul_conj,Complex.mul_conj,Complex.ofReal_inj,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at he
  nlinarith [norm_nonneg (d.value t),norm_nonneg (d.value 0)]

include h in
theorem value_ne (t : ℝ) : d.value t ≠ 0 :=
  norm_ne_zero_iff.mp ((d.norm_value t).trans_ne (norm_ne_zero_iff.mpr h))

include h in
theorem product_eq (s t : ℝ) :
    d.value (s+t) * d.value 0 = d.value s * d.value t := by
  have hs := d.gram_eq 0 s
  rw [add_zero] at hs
  have hn : conj (d.value s) ≠ 0 := by simp [d.value_ne h s]
  apply mul_right_cancel₀ hn
  calc
    _ = (d.value (s+t) * conj (d.value s)) * d.value 0 := by ring
    _ = (d.value s * conj (d.value s)) * d.value t := by
      rw [d.gram_eq t s,hs]
      ring
    _ = _ := by ring

def archPhase : D →* Circle where
  toFun q := ⟨d.value (arch q) / d.value 0,by
    apply Metric.mem_sphere_zero_iff_norm.mpr
    rw [norm_div,d.norm_value,div_self (norm_ne_zero_iff.mpr h)]⟩
  map_one' := by
    apply Subtype.ext
    change d.value (arch 1) / d.value 0 = (1:ℂ)
    rw [arch_one,div_self h]
  map_mul' q r := by
    apply Subtype.ext
    change d.value (arch (q*r)) / d.value 0 =
      d.value (arch q) / d.value 0 * (d.value (arch r) / d.value 0)
    rw [arch_mul,div_mul_div_comm,← d.product_eq h,mul_div_mul_right _ _ h]

theorem archPhase_apply (q : D) : (d.archPhase h q:ℂ) = d.value (arch q) / d.value 0 := rfl

theorem archPhase_prime {p : ℕ} (hp : 0 < p) :
    (d.archPhase h (posNat p):ℂ) = d.value (Real.log p) / d.value 0 := by
  rw [archPhase_apply,arch,posNat_val hp,Rat.cast_natCast]

end Pythagorean.Signal.Data

