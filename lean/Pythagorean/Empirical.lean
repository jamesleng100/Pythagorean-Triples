import Pythagorean.Symbol

/-!
# Finitely many equally likely choices, allowing coincident shapes
-/

noncomputable section

namespace Pythagorean.Weights

open Finset
open scoped ENNReal Classical

variable {I : Type} [Fintype I] [Nonempty I] (f : I → Param)

def empirical : Weights where
  shapes := univ.image f
  mass p := ∑ i, if f i = p then (Fintype.card I : ℝ≥0∞)⁻¹ else 0
  total := by
    rw [sum_comm]
    have h (i : I) : f i ∈ univ.image f := mem_image_of_mem f (mem_univ i)
    simp only [sum_ite_eq,h,if_true,sum_const,card_univ,nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)

theorem sample_real (p) : ((empirical f).mass p).toReal =
    ∑ i, if f i = p then (Fintype.card I:ℝ)⁻¹ else 0 := by
  dsimp only [empirical]
  rw [ENNReal.toReal_sum]
  · refine sum_congr rfl fun i _ => ?_
    by_cases he : f i = p <;> simp [he]
  · intro i _
    split <;> finiteness

theorem sample_mean (g : Param → ℝ) :
    (empirical f).mean g = (∑ i, g (f i)) / Fintype.card I := by
  unfold mean
  simp only [sample_real,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,div_eq_inv_mul,mul_sum]
  have h (i : I) : f i ∈ (empirical f).shapes := mem_image_of_mem f (mem_univ i)
  simp only [sum_ite_eq,h,if_true]

open Pythagorean.Spectrum

theorem sample_symbol (r : Param → D) (ω : Ω) :
    (Polynomial.average (empirical f) r).symbol ω =
      (∑ i, value (r (f i)) ω) / Fintype.card I := by
  simp only [Polynomial.symbol,Polynomial.average,sample_real,Finset.sum_smul,
    ite_smul,zero_smul]
  rw [sum_comm,div_eq_inv_mul,mul_sum]
  have h (i : I) : f i ∈ (empirical f).shapes := mem_image_of_mem f (mem_univ i)
  simp only [sum_ite_eq,h,if_true,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]

end Pythagorean.Weights
