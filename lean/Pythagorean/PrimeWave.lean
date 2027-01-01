import Pythagorean.CubeStructure

/-!
# Autocorrelation of a nonprincipal character on a prime field

The prime field is itself the ambient cyclic group. This lets us estimate
the structured convolution by its second moment on the whole field.
-/

noncomputable section

namespace Pythagorean.PrimeWave

open Finset
open scoped Classical ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}

theorem conjugate (χ : MulChar (ZMod p) ℂ) (a : ZMod p) :
    conj (χ a) = χ⁻¹ a := MulChar.star_apply' χ a

theorem correlation_diag (χ : MulChar (ZMod p) ℂ) (a : ZMod p) :
    (∑ x, χ (x-a) * conj (χ (x-a))) = (p:ℂ)-1 := by
  have he (x : ZMod p) : χ (x-a) * conj (χ (x-a)) =
      (1:ℂ) - if x = a then 1 else 0 := by
    by_cases hx : x = a
    · simp [hx,χ.map_zero]
    rw [conjugate,← MulChar.mul_apply,mul_inv_cancel,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx)),if_neg hx,sub_zero]
  simp only [he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,ZMod.card]
  simp

theorem correlation_off (hχ : χ ≠ 1) {a b : ZMod p} (h : a ≠ b) :
    (∑ x, χ (x-a) * conj (χ (x-b))) = -1 := by
  let e := (Equiv.mulLeft₀ (b-a) (sub_ne_zero.mpr h.symm)).trans (Equiv.addRight a)
  have hx (t : ZMod p) : e t - a = (b-a)*t := by
    change (b-a)*t+a-a = _
    ring
  have hy (t : ZMod p) : e t - b = (a-b)*(1-t) := by
    change (b-a)*t+a-b = _
    ring
  have hu : χ (b-a)*χ⁻¹ (a-b)*χ (-1) = 1 := by
    rw [mul_right_comm,← map_mul,show (b-a)*(-1) = a-b by ring,
      ← MulChar.mul_apply,mul_inv_cancel,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))]
  rw [← Equiv.sum_comp e (fun x => χ (x-a) * conj (χ (x-b)))]
  calc
    _ = χ (b-a)*χ⁻¹ (a-b) * jacobiSum χ χ⁻¹ := by
      rw [jacobiSum,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [hx,hy,conjugate,map_mul,map_mul]
      ring
    _ = -1 := by rw [jacobiSum_nontrivial_inv hχ,mul_neg,hu]

theorem correlation (hχ : χ ≠ 1) (a b : ZMod p) :
    (∑ x, χ (x-a) * conj (χ (x-b))) = (if a = b then (p:ℂ) else 0)-1 := by
  by_cases h : a = b
  · rw [h,if_pos rfl,correlation_diag]
  rw [if_neg h,zero_sub,correlation_off hχ h]

end Pythagorean.PrimeWave

