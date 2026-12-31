import Pythagorean.PositiveDefinite
import Pythagorean.OverlapCount

/-!
# Fourier coefficients of a normalized finite kernel
-/

noncomputable section

namespace Pythagorean.Spectrum

open MeasureTheory Finset

variable {c : D → ℝ} {F : Finset D}

theorem Definite.single_integral (h : Definite c) (q a b : D) :
    (∫ ω, value q ω * (value (a/b) ω * (c (a/b) : ℂ)) ∂haar) =
      if q*a = b then (c q : ℂ) else 0 := by
  simp only [← mul_assoc,← value_mul,integral_mul_const,← mul_div_assoc]
  by_cases he : q*a = b
  · have hh : a/b = q⁻¹ := by rw [← he,div_eq_mul_inv,mul_inv_rev,mul_inv_cancel_left]
    simp only [if_true,hh,h.symm,he,div_self',value_one,integral_const,probReal_univ,
      one_smul,one_mul]
  · rw [orthogonal (mt div_eq_one.mp he),zero_mul,if_neg he]

theorem Definite.coefficient_formula (h : Definite c) (F : Finset D) (q : D) :
    (∫ ω, value q ω * kernel c F ω ∂haar) = ((inside F q).card:ℂ) * c q := by
  have hi (a b) : Integrable (fun ω => value q ω * (value (a/b) ω * (c (a/b):ℂ))) haar :=
    ((continuous_value q).mul ((continuous_value _).mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [kernel,Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  have hh (a) : (∫ ω, ∑ b ∈ F, value q ω * (value (a/b) ω * (c (a/b):ℂ)) ∂haar) =
      if q*a ∈ F then (c q:ℂ) else 0 := by
    rw [integral_finsetSum _ (fun b _ => hi a b)]
    simp only [h.single_integral,Finset.sum_ite_eq]
  simp_rw [hh]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

def density (c : D → ℝ) (F : Finset D) (ω : Ω) : ℝ := (kernel c F ω).re / F.card

theorem continuous_density (c : D → ℝ) (F : Finset D) : Continuous (density c F) :=
  (Complex.continuous_re.comp (continuous_kernel c F)).div_const _

theorem Definite.positive_density (h : Definite c) (F : Finset D) (ω) : 0 ≤ density c F ω :=
  div_nonneg (h.kernel_nonneg F ω) (by positivity)

theorem Definite.density_integral (h : Definite c) (F : Finset D) (q : D) :
    (∫ ω, density c F ω • value q ω ∂haar) = ((coefficient F q * c q:ℝ):ℂ) := by
  have he (ω) : density c F ω • value q ω =
      value q ω * kernel c F ω / (F.card:ℂ) := by
    rw [density,Complex.real_smul,Complex.ofReal_div,h.kernel_real,Complex.ofReal_natCast]
    ring
  simp only [he,integral_div,h.coefficient_formula,coefficient,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_natCast]
  ring

end Pythagorean.Spectrum
