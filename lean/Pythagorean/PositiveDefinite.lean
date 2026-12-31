import Pythagorean.Spectrum

/-!
# Nonnegative trigonometric polynomials from positive definite functions
-/

noncomputable section

namespace Pythagorean.Spectrum

open MeasureTheory
open scoped ComplexConjugate

structure Definite (c : D → ℝ) : Prop where
  one : c 1 = 1
  symm : ∀ q, c (q⁻¹) = c q
  positive : ∀ (F : Finset D) (f : D → ℝ), 0 ≤ ∑ a ∈ F, ∑ b ∈ F, f a * f b * c (a/b)

variable {c : D → ℝ}

theorem Definite.corr_bound (h : Definite c) (q : D) : |c q| ≤ 1 := by
  by_cases he : q = 1
  · rw [he,h.one,abs_one]
  have hn : q ∉ ({1} : Finset D) := by simpa using he
  have h₁ := h.positive {q,1} (fun _ => 1)
  have h₂ := h.positive {q,1} (fun x => if x = q then 1 else -1)
  simp only [Finset.sum_insert hn,Finset.sum_singleton,div_self',div_one,one_div,h.symm,
    h.one,if_pos rfl,if_neg (Ne.symm he)] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

theorem value_one (ω) : value 1 ω = 1 := by rw [value,map_one,Circle.coe_one]

theorem value_mul (q r) (ω) : value (q*r) ω = value q ω * value r ω := by
  simp only [value,map_mul,Circle.coe_mul]

theorem value_inv (q) (ω) : value (q⁻¹) ω = conj (value q ω) := by
  rw [value,map_inv,Circle.coe_inv_eq_conj]
  rfl

theorem value_div (q r) (ω) :
    (value (q/r) ω).re = (value q ω).re * (value r ω).re + (value q ω).im * (value r ω).im := by
  rw [div_eq_mul_inv,value_mul,value_inv,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def kernel (c : D → ℝ) (F : Finset D) (ω : Ω) : ℂ :=
  ∑ a ∈ F, ∑ b ∈ F, value (a/b) ω * (c (a/b) : ℂ)

theorem continuous_kernel (c : D → ℝ) (F : Finset D) : Continuous (kernel c F) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (continuous_value _).mul continuous_const

theorem Definite.kernel_nonneg (h : Definite c) (F : Finset D) (ω : Ω) :
    0 ≤ (kernel c F ω).re := by
  have h₁ := h.positive F (fun a => (value a ω).re)
  have h₂ := h.positive F (fun a => (value a ω).im)
  simp only [kernel,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,value_div,add_mul,Finset.sum_add_distrib]
  exact add_nonneg h₁ h₂

theorem Definite.kernel_real (h : Definite c) (F : Finset D) (ω : Ω) :
    ((kernel c F ω).re : ℂ) = kernel c F ω := by
  have hc : conj (kernel c F ω) = kernel c F ω := by
    simp only [kernel,map_sum,map_mul,Complex.conj_ofReal,← value_inv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [inv_div,← h.symm (b/a),inv_div]
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hc
  rw [hr,Complex.ofReal_re]

end Pythagorean.Spectrum
