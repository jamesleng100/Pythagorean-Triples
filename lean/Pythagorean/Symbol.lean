import Pythagorean.Polynomial
import Pythagorean.Spectrum

/-!
# Scalar symbols and their squared norms
-/

noncomputable section

namespace Pythagorean.Spectrum.Polynomial

open Finset
open scoped InnerProductSpace ComplexConjugate

variable (f g : Polynomial)

def symbol (ω : Ω) := ∑ i ∈ f.s, f.a i • value (f.q i) ω

theorem continuous_symbol : Continuous f.symbol :=
  continuous_finsetSum _ fun _ _ => continuous_const.smul (continuous_value _)

theorem symbol_sub (ω : Ω) : (f.sub g).symbol ω = f.symbol ω - g.symbol ω := by
  simp [symbol,sub,sum_disjSum,sub_eq_add_neg]

theorem symbol_mul (ω : Ω) : (f.mul g).symbol ω = f.symbol ω * g.symbol ω := by
  simp only [symbol,mul,sum_product,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [value, map_mul,Circle.coe_mul]
  simp only [value,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem value_inner (q r : D) (ω : Ω) :
    ⟪value q ω,value r ω⟫_ℝ = (value (q/r) ω).re := by
  rw [real_inner_comm,Complex.inner,div_eq_mul_inv,value,map_mul,Circle.coe_mul,
    map_inv,Circle.coe_inv_eq_conj]
  rfl

theorem symbol_sq (ω : Ω) :
    ‖f.symbol ω‖^2 =
      ∑ i ∈ f.s, ∑ j ∈ f.s, f.a i * f.a j * (value (f.q i/f.q j) ω).re := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [symbol,sum_inner,real_inner_smul_left]
  simp only [inner_sum,Finset.mul_sum,real_inner_smul_right,
    value_inner,← mul_assoc]

theorem symbol_bound (w : Weights) (r : Param → D) (ω : Ω) :
    ‖(average w r).symbol ω‖ ≤ 1 := by
  unfold symbol
  refine (norm_sum_le _ _).trans ?_
  simp [average,norm_smul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
    value,Weights.sum_toReal]

end Pythagorean.Spectrum.Polynomial
