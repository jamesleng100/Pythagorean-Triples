import Pythagorean.FHChord
import Pythagorean.FejerKernel

/-!
# Positivity and the Fourier expansion of the Fejér weight
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset
open scoped ComplexConjugate

namespace Fejer

variable {M : ℕ} [Fact M.Prime]

open Sieve Concentration

def dirichlet (Q W : ℕ) (x : ZMod M) :=
  ∑ i ∈ range W, wave ((i:ZMod M)/(Q:ZMod M)) x

theorem weight_square (Q W : ℕ) (x : ZMod M) :
    weight Q W x = ((‖dirichlet Q W x‖^2 / W : ℝ) : ℂ) := by
  rw [weight,Complex.ofReal_div,Complex.ofReal_natCast,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,dirichlet,map_sum,sum_mul]
  apply congrArg (· / (W:ℂ))
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [freq,sub_div,sub_eq_add_neg,wave_plus,wave_neg]

theorem weight_real (Q W : ℕ) (x : ZMod M) : weight Q W x = (‖weight Q W x‖:ℂ) := by
  rw [weight_square,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem weight_conj (Q W : ℕ) (x : ZMod M) : conj (weight Q W x) = weight Q W x := by
  rw [weight_square,Complex.conj_ofReal]

theorem fourier_weight_neg (Q W : ℕ) (a : ZMod M) :
    fourier (weight Q W) (-a) = conj (fourier (weight Q W) a) := by
  rw [fourier,fourier,← mean_conj]
  simp only [map_mul,weight_conj,wave_neg]

theorem sum_mean {I J : Type} [Fintype I] (s : Finset J) (f : J → I → ℂ) :
    cmean (fun t => ∑ j ∈ s, f j t) = ∑ j ∈ s, cmean (f j) := by
  simp only [cmean,← sum_div]
  rw [sum_comm]

theorem fourier_weight_sum (Q W : ℕ) (a : ZMod M) :
    fourier (weight Q W) a =
      (∑ i ∈ range W, ∑ j ∈ range W, if freq Q i j + a = 0 then (1:ℂ) else 0) / W := by
  have h (x : ZMod M) : weight Q W x * wave a x =
      (∑ i ∈ range W, ∑ j ∈ range W, wave (freq Q i j + a) x) * (W:ℂ)⁻¹ := by
    rw [weight,div_mul_eq_mul_div,div_eq_mul_inv]
    simp only [sum_mul,wave_plus]
  simp only [fourier,h,mean_mul_right,sum_mean (range W) (fun i x =>
    ∑ j ∈ range W, wave (freq Q i j + a) x)]
  have he (i : ℕ) := sum_mean (range W) (fun j => wave (freq Q i j + a))
  simp only [he,wave_avg,div_eq_mul_inv]

end Fejer
end Pythagorean.Cube
