import Pythagorean.ComplexMean
import Pythagorean.FiniteMean

/-!
# Finite averages used in the generalized von Neumann inequality
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration Finset
open scoped ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem exchange (f : X → Y → ℂ) :
    cmean (fun x => cmean (f x)) = cmean (fun y => cmean fun x => f x y) := by
  simp only [cmean,← Finset.sum_div]
  rw [sum_comm]
  ring

theorem swap (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg fun x => f x y) := by
  simp only [avg,← Finset.sum_div]
  rw [sum_comm]
  ring

theorem translate [AddCommGroup X] (f : X → ℂ) (a : X) :
    cmean (fun x => f (x+a)) = cmean f := by
  rw [cmean,cmean]
  exact congrArg (· / (Fintype.card X : ℂ)) (Equiv.sum_comp (Equiv.addRight a) f)

theorem shift [AddCommGroup X] (f : X → ℝ) (a : X) :
    avg (fun x => f (x+a)) = avg f := by
  rw [avg,avg]
  exact congrArg (· / (Fintype.card X : ℝ)) (Equiv.sum_comp (Equiv.addRight a) f)

theorem re_mean (f : X → ℂ) : (cmean f).re = avg (fun x => (f x).re) := by
  rw [cmean,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]
  rfl

theorem mean_mul_right (f : X → ℂ) (z : ℂ) :
    cmean (fun x => f x * z) = cmean f * z := by
  rw [cmean,cmean,← sum_mul,div_mul_eq_mul_div]

theorem mean_conj (f : X → ℂ) : cmean (fun x => conj (f x)) = conj (cmean f) := by
  rw [cmean,cmean,map_div₀,map_sum,map_natCast]

theorem mean_sq (f : X → ℂ) :
    ‖cmean f‖^2 = avg (fun x => avg fun y => (f y * conj (f x)).re) := by
  have he : cmean (fun x => cmean fun y => f y * conj (f x)) = cmean f * conj (cmean f) := by
    simp only [mean_mul_right,Sieve.mean_mul,mean_conj]
  have hh := congrArg Complex.re he
  simp only [re_mean,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at hh
  exact hh.symm

theorem norm_mean (f : X → ℂ) : ‖cmean f‖ ≤ avg (fun x => ‖f x‖) := by
  rw [cmean,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem norm_mean_sq [Nonempty X] (f : X → ℂ) :
    ‖cmean f‖^2 ≤ avg (fun x => ‖f x‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_mean f) _).trans (avg_sq _)

end Pythagorean.Cube

