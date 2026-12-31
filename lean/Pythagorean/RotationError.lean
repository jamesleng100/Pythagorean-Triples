import Pythagorean.TotalEnergy

/-!
# Replacing the divisor count by its mean
-/

noncomputable section

namespace Pythagorean.Gaussian

open Concentration Filter Finset

variable {s : Finset ℕ} (T : Family s) {N : ℕ}

def total (N : ℕ) (f : Lattice → ℂ) := ∑ x : Grid.Square N, f (point x)

def errorSum (T : Family s) (N : ℕ) (f : Lattice → ℂ) :=
  ∑ x : Grid.Square N, ((count T x - mass s : ℝ):ℂ) * f (point x)

theorem divisor_identity {f : Lattice → ℂ} (hs : Supported N f) :
    (mass s:ℂ) * total N f = (∑ z ∈ box N, rotated T f z) - errorSum T N f := by
  have he : (∑ z ∈ box N, rotated T f z) =
      ∑ x : Grid.Square N, (count T x:ℂ) * f (point x) := by
    simp only [rotated,count,Complex.ofReal_sum,sum_mul]
    rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset ↥s))]
    exact sum_congr rfl fun i _ => (turn_sum (T i) hs).symm
  simp only [he,errorSum,Complex.ofReal_sub,sub_mul,sum_sub_distrib,total,mul_sum]
  ring

theorem divisor_error {F : ℕ → Lattice → ℂ} (hb : ∀ N z, ‖F N z‖ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ‖errorSum T N (F N)‖^2 ≤ (scale N)^2 * (2 * mass s+1) := by
  filter_upwards [variance T] with N hv
  rw [avg,scale_card,div_le_iff₀ (scale_pos _)] at hv
  unfold errorSum
  refine (cauchy_norm _ _).trans ?_
  rw [card_univ,scale_card]
  have he (x : Grid.Square N) :
      ‖((count T x - mass s:ℝ):ℂ) * F N (point x)‖^2 ≤ (count T x - mass s)^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _)
      ((pow_le_pow_left₀ (norm_nonneg _) (hb _ _) 2).trans_eq (one_pow _))
  exact (mul_le_mul_of_nonneg_left ((sum_le_sum (fun x _ => he x)).trans hv)
    (scale_pos _).le).trans_eq (by ring)

end Pythagorean.Gaussian

