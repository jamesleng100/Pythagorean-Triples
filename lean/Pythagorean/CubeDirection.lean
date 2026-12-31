import Pythagorean.CubeAverage

/-!
# A Cauchy–Schwarz step along the kernel of one factor
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration
open scoped ComplexConjugate

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def diff (h : X) (f : X → ℂ) (x : X) := f (x+h) * conj (f x)

variable [Fintype X] [Fintype Y]

theorem variance (v : Y →+ X) (f : X → ℂ) :
    avg (fun x => ‖cmean (fun t => f (x+v t))‖^2) =
    avg (fun h => (cmean (diff (v h) f)).re) := by
  have he (x : X) : ‖cmean (fun t => f (x+v t))‖^2 =
      avg (fun t => avg (fun h => (diff (v h) f (x+v t)).re)) := by
    rw [mean_sq]
    refine avg_congr fun t => ?_
    rw [← shift (fun h => (f (x+v h) * conj (f (x+v t))).re) t]
    exact avg_congr fun h => by rw [map_add,add_comm (v h),← add_assoc,diff]
  simp_rw [he]
  rw [swap (fun x t => avg fun h => (diff (v h) f (x+v t)).re)]
  have hs (t : Y) : avg (fun x => avg fun h => (diff (v h) f (x+v t)).re) =
      avg (fun h => (cmean (diff (v h) f)).re) := by
    rw [swap (fun x h => (diff (v h) f (x+v t)).re)]
    refine avg_congr fun h => ?_
    rw [re_mean]
    exact shift (fun x => (diff (v h) f x).re) _
  simp only [hs,avg_const]

theorem cauchy_step (v : Y →+ X) (f g : X → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hinv : ∀ x t, g (x+v t) = g x) :
    ‖cmean (fun x => f x * g x)‖^2 ≤ avg (fun h => ‖cmean (diff (v h) f)‖) := by
  let F := fun x => cmean (fun t => f (x+v t))
  have he : cmean (fun x => F x * g x) = cmean (fun x => f x * g x) := by
    unfold F
    simp_rw [← mean_mul_right]
    rw [exchange (fun x t => f (x+v t) * g x)]
    have hh (t : Y) : cmean (fun x => f (x+v t) * g x) = cmean (fun x => f x*g x) := by
      simpa only [hinv] using translate (fun x => f x*g x) (v t)
    simp only [hh,Sieve.mean_const]
  rw [← he]
  refine (norm_mean_sq _).trans (le_trans (b := avg fun x => ‖F x‖^2) (avg_mono ?_) ?_)
  · intro x
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (norm_nonneg _) (hg x)) _
  unfold F
  rw [variance]
  exact avg_mono fun _ => Complex.re_le_norm _

theorem power_step (u : Y → ℝ) (n : ℕ) :
    (avg u)^(2^n) ≤ avg (fun h => (u h)^(2^n)) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' 2 n,pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (avg_sq u) _).trans ?_
    exact ih (fun h => (u h)^2)

end Pythagorean.Cube

