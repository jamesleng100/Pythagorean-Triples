import Pythagorean.HKMoment

/-!
# A two-function Gowers moment bound on an arbitrary finite abelian group
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {X : Type} [AddCommGroup X] [Fintype X]

def cross (h : X) (f g : X → ℂ) (x : X) := f (x+h) * conj (g x)

theorem cross_avg (f g : X → ℂ) :
    cmean (fun h => cmean (cross h f g)) = cmean f * conj (cmean g) := by
  unfold cross
  rw [exchange]
  have he (x : X) : cmean (fun y => f (x+y)) = cmean f := by
    simpa only [add_comm _ x] using translate f x
  simp only [mean_mul_right,he,Sieve.mean_mul,mean_conj]

omit [Fintype X] in
theorem cross_diff (h t : X) (f g : X → ℂ) :
    diff t (cross h f g) = cross h (diff t f) (diff t g) := by
  funext x
  simp only [diff,cross,map_mul,starRingEnd_self_apply,add_right_comm x t h]
  ring

theorem avg_cross_bound (f g : X → ℂ) :
    avg (fun h => (cmean (cross h f g)).re) ≤
      (‖cmean f‖^2 + ‖cmean g‖^2)/2 := by
  rw [← re_mean,cross_avg]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,RCLike.norm_conj]
  linarith [sq_nonneg (‖cmean f‖ - ‖cmean g‖)]

omit [AddCommGroup X] in
theorem avg_half (f g : X → ℝ) :
    avg (fun x => (f x + g x)/2) = (avg f + avg g)/2 := by
  simp only [avg,sum_add_distrib,← sum_div]
  ring

theorem mixed (d : ℕ) (f g : X → ℂ) :
    avg (fun h => moment d (cross h f g)) ≤ (moment (d+1) f + moment (d+1) g)/2 := by
  induction d generalizing f g with
  | zero =>
    have he (h : X) : moment 0 (cross h f g) =
        avg (fun t => (cmean (cross h (diff t f) (diff t g))).re) := by
      have ht := congrArg Complex.re (Scale.diff_mean (cross h f g))
      simpa only [re_mean,Complex.ofReal_re,cross_diff,moment] using ht.symm
    simp_rw [he]
    rw [swap (fun h t => (cmean (cross h (diff t f) (diff t g))).re)]
    exact (avg_mono (fun t => avg_cross_bound (diff t f) (diff t g))).trans_eq
      (avg_half (fun t => ‖cmean (diff t f)‖^2) (fun t => ‖cmean (diff t g)‖^2))
  | succ d ih =>
    change avg (fun h => avg fun t => moment d (diff t (cross h f g))) ≤ _
    simp_rw [cross_diff]
    rw [swap (fun h t => moment d (cross h (diff t f) (diff t g)))]
    exact (avg_mono (fun t => ih (diff t f) (diff t g))).trans_eq
      (avg_half (fun t => moment (d+1) (diff t f)) (fun t => moment (d+1) (diff t g)))

end Pythagorean.Cube.FH
