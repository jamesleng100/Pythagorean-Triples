import Pythagorean.FHDivisors
import Pythagorean.HKMoment

/-!
# U² controls the average square of a moving interval sum
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {X : Type} [AddCommGroup X] [Fintype X]

theorem weighted_variance (f w : X → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    (avg fun x => ‖cmean (fun t => w t * f (x+t))‖^2)^2 ≤ moment 1 f := by
  let B (x t u : X) := ((w u * f (x+u)) * conj (w t * f (x+t))).re
  have he (t u : X) : avg (fun x => B x t u) ≤ ‖cmean (diff (u-t) f)‖ := by
    have hh (x : X) : B x t u = ((w u * conj (w t)) * diff (u-t) f (x+t)).re := by
      unfold B diff
      rw [map_mul,show x+t+(u-t) = x+u by abel]
      apply congrArg Complex.re
      ring
    simp_rw [hh]
    rw [← re_mean,Sieve.mean_mul,translate]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (hw _) (norm_nonneg _) (hw _)
  have hv : (avg fun x => ‖cmean (fun t => w t * f (x+t))‖^2) ≤
      avg (fun h => ‖cmean (diff h f)‖) := by
    simp_rw [mean_sq]
    change (avg fun x => avg fun t => avg fun u => B x t u) ≤ _
    rw [swap (fun x t => avg (B x t))]
    refine avg_le fun t => ?_
    rw [swap (fun x => B x t)]
    refine (avg_mono (he t)).trans_eq ?_
    simp only [sub_eq_add_neg]
    exact shift (fun h => ‖cmean (diff h f)‖) (-t)
  exact (pow_le_pow_left₀ (avg_nonneg fun _ => sq_nonneg _) hv 2).trans
    (avg_sq (fun h => ‖cmean (diff h f)‖))

variable {M H : ℕ} [NeZero M]

def moving (H : ℕ) (f : ZMod M → ℂ) (x : ZMod M) :=
  part M H (fun n => f (x+n))

theorem telescoping (H : ℕ) (g : ℕ → ℂ) :
    ∑ n ∈ Icc 1 H, (g (n+1) - g n) = g (H+1) - g 1 := by
  have he : Icc 1 H = (range H).image (·+1) := by
    ext n
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro hn
      exact ⟨n-1,by omega,by omega⟩
    rintro ⟨j,hj,rfl⟩
    omega
  rw [he,sum_image (show Function.Injective (fun n : ℕ => n+1) from
    fun _ _ h => Nat.add_right_cancel h).injOn]
  exact sum_range_sub (fun n => g (n+1)) H

omit [NeZero M] in
theorem moving_step {f : ZMod M → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (H : ℕ) (x : ZMod M) :
    ‖moving H f (x+1) - moving H f x‖ ≤ 2/(M:ℝ) := by
  have he (n : ℕ) : x + 1 + n = x + (↑(n+1) : ZMod M) := by push_cast; abel
  rw [moving,moving,part_sub,part]
  simp_rw [he]
  rw [telescoping H (fun n => f (x+n)),norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    ((add_le_add (hf _) (hf _)).trans_eq (by norm_num))) (by positivity)

omit [NeZero M] in
theorem moving_shift {f : ZMod M → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (H n : ℕ) :
    ‖moving H f 0‖ - (n:ℝ) * (2/(M:ℝ)) ≤ ‖moving H f n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ]
    have h := (norm_sub_norm_le (moving H f n) (moving H f (n+1))).trans
      ((norm_sub_rev _ _).trans_le (moving_step hf H n))
    linarith

theorem moving_variance (h : H ≤ M) (f : ZMod M → ℂ) :
    (avg fun x => ‖moving H f x‖^2)^2 ≤ moment 1 f := by
  let w := cut H M (fun _ => 1)
  have he (x : ZMod M) : moving H f x = cmean (fun t => w t * f (x+t)) := by
    change moving H f x = cmean (w * (fun t => f (x+t)))
    simpa only [one_mul,moving,part,w,Pi.mul_apply] using
      (cut_sum h (fun _ => 1) (fun t => f (x+t))).symm
  simp_rw [he]
  exact weighted_variance _ w (cut_bound (fun _ _ => by simp))

end Pythagorean.Cube.FH
