import Pythagorean.FHInterval
import Pythagorean.HKParseval

/-!
# Uniform control of interval sums twisted by a frequency from a different cycle
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {N M : ℕ} [NeZero N] [NeZero M] {f : ZMod M → ℂ}

def roll (H : ℕ) (f : ZMod M → ℂ) (a : ZMod N) (x : ZMod M) :=
  part M H (fun n => Fejer.wave a n * f (x+n))

omit [NeZero M] in
theorem roll_step (H : ℕ) (hf : ∀ x, ‖f x‖ ≤ 1) (a : ZMod N) (x : ZMod M) :
    ‖roll H f a x‖ - ‖roll H f a (x+1)‖ ≤ 2/(M:ℝ) := by
  let u (n : ℕ) := Fejer.wave a n * f (x+n)
  have hu (n : ℕ) : ‖u n‖ ≤ 1 := by
    unfold u
    rw [norm_mul,Fejer.wave_norm,one_mul]
    exact hf _
  have he : Fejer.wave a 1 * roll H f a (x+1) - roll H f a x =
      (u (H+1) - u 1)/(M:ℂ) := by
    rw [roll,roll,part_mul,part_sub,part,← telescoping H u]
    apply congrArg (· / (M:ℂ))
    refine sum_congr rfl fun n _ => ?_
    unfold u
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one,Fejer.wave_add,
      show x+1+(n:ZMod M) = x+(n+1:ZMod M) by abel]
    ring
  have h := norm_sub_norm_le (roll H f a x) (Fejer.wave a 1 * roll H f a (x+1))
  rw [norm_mul,Fejer.wave_norm,one_mul,norm_sub_rev,he,norm_div,Complex.norm_natCast] at h
  exact h.trans (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    ((add_le_add (hu _) (hu _)).trans_eq (by norm_num))) (by positivity))

omit [NeZero M] in
theorem roll_shift (H : ℕ) (hf : ∀ x, ‖f x‖ ≤ 1) (a : ZMod N) (n : ℕ) :
    ‖roll H f a 0‖ - (n:ℝ) * (2/(M:ℝ)) ≤ ‖roll H f a n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ]
    linarith [roll_step H hf a n]

theorem roll_variance {H : ℕ} (hh : H ≤ M) (f : ZMod M → ℂ) (a : ZMod N) :
    (avg fun x => ‖roll H f a x‖^2)^2 ≤ moment 1 f := by
  let w := cut H M (fun n => Fejer.wave a n)
  have he (x : ZMod M) : roll H f a x = cmean (w * (fun t => f (x+t))) :=
    (cut_sum hh (fun n => Fejer.wave a n) (fun t => f (x+t))).symm
  simp_rw [he]
  exact weighted_variance f w (cut_bound (fun _ _ => (Fejer.wave_norm _ _).le))

theorem roll_inverse {H : ℕ} (hh : H ≤ M) (hf : ∀ x, ‖f x‖ ≤ 1) (a : ZMod N)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hm : 8/ε ≤ (M:ℝ))
    (h : ε ≤ ‖roll H f a 0‖) : (ε/8 * (ε/2)^2)^2 ≤ moment 1 f :=
  (pow_le_pow_left₀ (by positivity) (large_at_zero _ (roll_shift H hf a) he he' hm h) 2).trans
    (roll_variance hh f a)

end Pythagorean.Cube.FH
