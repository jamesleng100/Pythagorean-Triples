import Pythagorean.OverlapSet
import Pythagorean.CubeSieve

/-!
# The weighted count of preimages
-/

noncomputable section

namespace Pythagorean.Faces.SieveBox

open Finset Filter Concentration

variable {I : Type} [Fintype I] [DecidableEq I]
    {A : Set (Sample I)} {s : Finset ℕ} {i : I}

def size (C N : ℕ) (A : Set (Sample I)) := ∑ x ∈ cube I C N, flag ((N,x) ∈ A)

theorem divisor_sum (i : I) (A : Set (Sample I)) (C N : ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q) :
    (∑ x ∈ cube I C N, times s (x i) * flag ((N,x) ∈ A)) ≤
      (cube I C N).card + (s.card : ℝ) * size C N (collisions i A s) := by
  simp only [times,sum_mul]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun p hp => divisor_count i A C N (hs _ hp).pos) ?_
  rw [sum_comm]
  refine (sum_le_sum (s := cube I C N) fun x _ => hits_bound i A s (N,x)).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  rfl

theorem variance_trick (s : Finset ℕ) (x : ℤ) (P : Prop) :
    mass s ^ 2 * flag P ≤ fluctuation s x + 2 * mass s * (times s x * flag P) := by
  by_cases h : P
  · rw [flag,if_pos h,mul_one,mul_one,fluctuation]
    nlinarith [sq_nonneg (times s x)]
  rw [flag,if_neg h,mul_zero,mul_zero,mul_zero,add_zero,fluctuation]
  exact sq_nonneg _

theorem upper (i : I) (A : Set (Sample I)) (C : ℕ) (hs : ∀ q ∈ s, Nat.Prime q)
    (hm : 0 < mass s) :
    ∀ᶠ N : ℕ in atTop, mass s ^ 2 * size C N A ≤
      2 * mass s * (bound I C * total I N) +
      2 * mass s * (bound I C * total I N + (s.card:ℝ) * size C N (collisions i A s)) := by
  filter_upwards [cube_cost i hs hm C] with N hn
  rw [size,mul_sum]
  refine (sum_le_sum fun x _ => variance_trick s (x i) ((N,x) ∈ A)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add hn
    (mul_le_mul_of_nonneg_left ((divisor_sum i A C N hs).trans
      (add_le_add_left (cube_estimate I C N) _)) (by positivity))

end Pythagorean.Faces.SieveBox

