import Pythagorean.LimitRule
import Pythagorean.ComplexMatch
import Pythagorean.ScalarRow

/-!
# The bounded-modulus case of scalar classification over the complex numbers
-/

noncomputable section

namespace Pythagorean.Commuting

open Bohr Labels Set Filter
open scoped Topology

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}
  {E : Set Param} {f : D → ℂˣ} {a b c : ℂ} {C : ℝ}

def BoundedOnRatios (f : D → ℂˣ) (E : Set Param) (C : ℝ) : Prop :=
  ∀ p ∈ E, |logSize (f (legOne p))| ≤ C ∧ |logSize (f (legTwo p))| ≤ C

theorem Row.limit_rule (h : Row f E a b c) (ha : a ≠ 0)
    (hc : BoundedOnRatios f E C) : LimitRule f E := by
  intro x y hx hy d h₁ h₂
  have hs := ratio_limit h₁ (fun i => (hc _ (hx i)).1) (fun i => (hc _ (hy i)).1)
  have ht := ratio_limit h₂ (fun i => (hc _ (hx i)).2) (fun i => (hc _ (hy i)).2)
  simp only [Units.val_one,one_mul] at ht
  have hl : Tendsto (fun i => a * (1-(d:ℂ)) * lhs f (y i)) tests (𝓝 0) := by
    have hh := (hs.const_mul a).add (ht.const_mul b)
    rw [mul_zero,mul_zero,add_zero] at hh
    refine hh.congr' (Eventually.of_forall fun i => ?_)
    change a*(lhs f (x i) - (d:ℂ) * lhs f (y i)) +
      b*(rhs f (x i) - rhs f (y i)) = _
    linear_combination h (x i) (hx i) - h (y i) (hy i)
  by_contra hn
  have hd : 1 - (d:ℂ) ≠ 0 := sub_ne_zero.mpr (fun he => hn (Units.ext he.symm))
  have hp := norm_pos_iff.mpr (mul_ne_zero ha hd)
  have he := mul_pos hp (Real.exp_pos (-C))
  obtain ⟨i,hi⟩ := (hl.eventually (Metric.ball_mem_nhds _ he)).exists
  rw [dist_zero_right,norm_mul] at hi
  have hx' : Real.exp (-C) ≤ ‖lhs f (y i)‖ := by
    have hh := Real.exp_le_exp.mpr (abs_le.mp (hc _ (hy i)).1).1
    rw [logSize,Real.exp_log (norm_pos_iff.mpr (f _).ne_zero)] at hh
    exact hh
  exact hi.not_ge (mul_le_mul_of_nonneg_left hx' hp.le)

theorem Row.finite_of_bounded (h : Row f E a b c) (ha : a ≠ 0)
    (hc : BoundedOnRatios f E C) (ht : RotationTest u P)
    (hd : FiniteDefect f) (he : ¬ Rare u P E) : (range f).Finite :=
  finite_limit_rule hd ht he (h.limit_rule ha hc)

end Pythagorean.Commuting

