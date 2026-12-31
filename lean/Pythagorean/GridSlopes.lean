import Pythagorean.SlopeCount
import Pythagorean.LocalCells
import Pythagorean.ShapeWindow

/-!
# Bounds on the two real ratios
-/

noncomputable section

namespace Pythagorean.Local

open Commuting

theorem real_first (p : Param) :
    ((legOne p).val:ℝ) = p.first / (p.third:ℝ) := by
  change (((posNat p.first).val / (posNat p.third).val:ℚ):ℝ) = _
  rw [posNat_val p.first_pos,posNat_val p.third_pos,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_natCast]

theorem real_second (p : Param) :
    ((legTwo p).val:ℝ) = p.second / (p.third:ℝ) := by
  change (((posNat p.second).val / (posNat p.third).val:ℚ):ℝ) = _
  rw [posNat_val p.second_pos,posNat_val p.third_pos,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_natCast]

variable {g : Grid} {N : ℕ} {p : Param}

theorem upper_size (hb : 1 ≤ g.B) (x : Grid.Square N) :
    (g.shape x).third ≤ g.size * (g.shape x).first := by
  have hn : N+1 ≤ (g.shape x).n := by
    change _ ≤ g.n x
    unfold Grid.n
    exact ((Nat.le_mul_of_pos_left (N+1) hb).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans
      ((Nat.le_mul_of_pos_left _ g.pos).trans (Nat.le_add_right _ _))
  let a := g.shape x
  have hh : a.m ≤ g.size * a.n := (g.shape_bound x).trans (Nat.mul_le_mul_left _ hn)
  calc
    a.third ≤ 2 * a.m * a.m := by unfold Param.third; nlinarith [a.sq_lt]
    _ ≤ 2 * a.m * (g.size * a.n) := Nat.mul_le_mul_left _ hh
    _ = g.size * a.first := by unfold Param.first; ring

theorem first_bounds {M : ℕ} (hm : 0 < M) (h : p.third ≤ M * p.first) :
    1/(M:ℝ) ≤ (legOne p).val ∧ ((legOne p).val:ℝ) ≤ 1 := by
  have hp : 0 < (p.third:ℝ) := by exact_mod_cast p.third_pos
  have hf : p.first ≤ p.third := by nlinarith [p.identity]
  rw [real_first]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hp,one_mul,mul_comm]
    exact_mod_cast h
  rw [div_le_one hp]
  exact_mod_cast hf

theorem arch_bounds {M : ℕ} (hm : 0 < M) (h : p.third ≤ M * p.first) :
    arch (legOne p) ∈ Set.Icc (-Real.log M) (Real.log M) := by
  obtain ⟨h₁,h₂⟩ := first_bounds hm h
  have ht := Real.log_le_log (by positivity) h₁
  rw [one_div,Real.log_inv] at ht
  have hu := Real.log_le_log (real_pos _) (h₂.trans (show 1 ≤ (M:ℝ) by exact_mod_cast hm))
  exact ⟨ht,hu⟩

theorem squared_level (p : Param) : level p = ((((legOne p).val:ℝ)^2:ℝ):ℂ) := by
  change algebraMap ℚ ℂ ((legOne p).val^2) = _
  simp

theorem sum_squared (p : Param) : ((legOne p).val:ℝ)^2 + ((legTwo p).val:ℝ)^2 = 1 := by
  have h : (legOne p).val^2 + (legTwo p).val^2 = 1 := square_law.identity p
  exact_mod_cast h

theorem level_bounds {M : ℕ} (hm : 0 < M) (h : p.third ≤ M * p.first)
    (ht : p.third ≤ 2*p.second) :
    ((legOne p).val:ℝ)^2 ∈ Set.Icc ((1/(M:ℝ))^2) (3/4) := by
  have he : 1/2 ≤ ((legTwo p).val:ℝ) := by
    have hp : 0 < (p.third:ℝ) := by exact_mod_cast p.third_pos
    rw [real_second,div_le_div_iff₀ (by norm_num) hp,one_mul,mul_comm]
    exact_mod_cast ht
  exact ⟨pow_le_pow_left₀ (by positivity) (first_bounds hm h).1 _,by nlinarith [sum_squared p]⟩

end Pythagorean.Local

