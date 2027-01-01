import Pythagorean.FejerWave

/-!
# Uniform kernel bounds for a dilated Fejér kernel
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset
open scoped ComplexConjugate

namespace Fejer

variable {M : ℕ} [Fact M.Prime]

def weight (Q W : ℕ) (x : ZMod M) : ℂ :=
  (∑ i ∈ range W, ∑ j ∈ range W, wave (freq Q i j) x) / (W:ℂ)

variable {Q W : ℕ}

theorem bounded (Q : ℕ) (hW : 0 < W) (x : ZMod M) : ‖weight Q W x‖ ≤ W := by
  rw [weight,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < W)]
  refine (norm_sum_le _ _).trans ?_
  have h (i : ℕ) : ‖∑ j ∈ range W, wave (freq Q i j) x‖ ≤ W := by
    refine (norm_sum_le _ _).trans ?_
    simp [wave_norm]
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by simp)

theorem slow (hQ : (Q:ZMod M) ≠ 0) (hW : 0 < W) (x : ZMod M) :
    ‖weight Q W (x+(Q:ZMod M)) - weight Q W x‖ * M ≤ 2 * Real.pi * W^2 := by
  let a (i j : ℕ) := wave (freq Q i j) (x+(Q:ZMod M)) - wave (freq Q i j) x
  have he : weight Q W (x+(Q:ZMod M)) - weight Q W x =
      (∑ i ∈ range W, ∑ j ∈ range W, a i j) / (W:ℂ) := by
    simp only [weight,a,sum_sub_distrib,sub_div]
  rw [he,norm_div,Complex.norm_natCast,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : (0:ℝ) < W)]
  have hj (i : ℕ) (hi : i ∈ range W) :
      ‖∑ j ∈ range W, a i j‖ * (M:ℝ) ≤ W * (2 * Real.pi * W) := by
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg M)).trans ?_
    rw [sum_mul]
    exact (sum_le_sum fun _ h => wave_slow hQ (mem_range.mp hi) (mem_range.mp h) x).trans_eq
      (by simp)
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg M)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hj).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

def cost (W : ℕ) := (W:ℝ) + 2 * Real.pi * (W:ℝ)^2

theorem cost_pos (hW : 0 < W) : 0 < cost W := by unfold cost; positivity

theorem kernel (hQ : (Q:ZMod M) ≠ 0) (hW : 0 < W) :
    Kernel Q (cost W) (weight Q W : ZMod M → ℂ) where
  bounded x := (bounded Q hW x).trans (le_add_of_nonneg_right (by positivity))
  slow x := (slow hQ hW x).trans (le_add_of_nonneg_left (by positivity))

end Fejer
end Pythagorean.Cube

