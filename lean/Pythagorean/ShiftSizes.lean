import Pythagorean.ShiftScale

/-!
# Uniform cost of the marginal and configuration comparisons
-/

noncomputable section

namespace Pythagorean.Faces.Shift

open Finset
open scoped Classical

variable (I J T : Type) [Fintype I] [Fintype J] [Fintype T]

abbrev Full (M n : ℕ) := Box I (M+1) n × (Option T → Big J T n)
abbrev Tied (C n : ℕ) := Box I (C+1) n × (T → Small J T n)
abbrev Config (C n : ℕ) := Box (I ⊕ J) (C+1) n × (T → Big J T n)

theorem full_card (M n : ℕ) :
    (Fintype.card (Full I J T M n) : ℝ) =
      (Fintype.card (Box I (M+1) n) : ℝ) *
      ((Fintype.card (Big J T n) : ℝ)^Fintype.card T * Fintype.card (Big J T n)) := by
  simp only [Full,Fintype.card_prod,Fintype.card_pi,prod_const,card_univ,Fintype.card_option,
    Nat.cast_mul,Nat.cast_pow,pow_succ]

def marginalCost (M : ℕ) :=
  volume I (M+1) * (volume J (count T))^Fintype.card T

theorem marginal_cost_pos (M : ℕ) : 0 < marginalCost I J T M :=
  mul_pos (volume_pos _ _) (pow_pos (volume_pos _ _) _)

theorem marginal_size (M C n : ℕ) :
    (Fintype.card (Full I J T M n) : ℝ) ≤ marginalCost I J T M *
      Fintype.card (Tied I J T C n × Big J T n) := by
  have hb := (box_upper I (M+1) n).trans (mul_le_mul_of_nonneg_left
    (box_lower I n (Nat.succ_pos C)) (volume_pos _ _).le)
  have hd := (box_upper J (count T) (scale (count T) n)).trans (mul_le_mul_of_nonneg_left
    (box_lower J _ (le_refl 1)) (volume_pos _ _).le)
  rw [full_card]
  refine (mul_le_mul hb (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hd (Fintype.card T)) (by positivity))
    (by positivity) (by have := volume_pos I (M+1); positivity)).trans_eq ?_
  simp only [Tied,Fintype.card_prod,Fintype.card_pi,prod_const,card_univ,
    Nat.cast_mul,Nat.cast_pow,marginalCost,Small,Big]
  ring

def configCost (C : ℕ) :=
  volume (I ⊕ J) (C+1) * ((count T : ℝ)*count T)^Fintype.card J

theorem config_cost_pos (C : ℕ) : 0 < configCost I J T C := by
  have ht : 0 < count T := count_pos T
  exact mul_pos (volume_pos _ _) (pow_pos (by positivity) _)

theorem config_size (M C n : ℕ) :
    (Fintype.card (Config I J T C n) : ℝ) ≤ configCost I J T C * Fintype.card (Full I J T M n) := by
  have ht : total (I ⊕ J) n = total I n * total J n := by
    rw [total,Fintype.card_sum,pow_add]
    rfl
  have hh := box_upper (I ⊕ J) (C+1) n
  rw [ht] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (box_lower I n (Nat.succ_pos M)) (scaled_lower J n (count_pos T)) (total_pos J n).le
    (by positivity)) (volume_pos _ _).le)
  rw [full_card]
  simp only [Config,Fintype.card_prod,Fintype.card_pi,prod_const,card_univ,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  unfold configCost Big
  ring

end Pythagorean.Faces.Shift

