import Pythagorean.DriftRect

/-!
# Rounding real rectangles and estimating their lattice counts
-/

noncomputable section

namespace Pythagorean.Drift.Rect

open Gaussian Principal Finset
open scoped Classical

def box (a b c d : ℝ) : Rect := ⟨(⌈a⌉,⌈c⌉),(⌊b⌋,⌊d⌋)⟩

theorem member {a b c d : ℝ} (z : Lattice) :
    (box a b c d).contains z ↔
      (a ≤ z.1 ∧ (z.1:ℝ) ≤ b) ∧ c ≤ z.2 ∧ (z.2:ℝ) ≤ d := by
  simp only [contains,box,mem_Icc,Int.ceil_le,Int.le_floor]

theorem interval_bound {a b : ℝ} (h : a ≤ b) :
    ((Icc ⌈a⌉ ⌊b⌋).card:ℝ) ≤ b - a + 1 := by
  by_cases he : ⌈a⌉ ≤ ⌊b⌋
  · rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith only [Int.floor_le b,Int.le_ceil a]
  rw [Icc_eq_empty_of_lt (lt_of_not_ge he),card_empty,Nat.cast_zero]
  linarith

theorem size_bound {a b c d : ℝ} (L : Eight → Lattice) (N : ℕ)
    (h₁ : a ≤ b) (h₂ : c ≤ d) :
    (((box a b c d).cut L N).card:ℝ) ≤ (b-a+1)*(d-c+1) := by
  have hs : (box a b c d).cut L N ⊆ Icc ⌈a⌉ ⌊b⌋ ×ˢ Icc ⌈c⌉ ⌊d⌋ :=
    fun _ h => mem_product.mpr (mem_filter.mp h).2
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul (interval_bound h₁) (interval_bound h₂) (by positivity) (by linarith)

def panel (r d : ℝ) (j : ℕ) :=
  box (j*d) (j*d+d) (r*(j*d)-(|r|+1)*d) (r*(j*d)+(|r|+1)*d)

theorem ray_bound (L : Eight → Lattice) (N : ℕ) (r d : ℝ) (hd : 1 ≤ d) (j : ℕ) :
    (((panel r d j).cut L N).card:ℝ) ≤ 2*(2*(|r|+1)+1)*d^2 := by
  have hp : 0 ≤ d := by linarith
  let a := (|r|+1)*d
  have ha : 0 ≤ a := by unfold a; positivity
  unfold panel
  refine (size_bound L N (le_add_of_nonneg_right hp)
    ((sub_le_self _ ha).trans (le_add_of_nonneg_right ha))).trans ?_
  have hs : r*(j*d)+a-(r*(j*d)-a)+1 ≤ (2*(|r|+1)+1)*d := by
    unfold a
    linarith
  exact (mul_le_mul (show (j:ℝ)*d+d-j*d+1 ≤ 2*d by linarith) hs
    (by linarith) (by positivity)).trans_eq (by ring)

end Pythagorean.Drift.Rect

