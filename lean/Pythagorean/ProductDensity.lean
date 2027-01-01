import Pythagorean.RootCount
import Pythagorean.FirstPacking

/-!
# Local densities for the product 2mn

At odd prime squares there are two coordinate axes, together with pairs
of elements in the kernel of reduction modulo p.
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset
open scoped Classical

def productRoot {d : ℕ} (t : Pair d) := 2 * t.1 * t.2 = 0

theorem axes_avg {d : ℕ} [NeZero d] :
    avg (fun t : Pair d => flag (t.1 = 0) + flag (t.2 = 0)) = 2 / (d:ℝ) := by
  have hf : avg (fun x : ZMod d => flag (x = 0)) = 1 / (d:ℝ) := by
    rw [avg_flag,ZMod.card]
    congr 1
    norm_cast
    exact card_eq_one.mpr ⟨0,by ext; simp⟩
  rw [avg_add,avg_prod,avg_prod]
  simp only [avg_const,hf]
  ring

variable {p : ℕ} [Fact p.Prime]

theorem two_nonzero (hp : 2 < p) : (2:ZMod p) ≠ 0 := by
  rw [← Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp

theorem cross_density : avg (fun t : Pair p => flag (productRoot t)) ≤ 2 / (p:ℝ) := by
  by_cases hp : 2 < p
  · rw [← axes_avg]
    apply avg_mono
    intro t
    by_cases ht : productRoot t
    · have hh : t.1 = 0 ∨ t.2 = 0 := by
        simpa only [productRoot,mul_eq_zero,two_nonzero hp,false_or] using ht
      rcases hh with h|h <;> simp only [flag,if_pos ht,if_pos h] <;> split <;> norm_num
    · simpa only [flag,if_neg ht] using
        add_nonneg (flag_bounds (t.1 = 0)).1 (flag_bounds (t.2 = 0)).1
  refine (avg_le (fun t : Pair p => (flag_bounds (productRoot t)).2)).trans ?_
  have he : p = 2 := le_antisymm (le_of_not_gt hp) (Fact.out : p.Prime).two_le
  rw [he]
  norm_num

theorem cross_square (hp : 2 < p) :
    avg (fun t : Pair (p^2) => flag (productRoot t)) ≤ 3 / (p:ℝ)^2 := by
  let a := fun x : ZMod (p^2) => flag (red p x = 0)
  have hu (t : Pair (p^2)) : flag (productRoot t) ≤
      (flag (t.1 = 0) + flag (t.2 = 0)) + a t.1 * a t.2 := by
    have ha := mul_nonneg (flag_bounds (red p t.1 = 0)).1 (flag_bounds (red p t.2 = 0)).1
    have hx := (flag_bounds (t.1 = 0)).1
    have hy := (flag_bounds (t.2 = 0)).1
    by_cases ht : productRoot t
    · have h₂ : IsUnit (2:ZMod (p^2)) := red_unit (p := p) (by
        have he : red p 2 = 2 := by simpa only [Nat.cast_two] using map_natCast (red p) 2
        rw [he]
        exact two_nonzero hp)
      have hh : t.1 * t.2 = 0 := cancel_unit h₂ (by rw [← mul_assoc]; exact ht)
      rw [show flag (productRoot t) = 1 from if_pos ht]
      by_cases h₁ : red p t.1 = 0
      · by_cases h₂' : red p t.2 = 0
        · simp only [a,flag,if_pos h₁,if_pos h₂',mul_one]
          exact le_add_of_nonneg_left (add_nonneg hx hy)
        · have hz := cancel_unit (red_unit h₂') ((mul_comm _ _).trans hh)
          rw [show flag (t.1 = 0) = 1 from if_pos hz]
          exact le_trans (le_add_of_nonneg_right hy) (le_add_of_nonneg_right ha)
      · have hz := cancel_unit (red_unit h₁) hh
        rw [show flag (t.2 = 0) = 1 from if_pos hz]
        exact le_trans (le_add_of_nonneg_left hx) (le_add_of_nonneg_right ha)
    · rw [show flag (productRoot t) = 0 from if_neg ht]
      exact add_nonneg (add_nonneg hx hy) ha
  refine (avg_mono hu).trans ?_
  rw [avg_add,axes_avg,avg_independent a a,Nat.cast_pow]
  have hh := mul_self_le_mul_self (show 0 ≤ avg a from avg_nonneg fun _ => (flag_bounds _).1)
    (show avg a ≤ 1 / (p:ℝ) from reduction_kernel)
  refine (add_le_add le_rfl hh).trans_eq ?_
  rw [← sq,div_pow,one_pow,← add_div]
  norm_num

end Pythagorean.Concentration

