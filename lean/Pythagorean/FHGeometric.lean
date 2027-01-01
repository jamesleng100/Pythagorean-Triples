import Pythagorean.FHChord
import Pythagorean.FHMoving

/-!
# Large interval Fourier sums have bounded frequency
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Fejer

variable {M : ℕ} [Fact M.Prime]

theorem geometric (a : ZMod M) (H : ℕ) :
    ‖part M H (fun n => Fejer.wave a n)‖ * (4 * (Fejer.length a:ℝ)) ≤ 2 := by
  have hm := (Fact.out : M.Prime).pos
  have he : (∑ n ∈ Icc 1 H, Fejer.wave a n) * (Fejer.wave a 1 - 1) =
      Fejer.wave a (↑(H+1)) - Fejer.wave a (↑(1:ℕ)) := by
    rw [sum_mul,← telescoping H (fun n => Fejer.wave a n)]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.cast_add,Nat.cast_one,Fejer.wave_add,mul_sub_one]
  apply (mul_le_mul_of_nonneg_left (chord a) (norm_nonneg _)).trans
  rw [part,norm_div,Complex.norm_natCast,mul_comm ‖Fejer.wave a 1 - 1‖,← mul_assoc,
    div_mul_cancel₀ _ (by positivity : (M:ℝ) ≠ 0),← norm_mul,he]
  exact (norm_sub_le _ _).trans (by simp only [Fejer.wave_norm]; norm_num)

theorem major_arc {a : ZMod M} {H : ℕ} {ε : ℝ} (he : 0 < ε)
    (h : ε ≤ ‖part M H (fun n => Fejer.wave a n)‖) : (Fejer.length a:ℝ) ≤ 2/ε := by
  rw [le_div_iff₀' he]
  have h₁ := (mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ 4 * (Fejer.length a:ℝ))).trans (geometric a H)
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fejer.length a)]

end Pythagorean.Cube.FH

