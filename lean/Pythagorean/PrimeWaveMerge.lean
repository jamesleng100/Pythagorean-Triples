import Pythagorean.PrimeWaveDichotomy
import Pythagorean.LocalCombine

/-!
# The small-factor alternative persists under Chinese remaindering
-/

noncomputable section

namespace Pythagorean.PrimeWave.Alternative

open Gaussian Pythagorean.Cube Residues Sieve Finset
open scoped Classical

variable {Q R : ℕ} [NeZero Q] [NeZero R] {G : Type} [CommGroup G]
    {L : Eight → Lattice} {U : ZMod Q → G} {W : ZMod R → G}
    {ψ : Eight → G →* Circle} {α β ε : ℝ}

theorem combine (hu : Alternative L U ψ ε α) (hw : Alternative L W ψ ε β)
    (h : Q.Coprime R) : Alternative L (merge h U W) ψ ε (α+β) := by
  have h₁ := mean_bound (norm_weight L U ψ)
  have h₂ := mean_bound (norm_weight L W ψ)
  have h₃ := prod_unit univ (fun i => mean_bound (norm_scalar U (ψ i)))
  have h₄ := prod_unit univ (fun i => mean_bound (norm_scalar W (ψ i)))
  rcases hu with hu|hu
  · left
    simp only [Tight,merge_joint,merge_single,prod_mul_distrib,norm_mul]
    exact (add_le_add (mul_le_of_le_one_right (norm_nonneg _) h₂)
      (mul_le_of_le_one_right (norm_nonneg _) h₄)).trans hu
  rcases hw with hw|hw
  · left
    simp only [Tight,merge_joint,merge_single,prod_mul_distrib,norm_mul]
    exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) h₁)
      (mul_le_of_le_one_left (norm_nonneg _) h₃)).trans hw
  right
  unfold defect at hu hw ⊢
  simp only [merge_joint,merge_single,prod_mul_distrib]
  have he (a b c d : ℂ) : a*b - c*d = (a-c)*b + c*(b-d) := by ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h₂).trans hu
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₃).trans hw

theorem bound (hu : Alternative L U ψ ε α) (h : α ≤ ε) :
    ‖defect L (fun i => scalar U (ψ i))‖ ≤ ε := by
  rcases hu with hu|hu
  · exact (norm_sub_le _ _).trans hu
  exact hu.trans h

end Pythagorean.PrimeWave.Alternative

