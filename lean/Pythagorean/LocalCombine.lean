import Pythagorean.LocalDefect
import Pythagorean.LocalMerge

/-!
# Summing the complete-residue errors across primes
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Pythagorean.Cube Sieve Finset
open scoped Classical

namespace Independent

variable {Q R : ℕ} [NeZero Q] [NeZero R] {G : Type} [CommGroup G]
    {L : Eight → Lattice} {U : ZMod Q → G} {W : ZMod R → G} {α β : ℝ}

theorem combine (hu : Independent L U α) (hw : Independent L W β) (h : Q.Coprime R) :
    Independent L (merge h U W) (α+β) := by
  intro ψ
  have h₁ := hu ψ
  have h₂ := hw ψ
  unfold defect at h₁ h₂ ⊢
  simp only [merge_joint,merge_single,prod_mul_distrib]
  have he (a b c d : ℂ) : a*b - c*d = (a-c)*b + c*(b-d) := by ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mean_bound (norm_weight L W ψ))).trans h₁
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (prod_unit _ (fun i => mean_bound (norm_scalar U (ψ i))))).trans h₂

theorem one (L : Eight → Lattice) (G : Type) [CommGroup G] :
    Independent L (fun _ : ZMod 1 => (1:G)) 0 := by
  intro ψ
  have hs (i : Eight) : scalar (fun _ : ZMod 1 => (1:G)) (ψ i) = fun _ => (1:ℂ) := by
    funext x
    simp [scalar]
  have hw : weightAt L (fun i => scalar (fun _ : ZMod 1 => (1:G)) (ψ i)) =
      fun _ => (1:ℂ) := by funext x; simp [weightAt,hs]
  rw [defect,hw]
  simp [hs,mean_const]

theorem mono (hw : Independent L W α) (h : α ≤ β) : Independent L W β :=
  fun ψ => (hw ψ).trans h

end Independent

end Pythagorean.Residues

