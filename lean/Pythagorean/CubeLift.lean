import Pythagorean.CubeWalls

/-!
# Realizing a bounded product of integral forms in a prime plane
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Finset

variable {I : Type} {M N : ℕ} [Fact M.Prime]
    {s : Finset I} {w : Lattice} {v : I → Lattice}

def budget (w : Lattice) (s : Finset I) (v : I → Lattice) :=
  5 + 2*size w + ∑ i ∈ s, ((det w (v i)).natAbs + 2*size (v i))

theorem budget_base (w : Lattice) (s : Finset I) (v : I → Lattice) :
    5 + 2*size w ≤ budget w s v := Nat.le_add_right _ _

theorem budget_bounds (h : budget w s v * (N+1) < M) :
    size w < M ∧ 2*(size w*N) < M ∧ 4*N < M := by
  have hb := budget_base w s v
  have h₁ := Nat.mul_le_mul_right N (by omega : 2*size w ≤ budget w s v)
  have h₂ := Nat.mul_le_mul_right N (by omega : 4 ≤ budget w s v)
  rw [Nat.mul_succ] at h
  rw [← Nat.mul_assoc]
  omega

theorem budget_form (h : budget w s v * (N+1) < M) {i : I} (hi : i ∈ s) :
    (det w (v i)).natAbs < M ∧ 2*(size (v i)*N) < M := by
  have hb : (det w (v i)).natAbs + 2*size (v i) ≤ budget w s v :=
    (single_le_sum (f := fun j => (det w (v j)).natAbs + 2*size (v j))
      (fun _ _ => Nat.zero_le _) hi).trans (Nat.le_add_left _ _)
  have h₁ := Nat.mul_le_mul_right N (by omega : 2*size (v i) ≤ budget w s v)
  rw [Nat.mul_succ] at h
  rw [← Nat.mul_assoc]
  omega

def liftForms (M : ℕ) [NeZero M] (s : Finset I) (v : I → Lattice) (f : I → ℤ → ℂ) :
    Plane M → ℂ :=
  ∏ i ∈ s, fun x => f i (project M (v i) x).valMinAbs

theorem lift_factors (h : budget w s v * (N+1) < M)
    (ht : ∀ i ∈ s, det w (v i) ≠ 0) {f : I → ℤ → ℂ}
    (hf : ∀ i ∈ s, ∀ t, ‖f i t‖ ≤ 1) :
    Factors (project M w) s.card (liftForms M s v f) := by
  apply Factors.prod
  intro i hi
  exact transverse_form (ht i hi) (budget_form h hi).1
    (fun y => f i y.valMinAbs) (fun _ => hf i hi _)

theorem lift_values (h : budget w s v * (N+1) < M) (f : I → ℤ → ℂ)
    {z : Lattice} (hz : z ∈ Gaussian.box N) :
    liftForms M s v f (reduce M z) = ∏ i ∈ s, f i (dot (v i) z) := by
  rw [liftForms,Finset.prod_apply]
  exact prod_congr rfl fun i hi => congrArg (f i) (project_back _ (budget_form h hi).2 hz)

end Pythagorean.Cube

