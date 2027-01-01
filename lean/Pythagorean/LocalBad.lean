import Pythagorean.LocalLaws

/-!
# Charging each error on one of the eight forms to an exceptional integer
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Concentration Pythagorean.Cube
open scoped Classical

variable {Q N : ℕ} {τ : ℝ} {L : Eight → Lattice} {E : Finset ℕ}

def bad (L : Eight → Lattice) (E : Finset ℕ) (z : Lattice) :=
  ∃ i, lineNat L z i ∈ E

def charge (L : Eight → Lattice) (E : Finset ℕ) (r : Plane Q) (N : ℕ) :=
  ∑ z ∈ points L r N, flag (bad L E z)

theorem flag_count {X : Type} (A : Finset X) (F : X → Prop) :
    ∑ x ∈ A, flag (F x) = ((A.filter F).card:ℝ) := by
  simp only [flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem hit_count (hL : Separate L) (E : Finset ℕ) (N : ℕ) :
    ((sample L N).filter (bad L E)).card ≤ Fintype.card Eight * (E.card * (2*N+1)) := by
  let F := E.image (fun n : ℕ => (n:ℤ))
  let A := fun i => fibres N (L i) F
  have he : (sample L N).filter (bad L E) ⊆ univ.biUnion A := by
    intro z hz
    obtain ⟨h,⟨i,hi⟩⟩ := mem_filter.mp hz
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨(mem_filter.mp h).1,?_⟩⟩
    exact mem_image.mpr ⟨_,hi,(line_nat h i).2.2⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  have hu (i : Eight) : (A i).card ≤ E.card * (2*N+1) :=
    (fibre_bound (Separate_nonzero hL i) _ F).trans (Nat.mul_le_mul_right _ card_image_le)
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s := univ) fun i _ => hu i

theorem bad_bound (hL : Separate L) (ht : 0 ≤ τ) (he : (E.card:ℝ) ≤ τ * (2*N)) :
    (∑ z ∈ sample L N, flag (bad L E z)) ≤ (Fintype.card Eight:ℝ) * (4*τ) * scale N := by
  rw [flag_count]
  refine (Nat.cast_le.mpr (hit_count hL E N)).trans ?_
  push_cast
  rw [mul_assoc (Fintype.card Eight:ℝ)]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he (by positivity)).trans ?_)
    (Nat.cast_nonneg _)
  have hx : 2*(N:ℝ)*(2*N+1) ≤ 4*scale N := by
    unfold scale
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  exact (le_of_eq (mul_assoc τ _ _)).trans ((mul_le_mul_of_nonneg_left hx ht).trans_eq (by ring))

theorem bad_sum [NeZero Q] (L : Eight → Lattice) (E : Finset ℕ) (N : ℕ) :
    ∑ r : Plane Q, charge L E r N = ∑ z ∈ sample L N, flag (bad L E z) :=
  sum_classes (sample L N) (reduce Q) _

end Pythagorean.Residues

