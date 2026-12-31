import Pythagorean.CubeFrame
import Pythagorean.CubeSlot

/-!
# The eight-form correlation on one residue class
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Finset Principal
open scoped Classical

variable {L : Eight → Lattice} {i : Eight} {Q : ℕ}

def points (L : Eight → Lattice) (r : Plane Q) (N : ℕ) :=
  (sample L N).filter fun z => reduce Q z = r

def cellSum (L : Eight → Lattice) (r : Plane Q) (N : ℕ) (χ : Eight → D →* Circle) :=
  ∑ z ∈ points L r N, ∏ j, (χ j (inputs L z j):ℂ)

def other (i : Eight) := (univ.erase i).disjSum (univ : Finset Bool)

namespace Frame

variable (F : Frame (L i))

theorem separated (h : Separate L) (j : Eight ⊕ Bool) (hj : j ∈ other i) :
    det (L i) (Sum.elim L F.b j) ≠ 0 := by
  cases j with
  | inl j => exact h i j (Ne.symm (mem_erase.mp (inl_mem_disjSum.mp hj)).1)
  | inr j => exact F.transverse j

def sides (r : Plane Q) (N : ℕ) (χ : Eight → D →* Circle) : Eight ⊕ Bool → ℤ → ℂ :=
  Sum.elim (fun j => clip (2*N) (χ j)) (F.hit r)

theorem sides_bound (r : Plane Q) (N : ℕ) (χ : Eight → D →* Circle)
    (j : Eight ⊕ Bool) (t : ℤ) : ‖F.sides r N χ j t‖ ≤ 1 := by
  cases j with
  | inl j => exact clip_bound _ _ _
  | inr j => exact F.hit_bound _ _ _

theorem cell_corr (r : Plane Q) (N : ℕ) (χ ψ : Eight → D →* Circle)
    (he : ∀ j, j ≠ i → χ j = ψ j) :
    cellSum L r N χ =
      corr (L i) (other i) (Sum.elim L F.b) N (χ i) (F.sides r N ψ) := by
  rw [cellSum,points,sum_filter,sample,sum_filter,corr]
  refine sum_congr rfl fun z _ => ?_
  let g := fun j => clip (2*N) (χ j) (dot (L j) z)
  rw [other,prod_disjSum]
  change _ = g i * ((∏ j ∈ univ.erase i, clip (2*N) (ψ j) (dot (L j) z)) *
    ∏ j, F.hit r j (dot (F.b j) z))
  have hx : (∏ j ∈ univ.erase i, clip (2*N) (ψ j) (dot (L j) z)) =
      ∏ j ∈ univ.erase i, g j := by
    refine prod_congr rfl fun j hj => ?_
    rw [← he j (mem_erase.mp hj).1]
  rw [hx,← mul_assoc,mul_prod_erase _ g (mem_univ i),F.mask]
  by_cases hz : Inside L N z
  · have hu : ∏ j, g j = ∏ j, (χ j (inputs L z j):ℂ) := by
      refine prod_congr rfl fun j _ => ?_
      simp only [g,clip,Nat.cast_mul,Nat.cast_ofNat,if_pos (hz j),inputs]
    by_cases hr : reduce Q z = r <;> simp [hu,hz,hr]
  obtain ⟨j,hj⟩ := not_forall.mp hz
  have hu : ∏ j, g j = 0 := prod_eq_zero (mem_univ j)
    (by simp only [g,clip,Nat.cast_mul,Nat.cast_ofNat,if_neg hj] : g j = 0)
  simp [hu,hz]

end Frame

end Pythagorean.Cube

