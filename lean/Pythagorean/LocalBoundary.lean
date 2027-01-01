import Pythagorean.LocalSides
import Pythagorean.CubeCell

/-!
# A fixed translation costs only a boundary of size O(N)
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Cube
open scoped Classical

def strip (N : ℕ) (t : ℤ) : Side → Finset ℤ :=
  Sum.elim (fun _ => boundary 1 (2*(N:ℤ)) t) (fun _ => boundary (-(N:ℤ)) N t)

def lost (L : Eight → Lattice) (N : ℕ) (v : Lattice) :=
  univ.biUnion fun j => fibres N (sides L j) (strip N (dot (sides L j) v) j)

def cost (L : Eight → Lattice) (v : Lattice) :=
  ∑ j, 2*((dot (sides L j) v).natAbs + 1)

variable {N Q : ℕ} {L : Eight → Lattice} {z v : Lattice}

theorem lost_bound (hL : Separate L) (N : ℕ) (v : Lattice) :
    (lost L N v).card ≤ cost L v * (2*N+1) := by
  unfold cost lost
  rw [sum_mul]
  refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
  refine (fibre_bound (sides_ne hL j) _ _).trans (Nat.mul_le_mul_right _ ?_)
  cases j <;> exact boundary_bound _ _ _

theorem lost_mem (hz : z ∈ sample L N) (he : z+v ∉ sample L N) :
    z ∈ lost L N v := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt region.mpr he)
  have hx := region.mp hz j
  have hd : dot (sides L j) (z+v) = dot (sides L j) z + dot (sides L j) v := by
    simp only [dot,Prod.fst_add,Prod.snd_add]
    ring
  rw [hd] at hj
  refine mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨(mem_filter.mp hz).1,?_⟩⟩
  cases j <;> exact boundary_mem hx hj

theorem compare_points (hL : Separate L) (r s : Plane Q) (N : ℕ) :
    (points L r N).card ≤ (points L s N).card + cost L (back (s-r)) * (2*N+1) := by
  let v := back (s-r)
  have ht : ((points L r N) \ lost L N v).card ≤ (points L s N).card := by
    refine card_le_card_of_injOn (fun z : Lattice => z+v) ?_ ?_
    · intro z hz
      obtain ⟨hp,hl⟩ := mem_sdiff.mp hz
      obtain ⟨hb,hr⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨Classical.byContradiction fun h => hl (lost_mem hb h),?_⟩
      have hx : reduce Q (z+v) = reduce Q z + reduce Q v := by
        simp [reduce,Prod.ext_iff]
      rw [hx,hr,show reduce Q v = s-r from reduce_back _,show r + (s-r) = s by abel]
    intro z hz w hw he
    exact add_right_cancel he
  have hu : points L r N ⊆ ((points L r N) \ lost L N v) ∪ lost L N v := by
    intro z hz
    by_cases h : z ∈ lost L N v
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  exact (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add ht (lost_bound hL N v)))

end Pythagorean.Residues

