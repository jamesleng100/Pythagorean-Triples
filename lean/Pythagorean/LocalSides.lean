import Pythagorean.LocalFibre
import Pythagorean.CubeSlot

/-!
# The sides of the sampled polygon and their boundary strips
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset
open scoped Classical

abbrev Side := Eight ⊕ Bool

def sides (L : Eight → Lattice) : Side → Lattice :=
  Sum.elim L (fun i => if i then (1,0) else (0,1))

def allowed (N : ℕ) : Side → Finset ℤ :=
  Sum.elim (fun _ => Icc 1 (2*(N:ℤ))) (fun _ => Icc (-(N:ℤ)) N)

variable {N : ℕ} {L : Eight → Lattice} {z : Lattice}

theorem sides_ne (hL : Separate L) (j : Side) : sides L j ≠ 0 := by
  rcases j with i|i
  · exact Cube.Separate_nonzero hL _
  cases i <;> simp [sides,Prod.ext_iff]

theorem region : z ∈ sample L N ↔ ∀ j, dot (sides L j) z ∈ allowed N j := by
  rw [sample,mem_filter]
  constructor
  · rintro ⟨hb,hi⟩ (j|j)
    · exact mem_Icc.mpr ⟨by have := (hi j).1; change 1 ≤ dot (L j) z; omega,(hi j).2⟩
    obtain ⟨hx,hy⟩ := mem_product.mp hb
    cases j
    · simpa [sides,dot,allowed] using hy
    simpa [sides,dot,allowed] using hx
  intro h
  refine ⟨mem_product.mpr ⟨?_,?_⟩,fun i => ?_⟩
  · simpa [sides,dot,allowed] using h (.inr true)
  · simpa [sides,dot,allowed] using h (.inr false)
  have hx : dot (L i) z ∈ Icc 1 (2*(N:ℤ)) := h (.inl i)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  exact ⟨by omega,h₂⟩

def boundary (A B t : ℤ) := Icc A (A+|t|) ∪ Icc (B-|t|) B

theorem boundary_bound (A B t : ℤ) :
    (boundary A B t).card ≤ 2*(t.natAbs+1) := by
  rw [boundary]
  refine (card_union_le _ _).trans ?_
  rw [Int.card_Icc,Int.card_Icc,← Int.natCast_natAbs]
  omega

theorem boundary_mem {A B t x : ℤ} (h : x ∈ Icc A B) (he : x+t ∉ Icc A B) :
    x ∈ boundary A B t := by
  simp only [boundary,mem_union,mem_Icc] at *
  have := le_abs_self t
  have := neg_le_abs t
  omega

end Pythagorean.Residues

