import Pythagorean.CubeClip
import Pythagorean.LinearCancellation
import Pythagorean.PairedForms

/-!
# Writing the rotated rectangular mask as two one-variable factors
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Slot
open scoped Classical ComplexConjugate

def gridTest (g : Grid) (N : ℕ) (j : Bool) (s : ℤ) :=
  ∃ x : Grid.Square (Gaussian.side g N),
    (if j then (location (g.shape x)).2 else (location (g.shape x)).1) = s

def mask (g : Grid) (N : ℕ) (j : Bool) (s : ℤ) : ℂ :=
  if gridTest g N j s then 1 else 0

variable {p q N : ℕ} {g : Grid} (t : Turn p) (u : Turn q) (χ : D →* Circle)

theorem mask_grid (g : Grid) (N : ℕ) (z : Lattice) :
    mask g N true z.2 * mask g N false z.1 =
      if insideGrid g (Gaussian.side g N) z then 1 else 0 := by
  have he : insideGrid g (Gaussian.side g N) z ↔
      gridTest g N true z.2 ∧ gridTest g N false z.1 := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨⟨x,congrArg Prod.snd hx⟩,⟨x,congrArg Prod.fst hx⟩⟩
    rintro ⟨⟨y,hy⟩,⟨x,hx⟩⟩
    exact ⟨(x.1,y.2),Prod.ext hx hy⟩
  simp only [he,mask]
  split_ifs <;> simp_all

theorem grid_factor (hN : g.size ≤ N) {z : Lattice}
    (hz : insideGrid g (Gaussian.side g N) (t.apply z)) (j : Slot) :
    clip (2*N) χ (t.line j z) = (χ (t.input j z):ℂ) := by
  obtain ⟨x,hx⟩ := hz
  have ht := t.shape_sector ((mem_triangle _ N).mpr
    ((g.shape_bound x).trans (size_side g hN))) hx
  rw [clip,Nat.cast_mul,Nat.cast_ofNat,if_pos (t.line_bounds ht j)]
  rfl

theorem grid_pair (hN : g.size ≤ N) (z : Lattice) :
    (clip (2*N) χ (t.line plus z) * clip (2*N) χ (t.line minus z)) *
      (mask g N true (t.apply z).2 * mask g N false (t.apply z).1) =
        if insideGrid g (Gaussian.side g N) (t.apply z)
        then (χ (splitInput t z) : ℂ) else 0 := by
  rw [mask_grid]
  split
  · rename_i hz
    rw [grid_factor t χ hN hz,grid_factor t χ hN hz,mul_one,splitInput,map_mul,
      Circle.coe_mul,mul_comm]
  rw [mul_zero]

end Pythagorean.Cube

