import Pythagorean.CubeBox
import Pythagorean.PrincipalCuts

/-!
# Uniform fibre bounds for a linear form on the lattice box
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset
open scoped Classical

variable {N : ℕ} {a : Lattice}

def fibres (N : ℕ) (a : Lattice) (s : Finset ℤ) :=
  (Gaussian.box N).filter (fun z => dot a z ∈ s)

theorem fibre_bound (ha : a ≠ 0) (N : ℕ) (s : Finset ℤ) :
    (fibres N a s).card ≤ s.card * (2*N+1) := by
  have hc : (s ×ˢ Icc (-(N:ℤ)) N).card = s.card * (2*N+1) := by
    rw [card_product,Int.card_Icc]
    congr 1
    omega
  rw [← hc]
  by_cases h : a.1 = 0
  · have h₂ : a.2 ≠ 0 := fun he => ha (Prod.ext h he)
    refine card_le_card_of_injOn (fun z : Lattice => (dot a z,z.1)) ?_ ?_
    · intro z hz
      obtain ⟨hb,hs⟩ := mem_filter.mp hz
      exact mem_product.mpr ⟨hs,(mem_product.mp hb).1⟩
    intro z hz w hw he
    obtain ⟨hd,hx⟩ := Prod.mk.inj he
    rw [dot,dot,hx] at hd
    exact Prod.ext hx (mul_left_cancel₀ h₂ (add_left_cancel hd))
  refine card_le_card_of_injOn (fun z : Lattice => (dot a z,z.2)) ?_ ?_
  · intro z hz
    obtain ⟨hb,hs⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨hs,(mem_product.mp hb).2⟩
  intro z hz w hw he
  obtain ⟨hd,hx⟩ := Prod.mk.inj he
  rw [dot,dot,hx] at hd
  exact Prod.ext (mul_left_cancel₀ h (add_right_cancel hd)) hx

end Pythagorean.Residues

