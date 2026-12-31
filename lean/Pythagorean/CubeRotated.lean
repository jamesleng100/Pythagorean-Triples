import Pythagorean.CubeGrid
import Pythagorean.CubeTransfer

/-!
# The four phases and four coordinate masks are one product on eight lines
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Slot Finset
open scoped Classical ComplexConjugate

def gridWeight (χ : D →* Circle) (g : Grid) (N : ℕ) (j : Eight) (s : ℤ) :=
  if j.1.2 then
    if j.1.1 then conj (clip (2*N) χ s) else clip (2*N) χ s
  else mask g N j.2 s

def designated : Eight := ((false,true),false)

variable {p q N : ℕ} (t : Turn p) (u : Turn q) (χ : D →* Circle) {g : Grid}

theorem grid_weight_bound (g : Grid) (N : ℕ) (j : Eight) (s : ℤ) :
    ‖gridWeight χ g N j s‖ ≤ 1 := by
  unfold gridWeight mask
  split_ifs <;> first | exact clip_bound _ _ _ | rw [RCLike.norm_conj]; exact clip_bound _ _ _ | simp

theorem grid_product (hN : g.size ≤ N) (z : Lattice) :
    (∏ j, gridWeight χ g N j (dot (forms t u j) z)) =
      if region g N t u z then (χ (splitInput t z / splitInput u z):ℂ) else 0 := by
  have hm (i : Bool) (s : ℤ) : conj (mask g N i s) = mask g N i s := by
    unfold mask
    split <;> simp
  have he := congrArg (conj : ℂ → ℂ) (grid_pair u χ hN z)
  simp only [map_mul,hm] at he
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,gridWeight,forms,slot,
    Bool.false_eq_true,if_false,if_true,← t.linear,← u.linear]
  change (conj (clip (2*N) χ (u.line plus z)) * conj (clip (2*N) χ (u.line minus z)) *
      (mask g N true (u.apply z).2 * mask g N false (u.apply z).1)) *
    (clip (2*N) χ (t.line plus z) * clip (2*N) χ (t.line minus z) *
      (mask g N true (t.apply z).2 * mask g N false (t.apply z).1)) = _
  rw [he,grid_pair t χ hN z]
  by_cases h₁ : insideGrid g (Gaussian.side g N) (t.apply z)
  · by_cases h₂ : insideGrid g (Gaussian.side g N) (u.apply z)
    · rw [if_pos h₁,if_pos h₂,if_pos (show region g N t u z from ⟨hN,h₁,h₂⟩),
        div_eq_mul_inv,map_mul,map_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,mul_comm]
    simp [region,h₁,h₂]
  simp [region,h₁]

theorem linear_corr (hN : g.size ≤ N) :
    linearSum t u χ g N = corr (forms t u designated) (univ.erase designated)
      (forms t u) N χ (gridWeight χ g N) := by
  rw [linearSum,corr]
  refine sum_congr rfl fun z _ => ?_
  rw [← grid_product t u χ hN z]
  exact (mul_prod_erase _ (fun j => gridWeight χ g N j (dot (forms t u j) z))
    (mem_univ designated)).symm

end Pythagorean.Cube

