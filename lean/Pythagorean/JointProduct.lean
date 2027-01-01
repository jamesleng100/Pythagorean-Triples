import Pythagorean.CubeRotated

/-!
# Rotating a joint character test of the two Pythagorean ratios
-/

noncomputable section

namespace Pythagorean.Joint

open Gaussian Cube Slot Finset
open scoped Classical ComplexConjugate

variable {p q N : ℕ} (t : Turn p) (u : Turn q) (χ ψ : D →* Circle) (g : Grid)

def firstInput (t : Turn p) (z : Lattice) := t.input x z * t.input y z

theorem common_first {a b : Param} {z : Lattice} (ht : location a = t.apply z)
    (hu : location b = u.apply z) :
    legOne a / legOne b = (posNat q / posNat p) * (firstInput t z / firstInput u z) := by
  obtain ⟨h₁,_,h₂⟩ := t.shape_product ht
  obtain ⟨h₃,_,h₄⟩ := u.shape_product hu
  rw [legOne,legOne,h₁,h₂,h₃,h₄,firstInput,firstInput,
    div_div_div_comm,mul_div_mul_right_eq_div,mul_assoc (posNat 2),mul_assoc (posNat 2),
    mul_div_mul_left_eq_div,div_eq_mul_inv _ (posNat p / posNat q),inv_div,mul_comm]

def test (a : Param) : ℂ := (χ (legOne a):ℂ) * (ψ (legTwo a):ℂ)

def pair (z : Lattice) := (χ (firstInput t z):ℂ) * (ψ (splitInput t z):ℂ)

def localWeight (N : ℕ) (b c : Bool) (s : ℤ) :=
  if b then clip (2*N) ψ s else clip (2*N) χ s * mask g N c s

def weight (N : ℕ) (j : Eight) (s : ℤ) :=
  let w := localWeight χ ψ g N j.1.2 j.2 s
  if j.1.1 then conj w else w

theorem weight_bound (N : ℕ) (j : Eight) (s : ℤ) : ‖weight χ ψ g N j s‖ ≤ 1 := by
  have hm : ‖mask g N j.2 s‖ ≤ 1 := by unfold mask; split <;> simp
  have hw : ‖localWeight χ ψ g N j.1.2 j.2 s‖ ≤ 1 := by
    unfold localWeight
    split
    · exact clip_bound _ _ _
    rw [norm_mul]
    exact mul_le_one₀ (clip_bound _ _ _) (norm_nonneg _) hm
  simp only [weight]
  split <;> simpa only [RCLike.norm_conj] using hw

def onTurn (N : ℕ) (z : Lattice) :=
  (clip (2*N) ψ (t.line plus z) * clip (2*N) ψ (t.line minus z)) *
  ((clip (2*N) χ (t.apply z).2 * mask g N true (t.apply z).2) *
    (clip (2*N) χ (t.apply z).1 * mask g N false (t.apply z).1))

variable {g}

theorem onTurn_eq (hN : g.size ≤ N) (z : Lattice) :
    onTurn t χ ψ g N z = if insideGrid g (Gaussian.side g N) (t.apply z)
      then pair t χ ψ z else 0 := by
  unfold onTurn
  rw [mul_mul_mul_comm (clip (2*N) χ _),mask_grid]
  split
  · rename_i hz
    have hx : clip (2*N) χ (t.apply z).1 = (χ (t.input x z):ℂ) := grid_factor t χ hN hz x
    have hy : clip (2*N) χ (t.apply z).2 = (χ (t.input y z):ℂ) := grid_factor t χ hN hz y
    rw [grid_factor t ψ hN hz,grid_factor t ψ hN hz,hx,hy,mul_one]
    simp only [pair,firstInput,splitInput,map_mul,Circle.coe_mul]
    ac_rfl
  simp

theorem product (hN : g.size ≤ N) (z : Lattice) :
    (∏ j, weight χ ψ g N j (dot (forms t u j) z)) =
      if Gaussian.region g N t u z then pair t χ ψ z * conj (pair u χ ψ z) else 0 := by
  have he : (∏ j, weight χ ψ g N j (dot (forms t u j) z)) =
      conj (onTurn u χ ψ g N z) * onTurn t χ ψ g N z := by
    simp only [Fintype.prod_prod_type,Fintype.prod_bool,weight,localWeight,forms,slot,
      Bool.false_eq_true,if_false,if_true,← t.linear,← u.linear,onTurn,map_mul]
    rfl
  rw [he,onTurn_eq u χ ψ hN,onTurn_eq t χ ψ hN]
  by_cases h₁ : insideGrid g (Gaussian.side g N) (t.apply z) <;>
    by_cases h₂ : insideGrid g (Gaussian.side g N) (u.apply z) <;>
    simp [Gaussian.region,hN,h₁,h₂,mul_comm]

def constant (χ ψ : D →* Circle) (p q : ℕ) :=
  (χ (posNat q / posNat p):ℂ) * (ψ (posNat q / posNat p):ℂ)

theorem cross_value (hN : g.size ≤ N) (z : Lattice) :
    let f := envelope g (test χ ψ) N
    f (t.apply z) * conj (f (u.apply z)) =
      constant χ ψ p q * ∏ j, weight χ ψ g N j (dot (forms t u j) z) := by
  dsimp only
  rw [product t u χ ψ hN]
  by_cases he : Gaussian.region g N t u z
  · rw [if_pos he]
    obtain ⟨_,⟨a,ha⟩,⟨b,hb⟩⟩ := he
    have h₁ : envelope g (test χ ψ) N (t.apply z) = test χ ψ (g.shape a) := by
      rw [envelope,if_pos hN,← ha,grid_entry]
    have h₂ : envelope g (test χ ψ) N (u.apply z) = test χ ψ (g.shape b) := by
      rw [envelope,if_pos hN,← hb,grid_entry]
    rw [h₁,h₂,test,test,map_mul,mul_mul_mul_comm,
      ← Circle.coe_inv_eq_conj,← Circle.coe_inv_eq_conj,← Circle.coe_mul,← Circle.coe_mul,
      ← div_eq_mul_inv,← div_eq_mul_inv,← map_div,← map_div,
      common_first t u ha hb,common_norm t u ha hb]
    simp only [pair,constant,map_mul,map_div,Circle.coe_mul,map_mul,div_eq_mul_inv,map_inv,
      Circle.coe_inv_eq_conj]
    ring
  rw [if_neg he,mul_zero]
  by_cases hx : insideGrid g (Gaussian.side g N) (t.apply z)
  · have hy : ¬ insideGrid g (Gaussian.side g N) (u.apply z) := fun h => he ⟨hN,hx,h⟩
    simp [envelope,insertGrid,hN,hy]
  simp [envelope,insertGrid,hN,hx]

def fullSum (g : Grid) (N : ℕ) :=
  ∑ z ∈ Gaussian.box N, ∏ j, weight χ ψ g N j (dot (forms t u j) z)

theorem mixed_eq (hN : g.size ≤ N) :
    mixed N (envelope g (test χ ψ) N) t u / scale N =
      (constant χ ψ p q * (fullSum t u χ ψ g N / (scale N:ℂ))).re := by
  rw [← mul_div_assoc,Complex.div_ofReal_re,fullSum,mul_sum,Complex.re_sum]
  simp only [mixed,cross,cross_value t u χ ψ hN]

end Pythagorean.Joint

