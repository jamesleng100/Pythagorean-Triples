import Pythagorean.GridEmbedding
import Pythagorean.LineSeparation

/-!
# Removing the norm phase from the fixed-grid problem

The remaining average uses the sum and difference of the two
coordinates after each dilation. The mask is purely geometric.
-/

noncomputable section

namespace Pythagorean.Gaussian

open Sieve Filter Slot
open scoped Classical Topology ComplexConjugate

variable {p q N : ℕ} (t : Turn p) (u : Turn q) (χ : D →* Circle) (g : Grid)

def splitInput (t : Turn p) (z : Lattice) :=
  t.input minus z * t.input plus z

def region (g : Grid) (N : ℕ) (t : Turn p) (u : Turn q) (z : Lattice) :=
  g.size ≤ N ∧ insideGrid g (side g N) (t.apply z) ∧ insideGrid g (side g N) (u.apply z)

def linearSum (N : ℕ) : ℂ := ∑ z ∈ box N, if region g N t u z
  then (χ (splitInput t z / splitInput u z) : ℂ) else 0

def LinearCancellation : Prop :=
  ∀ χ : D →* Circle, ¬ Pretends χ → ∀ g : Grid, ∀ {p q} (t : Turn p) (u : Turn q),
    p ≠ q → Tendsto (fun N => linearSum t u χ g N / (scale N:ℂ)) atTop (𝓝 0)

theorem common_norm {a b : Param} {z : Lattice} (ht : location a = t.apply z)
    (hu : location b = u.apply z) :
    legTwo a / legTwo b = (posNat q / posNat p) * (splitInput t z / splitInput u z) := by
  obtain ⟨_,h₁,h₂⟩ := t.shape_product ht
  obtain ⟨_,h₃,h₄⟩ := u.shape_product hu
  rw [legTwo,legTwo,h₁,h₂,h₃,h₄,splitInput,splitInput]
  rw [div_div_div_comm,mul_div_mul_right_eq_div,div_eq_mul_inv _ (posNat p / posNat q),
    inv_div,mul_comm]

def testPhase (χ : D →* Circle) (a : Param) : ℂ := χ (legTwo a)

theorem cross_value (N : ℕ) (z : Lattice) :
    let f := envelope g (testPhase χ) N
    f (t.apply z) * conj (f (u.apply z)) =
      (χ (posNat q / posNat p) : ℂ) * (if region g N t u z then
        (χ (splitInput t z / splitInput u z):ℂ) else 0) := by
  dsimp only
  by_cases he : region g N t u z
  · rw [if_pos he]
    obtain ⟨hN,⟨x,hx⟩,⟨y,hy⟩⟩ := he
    have h₁ : envelope g (testPhase χ) N (t.apply z) = testPhase χ (g.shape x) := by
      rw [envelope,if_pos hN,← hx,grid_entry]
    have h₂ : envelope g (testPhase χ) N (u.apply z) = testPhase χ (g.shape y) := by
      rw [envelope,if_pos hN,← hy,grid_entry]
    rw [h₁,h₂,testPhase,testPhase,← Circle.coe_inv_eq_conj,← Circle.coe_mul,← div_eq_mul_inv,
      ← map_div,common_norm t u hx hy,map_mul,Circle.coe_mul]
  rw [if_neg he,mul_zero]
  unfold region at he
  by_cases hN : g.size ≤ N
  · by_cases hx : insideGrid g (side g N) (t.apply z)
    · have hy : ¬ insideGrid g (side g N) (u.apply z) := fun h => he ⟨hN,hx,h⟩
      simp [envelope,insertGrid,hN,hy]
    simp [envelope,insertGrid,hN,hx]
  simp [envelope,hN]

theorem mixed_eq (N : ℕ) :
    mixed N (envelope g (testPhase χ) N) t u / scale N =
      ((χ (posNat q / posNat p):ℂ) * (linearSum t u χ g N / (scale N : ℂ))).re := by
  rw [← mul_div_assoc,Complex.div_ofReal_re,linearSum,Finset.mul_sum,Complex.re_sum]
  simp only [mixed,cross,cross_value]

theorem fixed_of_linear (h : LinearCancellation) : FixedGridCancellation := by
  intro χ hn g
  have hd : Decorrelation (envelope g (testPhase χ)) := by
    intro p q t u hne
    simp only [mixed_eq]
    have ht := (h χ hn g t u hne).const_mul (χ (posNat q / posNat p):ℂ)
    simpa only [Function.comp_def,mul_zero,Complex.zero_re] using
      (Complex.continuous_re.tendsto _).comp ht
  exact grid_cancel g (testPhase χ) (katai (envelope_support _ _)
    (envelope_bound _ _ (fun a => (Circle.norm_coe _).le)) hd)

end Pythagorean.Gaussian

