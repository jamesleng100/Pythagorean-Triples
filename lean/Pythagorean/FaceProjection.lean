import Pythagorean.FaceDirections

/-!
# Projecting a seven-dimensional cube onto the parameter plane
-/

noncomputable section

namespace Pythagorean.Faces

open Gaussian Finset

variable (L : Eight → Lattice)

def project (x : Tuple Axes) : Lattice :=
  (∑ j, x j * (direction L j).1, ∑ j, x j * (direction L j).2)

theorem projection_dot (a : Lattice) (x : Tuple Axes) :
    dot a (project L x) = ∑ j, x j * dot a (direction L j) := by
  simp only [dot,project,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem sum_projection (x : Tuple Axes) :
    dot (L headIndex) (project L x) = common L * ∑ i, x i := by
  simp only [projection_dot,normalize,← sum_mul,mul_comm]

theorem face_projection {x y : Tuple Axes} {j : Axes} (h : ∀ i, i ≠ j → x i = y i) :
    dot (L (other j)) (project L x) = dot (L (other j)) (project L y) := by
  rw [projection_dot,projection_dot]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : i = j
  · simp only [he,orthogonal,mul_zero]
  rw [h i he]

abbrev Aux := Fin 5 → ℤ

def tailVector (y : Aux) : Lattice :=
  (∑ j, y j * (direction L (.inr j)).1, ∑ j, y j * (direction L (.inr j)).2)

def index := det (direction L left) (direction L right)

def encode (z : Lattice) (y : Aux) : Tuple Axes
  | .inl false => det (z - tailVector L y) (direction L right)
  | .inl true => det (direction L left) (z - tailVector L y)
  | .inr j => index L * y j

theorem reconstruct (z : Lattice) (y : Aux) :
    project L (encode L z y) = (index L * z.1,index L * z.2) := by
  have h₁ : ∑ j, index L * y j * (direction L (.inr j)).1 = index L * (tailVector L y).1 := by
    simp only [tailVector,mul_sum,mul_assoc]
  have h₂ : ∑ j, index L * y j * (direction L (.inr j)).2 = index L * (tailVector L y).2 := by
    simp only [tailVector,mul_sum,mul_assoc]
  unfold project
  simp only [Fintype.sum_sum_type,Fintype.sum_bool,encode,h₁,h₂]
  simp only [index,left,right,det,Prod.fst_sub,Prod.snd_sub]
  apply Prod.ext <;> dsimp <;> ring

end Pythagorean.Faces

