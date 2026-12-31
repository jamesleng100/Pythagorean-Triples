import Pythagorean.PairedForms
import Pythagorean.FaceCubes

/-!
# Seven directions parallel to the kernels of the seven other forms

The distinguished form takes the same nonzero value on all the
directions. We stay over the integers by multiplying the determinants.
-/

noncomputable section

namespace Pythagorean.Faces

open Gaussian Finset


def origin : Four := (false,false)
def headIndex : Eight := (origin,false)

def others : Axes ≃ {i : Eight // i ≠ headIndex} :=
  Fintype.equivOfCardEq (by decide)

def other (j : Axes) : Eight := (others j).val

theorem others_injective : Function.Injective other :=
  fun _ _ h => others.injective (Subtype.ext h)

variable (L : Eight → Lattice)

def pivot (j : Axes) := det (L headIndex) (L (other j))
def common := ∏ j, pivot L j

def factorAt (j : Axes) := ∏ k ∈ univ.erase j, pivot L k

def direction (j : Axes) : Lattice :=
  (factorAt L j * (L (other j)).2,-(factorAt L j * (L (other j)).1))

theorem normalize (j : Axes) : dot (L headIndex) (direction L j) = common L := by
  have h : pivot L j * factorAt L j = common L := mul_prod_erase _ _ (mem_univ j)
  rw [← h]
  unfold dot direction pivot det
  dsimp
  ring

theorem common_ne (h : Separate L) : common L ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => h _ _ (Ne.symm (others j).property)

theorem orthogonal (j : Axes) : dot (L (other j)) (direction L j) = 0 := by
  simp only [dot,direction]
  ring

def left : Axes := .inl false
def right : Axes := .inl true

theorem basis_det (h : Separate L) : det (direction L left) (direction L right) ≠ 0 := by
  have hf (i : Axes) : factorAt L i ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => h _ _ (Ne.symm (others j).property)
  have ht := h (other left) (other right)
    (fun he => (show left ≠ right by decide) (others_injective he))
  have he : det (direction L left) (direction L right) =
      factorAt L left * factorAt L right * det (L (other left)) (L (other right)) := by
    simp only [direction,det]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (hf _) (hf _)) ht

end Pythagorean.Faces

