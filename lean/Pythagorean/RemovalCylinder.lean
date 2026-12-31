import Pythagorean.RemovalStone
import Pythagorean.RemovalTests

/-!
# Factors determined by specified coordinates

The index and the base point may be used by every event.
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory MeasurableSpace

abbrev Raw (B J Z : Type) := ℕ × B × (J → Z)

variable {B J Z : Type} {S T : Finset J} {U : Set (Raw B J Z)}

def Uses (S : Finset J) (U : Set (Raw B J Z)) :=
  ∀ (n : ℕ) (b : B) (a c : J → Z), (∀ j ∈ S, a j = c j) →
    ((n,b,a) ∈ U ↔ (n,b,c) ∈ U)

theorem Uses.mono (h : Uses S U) (ht : S ⊆ T) : Uses T U :=
  fun n b a c he => h n b a c (fun j hj => he j (ht hj))

def cylinders (B Z : Type) (S : Finset J) : Set (Set (Ultrafilter (Raw B J Z))) :=
  {E | ∃ U : Set (Raw B J Z), Uses S U ∧ E = stone U}

theorem cylinders_mono (B Z : Type) (h : S ⊆ T) :
    cylinders B Z S ⊆ cylinders B Z T := by
  rintro E ⟨U,hu,rfl⟩
  exact ⟨U,hu.mono h,rfl⟩

theorem cylinders_algebra (B Z : Type) (S : Finset J) : IsSetAlgebra (cylinders B Z S) where
  empty_mem := ⟨∅,fun _ _ _ _ _ => Iff.rfl,stone_empty.symm⟩
  compl_mem := by
    rintro _ ⟨U,hu,rfl⟩
    exact ⟨Uᶜ,fun n b a c he => not_congr (hu n b a c he),(stone_compl _).symm⟩
  union_mem := by
    rintro _ _ ⟨U,hu,rfl⟩ ⟨V,hv,rfl⟩
    exact ⟨U ∪ V,fun n b a c he => or_congr (hu n b a c he) (hv n b a c he),
      (stone_union _ _).symm⟩

theorem cylinders_le (B Z : Type) (S : Finset J) :
    factors (cylinders B Z) S ≤ stoneSpace (Raw B J Z) := by
  apply generateFrom_le
  rintro _ ⟨U,_,rfl⟩
  exact stone_measurable _

theorem cylinders_factors_mono (B J Z : Type) :
    Monotone (factors (cylinders (J := J) B Z)) :=
  fun _ _ h => generateFrom_mono (cylinders_mono B Z h)

end Pythagorean.Removal

