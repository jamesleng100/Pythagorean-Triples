import Mathlib

/-!
# Internal events on the compact space of ultrafilters

Each subset of the discrete sample space gives a clopen event.
The assignment respects all finite Boolean operations.
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory Filter

variable {X I : Type}

scoped instance stoneSpace (X : Type) : MeasurableSpace (Ultrafilter X) := borel _

scoped instance stoneBorel (X : Type) : BorelSpace (Ultrafilter X) := ⟨rfl⟩

def stone (A : Set X) : Set (Ultrafilter X) := {p | A ∈ p}

theorem stone_clopen (A : Set X) : IsClopen (stone A) :=
  ⟨ultrafilter_isClosed_basic _,ultrafilter_isOpen_basic _⟩

theorem stone_measurable (A : Set X) : MeasurableSet (stone A) :=
  (stone_clopen A).isOpen.measurableSet

theorem stone_empty : stone (∅ : Set X) = ∅ := by
  ext p
  simp [stone]

theorem stone_compl (A : Set X) : stone (Aᶜ) = (stone A)ᶜ := by
  ext p
  exact Ultrafilter.compl_mem_iff_notMem

theorem stone_union (A B : Set X) : stone (A ∪ B) = stone A ∪ stone B := by
  ext p
  exact Ultrafilter.union_mem_iff

theorem stone_inter (A B : Set X) : stone (A ∩ B) = stone A ∩ stone B := by
  ext p
  exact inter_mem_iff

theorem stone_iInter [Finite I] (A : I → Set X) :
    stone (⋂ i, A i) = ⋂ i, stone (A i) := by
  ext p
  rw [mem_iInter]
  exact iInter_mem

theorem stone_pure (A : Set X) (x : X) : (pure x : Ultrafilter X) ∈ stone A ↔ x ∈ A :=
  Ultrafilter.mem_pure

end Pythagorean.Removal

