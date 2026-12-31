import Pythagorean.RankDescent
import Pythagorean.IndependentFields

/-!
# Independent finite-rank closures are linearly disjoint
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E : Type} [Field E] {F : Subfield E} {A Y : Set E}

def constants (F : Subfield E) := (algebraicClosure F E).toSubfield

theorem mem_constants {x : E} : x ∈ constants F ↔ IsAlgebraic F x :=
  mem_algebraicClosure_iff

theorem le_constants : F ≤ constants F :=
  fun x hx => mem_constants.mpr (isAlgebraic_algebraMap (A := E) (⟨x,hx⟩ : F))

theorem constants_closed [IsAlgClosed E] (F : Subfield E) : IsAlgClosed (constants F) :=
  (IsAlgClosed.algebraicClosure_eq_bot_iff _ E).mp (algebraicClosure.algebraicClosure_eq_bot F E)

def overConstants (F : Subfield E) (A : Set E) :=
  IntermediateField.adjoin (constants F) (acl F A)

theorem mem_constant_closure {x : E} : x ∈ overConstants F A ↔ x ∈ acl F A := by
  constructor
  · have hb : constants F ≤ aclField F A := fun _ h =>
      mem_aclField.mpr (in_acl_of_algebraic (mem_constants.mp h))
    have ht : acl F A ⊆ aclField F A := fun _ h => mem_aclField.mpr h
    exact fun h => mem_aclField.mp (hull_le hb ht h)
  exact fun h => subset_hull (B := constants F) (S := acl F A) h

theorem closures_disjoint [IsAlgClosed E] (ha : A.Finite) (hy : Y.Finite)
    (hr : (geom F).eRk A + (geom F).eRk Y ≤ (geom F).eRk (A ∪ Y)) :
    (overConstants F A).LinearDisjoint (overConstants F Y) := by
  let : IsAlgClosed (constants F) := constants_closed F
  apply Directions.disjoint
  intro n x hx hi
  exact move_independence (H := (overConstants F Y).toSubfield) ha hy hr
    le_constants (fun _ h => mem_constant_closure.mp h)
    (fun i => mem_constant_closure.mp (hx i)) hi

end Pythagorean.Faces

