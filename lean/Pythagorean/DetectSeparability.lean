import Pythagorean.EnlargeIndependent
import Pythagorean.PerfectJoin

/-!
# Finite lists detecting separability over a compositum

This gives the list in the first field calculation in the Frobenius slopes lemma.
The list is chosen before the larger field and the field of definition.
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E k : Type} [Field E] [Field k] [Algebra k E] {p : ℕ}
    {A : Subfield E} {H : IntermediateField k E} {x : E}

theorem minCoeffs_support (hk : ∀ a : k, algebraMap k E a ∈ A)
    (H : IntermediateField k E) (x : E) :
    ∃ T : Set E, T.Finite ∧ T ⊆ A ∧
      ∀ (B : IntermediateField k E), B.LinearDisjoint H → A ≤ B.toSubfield →
      ∀ P : Subfield E, (∀ a : k, algebraMap k E a ∈ P) → P ≤ B.toSubfield →
      (minCoeffs (hull A (H : Set E)) x ⊆ hull P (H : Set E) ↔ T ⊆ P) := by
  let S := minCoeffs (hull A (H : Set E)) x
  letI : Fintype S := (finite_minCoeffs _ _).fintype
  choose T ht ha hd using fun i : S => support_of_fraction (H := H) hk
    (minCoeffs_subset _ _ i.property)
  refine ⟨_,finite_iUnion ht,iUnion_subset ha,?_⟩
  intro B hb h₁ P hp h₂
  constructor
  · intro hs
    exact iUnion_subset fun i => (hd i B hb h₁ P hp h₂).mp (hs i.property)
  intro ht y hy
  exact (hd ⟨y,hy⟩ B hb h₁ P hp h₂).mpr ((subset_iUnion T ⟨y,hy⟩).trans ht)

theorem detect_separability (p : ℕ) [Fact p.Prime] [CharP E p]
    [IsAlgClosed A] [IsAlgClosed H]
    (hk : ∀ a : k, algebraMap k E a ∈ A)
    (hx : x ∈ constants (hull A (H : Set E))) :
    ∃ T : Set E, T.Finite ∧ T ⊆ A ∧
      ∀ (B : IntermediateField k E), B.LinearDisjoint H → A ≤ B.toSubfield →
      ∀ P : Subfield E, (∀ a : k, algebraMap k E a ∈ P) → P ≤ B.toSubfield →
      Pure p P B → (x ∈ sep (hull P (H : Set E)) ↔ T ⊆ P) := by
  obtain ⟨T,ht,ha,h⟩ := minCoeffs_support hk H x
  refine ⟨T,ht,ha,?_⟩
  intro B hd h₁ P hp h₂ hu
  have he : x ∈ sep (hull A (H : Set E)) := by
    let : IsAlgClosed H.toSubfield := ‹IsAlgClosed H›
    exact (sep_perfect_hull p A H.toSubfield).symm.le hx
  have hs := sep_mono (hull_mono h₁ Subset.rfl) he
  have hl : Pure p (hull P (H : Set E)) (hull B.toSubfield (H : Set E)) :=
    pure_hull (hu.mono base_le_hull) (pure_inside subset_hull)
  rw [sep_iff_minCoeffs (hull_mono h₂ Subset.rfl) hl hs,stable_coeffs hd hk h₁ hx]
  exact h B hd h₁ P hp h₂

end Pythagorean.Faces

