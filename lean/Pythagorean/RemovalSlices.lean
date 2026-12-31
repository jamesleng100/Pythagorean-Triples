import Pythagorean.RemovalCylinder

/-!
# Freezing coordinates outside a maximal set
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory
open scoped Classical

variable {B J Z : Type} {S R : Finset J} {D : Finset (Finset J)} {U : Set (Raw B J Z)}

theorem lower_cylinder (B Z : Type) (D : Finset (Finset J)) (S : Finset J) :
    tests (cylinders B Z) (lower D S) ⊆ cylinders B Z S := by
  refine (cylinders_algebra B Z S).generateSetAlgebra_subset ?_
  rintro _ ⟨R,hr,h⟩
  exact cylinders_mono B Z (Finset.mem_filter.mp hr).2 h

def mix (S : Finset J) (a c : J → Z) := fun j => if j ∈ S then a j else c j

def slice (S : Finset J) (c : ℕ → J → Z) (U : Set (Raw B J Z)) :=
  {x : Raw B J Z | (x.1,x.2.1,mix S x.2.2 (c x.1)) ∈ U}

theorem slice_uses (h : Uses R U) (S : Finset J) (c : ℕ → J → Z) :
    Uses (R ∩ S) (slice S c U) := by
  intro n b a a' he
  apply h
  intro j hj
  by_cases ht : j ∈ S
  · simp [mix,ht,he j (Finset.mem_inter.mpr ⟨hj,ht⟩)]
  simp [mix,ht]

theorem sliced_tests (he : Early D) (hl : Last D S) {E : Set (Ultrafilter (Raw B J Z))}
    (h : E ∈ tests (cylinders B Z) (D.erase S)) :
    ∃ U : Set (Raw B J Z), E = stone U ∧
      ∀ c, stone (slice S c U) ∈ tests (cylinders B Z) (lower D S) := by
  have ha := tests_algebra (cylinders B Z) (lower D S)
  unfold tests at h
  induction h with
  | base _ h =>
    obtain ⟨R,hr,U,hu,rfl⟩ := h
    have hh : R ∩ S ∈ lower D S :=
      Finset.mem_filter.mpr ⟨he.erase hl R hr _ Finset.inter_subset_left,
        Finset.inter_subset_right⟩
    exact ⟨U,rfl,fun c => self_subset_generateSetAlgebra ⟨_,hh,_,slice_uses hu S c,rfl⟩⟩
  | empty =>
    refine ⟨∅,stone_empty.symm,fun c => ?_⟩
    change stone (∅ : Set (Raw B J Z)) ∈ _
    rw [stone_empty]
    exact ha.empty_mem
  | compl _ _ ih =>
    obtain ⟨U,rfl,hU⟩ := ih
    refine ⟨Uᶜ,(stone_compl _).symm,fun c => ?_⟩
    change stone ((slice S c U)ᶜ) ∈ _
    rw [stone_compl]
    exact ha.compl_mem (hU c)
  | union _ _ _ _ ih ik =>
    obtain ⟨U,rfl,hU⟩ := ih
    obtain ⟨V,rfl,hV⟩ := ik
    refine ⟨U ∪ V,(stone_union _ _).symm,fun c => ?_⟩
    change stone (slice S c U ∪ slice S c V) ∈ _
    rw [stone_union]
    exact ha.union_mem (hU c) (hV c)

end Pythagorean.Removal

