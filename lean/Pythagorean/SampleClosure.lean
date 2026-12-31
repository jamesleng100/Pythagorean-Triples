import Pythagorean.FaceMatroid
import Pythagorean.AlgebraicTransfer

/-!
# Algebraic closure and witnesses under substitutions
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {X Y K : Type} [Field K] {P : Ultrafilter X} {Q : Ultrafilter Y}
  {S T : Set (X → K)} {E : Set X} {f : X → K}

theorem mem_generated (P : Ultrafilter X) (h : f ∈ S) : sampleMap P f ∈ Generated P S :=
  Subfield.subset_closure (mem_image_of_mem _ h)

theorem generated_le {H : Subfield (Values P K)}
    (h : ∀ t ∈ S, sampleMap P t ∈ H) : Generated P S ≤ H :=
  Subfield.closure_le.mpr (by rintro _ ⟨t,ht,rfl⟩; exact h t ht)

theorem hull_generated (P : Ultrafilter X) (S T : Set (X → K)) :
    hull (Generated P S) (sampleMap P '' T) = Generated P (S ∪ T) := by
  apply le_antisymm
  · apply hull_le
    · exact generated_le fun _ ht => mem_generated P (.inl ht)
    rintro _ ⟨t,ht,rfl⟩
    exact mem_generated P (.inr ht)
  apply generated_le
  rintro t (ht|ht)
  · exact base_le_hull (mem_generated P ht)
  exact subset_hull (mem_image_of_mem _ ht)

theorem determination_of_acl (h : sampleMap P f ∈ acl (Generated P S) (sampleMap P '' T)) :
    ∃ A ∈ P, ∃ U : Set (X → K), U.Finite ∧ U ⊆ S ∪ T ∧ Determination A U f := by
  rw [mem_acl,hull_generated] at h
  exact finite_determination h

theorem Determination.eval_acl (h : Determination E S f)
    (Q : Ultrafilter Y) (π : Y → X) (hE : ∀ᶠ y in (Q : Filter Y), π y ∈ E)
    (B : Subfield (Values Q K)) (T : Set (Values Q K))
    (hH : ∀ g ∈ S, sampleMap Q (g ∘ π) ∈ acl B T) :
    sampleMap Q (f ∘ π) ∈ acl B T := by
  exact acl_of_algebraic_entries (h Q π hE (aclField B T)
    (fun g hg => mem_aclField.mpr (hH g hg))) fun _ hu => mem_aclField.mp hu

theorem Determination.pull (h : Determination E S f) (π : Y → X)
    {A : Set Y} (hh : MapsTo π A E) :
    Determination A ((fun t => t ∘ π) '' S) (f ∘ π) := by
  intro Z R ρ ha H hH
  exact h R (π ∘ ρ) (ha.mono fun _ h' => hh h') H fun g hg => hH _ ⟨g,hg,rfl⟩

end Pythagorean.Faces

