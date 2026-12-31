import Pythagorean.ScalarWitness

/-!
# Expressions in finitely many entries of a sampled field

Carry out the field operations on functions, with inverse at zero
defined as zero. Evaluation at any sample respects all operations.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

abbrev Values (P : Ultrafilter α) (K : Type) := Germ (P : Filter α) K

variable {X Y K : Type} [Field K]

abbrev sampleMap (P : Ultrafilter X) : (X → K) →+* Values P K :=
  Germ.coeRingHom _

def Generated (P : Ultrafilter X) (S : Set (X → K)) : Subfield (Values P K) :=
  Subfield.closure (sampleMap P '' S)

def Formula (S : Set (X → K)) (f : X → K) :=
  ∃ T : Set (X → K), T.Finite ∧ T ⊆ S ∧
    ∀ {Y : Type} (Q : Ultrafilter Y) (π : Y → X) (H : Subfield (Values Q K)),
      (∀ t ∈ T, sampleMap Q (t ∘ π) ∈ H) → sampleMap Q (f ∘ π) ∈ H

variable {P : Ultrafilter X} {S : Set (X → K)} {z : Values P K}

theorem formula_of_mem (h : z ∈ Generated P S) :
    ∃ f : X → K, sampleMap P f = z ∧ Formula S f := by
  refine Subfield.closure_induction (s := sampleMap P '' S)
    (p := fun z _ => ∃ f : X → K, sampleMap P f = z ∧ Formula S f) ?_ ?_ ?_ ?_ ?_ ?_ h
  · rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,rfl,{f},finite_singleton _,singleton_subset_iff.mpr hf,
      fun _ _ _ ht => ht f (mem_singleton _)⟩
  · exact ⟨1,rfl,∅,finite_empty,empty_subset _,fun _ _ H _ => H.one_mem⟩
  · rintro _ _ _ _ ⟨f,rfl,A,hA,ha,hf⟩ ⟨g,rfl,B,hB,hb,hg⟩
    refine ⟨f+g,rfl,A ∪ B,hA.union hB,union_subset ha hb,?_⟩
    intro Y Q π H ht
    exact H.add_mem (hf Q π H fun t h => ht t (.inl h)) (hg Q π H fun t h => ht t (.inr h))
  · rintro _ _ ⟨f,rfl,A,hA,ha,hf⟩
    exact ⟨-f,rfl,A,hA,ha,fun Q π H ht => H.neg_mem (hf Q π H ht)⟩
  · rintro _ _ ⟨f,rfl,A,hA,ha,hf⟩
    exact ⟨f⁻¹,rfl,A,hA,ha,fun Q π H ht => H.inv_mem (hf Q π H ht)⟩
  rintro _ _ _ _ ⟨f,rfl,A,hA,ha,hf⟩ ⟨g,rfl,B,hB,hb,hg⟩
  refine ⟨f*g,rfl,A ∪ B,hA.union hB,union_subset ha hb,?_⟩
  intro Y Q π H ht
  exact H.mul_mem (hf Q π H fun t h => ht t (.inl h)) (hg Q π H fun t h => ht t (.inr h))

theorem realize_formula {f : X → K} (h : Formula S f)
    (Q : Ultrafilter Y) (π : Y → X) (H : Subfield (Values Q K))
    (hH : ∀ g ∈ S, sampleMap Q (g ∘ π) ∈ H) : sampleMap Q (f ∘ π) ∈ H := by
  obtain ⟨_,_,ht,hh⟩ := h
  exact hh Q π H fun g hg => hH g (ht hg)

end Pythagorean.Faces

