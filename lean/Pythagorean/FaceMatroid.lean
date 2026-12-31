import Pythagorean.ScalarWitness

/-!
# The algebraic matroid over a subfield

Work over an arbitrary subfield of one ambient field. This avoids
moving the elements in and out of different towers of extensions.
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {K : Type} [Field K] {B H : Subfield K} {S T : Set K} {x : K}

def hull (B : Subfield K) (S : Set K) := (IntermediateField.adjoin B S).toSubfield

theorem base_le_hull : B ≤ hull B S :=
  fun x hx => (IntermediateField.adjoin B S).algebraMap_mem ⟨x,hx⟩

theorem subset_hull : S ⊆ hull B S := IntermediateField.subset_adjoin _ _

theorem hull_le (h : B ≤ H) (hs : S ⊆ H) : hull B S ≤ H :=
  IntermediateField.adjoin_le_subfield B S (by rintro _ ⟨a,rfl⟩; exact h a.property) hs

theorem algebraic_mono (h : B ≤ H) (hx : IsAlgebraic B x) : IsAlgebraic H x := by
  obtain ⟨n,i,c,hi,hc,ht,he⟩ := (algebraic_iff_witness B x).mp hx
  exact (algebraic_iff_witness H x).mpr ⟨n,i,c,hi,hc,fun j => h (ht j),he⟩

def geom (B : Subfield K) : Matroid K := AlgebraicIndependent.matroid B K

theorem ground (B : Subfield K) : (geom B).E = univ := rfl

def acl (B : Subfield K) (S : Set K) := (geom B).closure S

theorem mem_acl : x ∈ acl B S ↔ IsAlgebraic (hull B S) x := by
  rw [acl,geom,AlgebraicIndependent.matroid_closure_eq]
  change IsAlgebraic (Algebra.adjoin B S) x ↔ IsAlgebraic (IntermediateField.adjoin B S) x
  exact IntermediateField.isAlgebraic_adjoin_iff.symm

theorem subset_acl : S ⊆ acl B S :=
  (geom B).subset_closure _ (subset_univ _)

theorem acl_mono (h : T ⊆ S) : acl B T ⊆ acl B S :=
  (geom B).closure_mono h

theorem acl_trans (h : T ⊆ acl B S) : acl B T ⊆ acl B S :=
  Matroid.closure_subset_closure_of_subset_closure h

theorem in_acl_of_algebraic (h : IsAlgebraic B x) : x ∈ acl B S :=
  mem_acl.mpr (algebraic_mono base_le_hull h)

theorem mem_acl_base (h : x ∈ B) : x ∈ acl B S :=
  in_acl_of_algebraic (isAlgebraic_algebraMap (A := K) (⟨x,h⟩ : B))

def aclField (B : Subfield K) (S : Set K) :=
  (algebraicClosure (hull B S) K).toSubfield

theorem mem_aclField : x ∈ aclField B S ↔ x ∈ acl B S :=
  mem_algebraicClosure_iff.trans mem_acl.symm

theorem acl_of_algebraic_entries (h : IsAlgebraic H x) (hh : (H : Set K) ⊆ acl B S) :
    x ∈ acl B S := by
  have hx : x ∈ acl B H := mem_acl.mpr (algebraic_mono (fun _ hh => subset_hull hh) h)
  exact acl_trans hh hx

end Pythagorean.Faces

