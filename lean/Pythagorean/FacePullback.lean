import Pythagorean.FaceField

/-!
# Subfields of germs represented by functions of a coordinate map
-/

noncomputable section

namespace Pythagorean.Faces

open Filter Set

variable {I K X Y : Type} [Field K] {P : Ultrafilter (Sample I)}

def fromCoordinate (P : Ultrafilter (Sample I)) (K : Type) [Field K]
    (π : Sample I → X) : Subfield (Fiber P K) where
  carrier := {z | ∃ f : X → K, read P (f ∘ π) = z}
  zero_mem' := ⟨fun _ => 0,rfl⟩
  one_mem' := ⟨fun _ => 1,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f*g,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,rfl⟩
    exact ⟨-f,rfl⟩
  inv_mem' := by
    rintro _ ⟨f,rfl⟩
    exact ⟨f⁻¹,rfl⟩

theorem fromCoordinate_mem {π : Sample I → X} (f : X → K) :
    read P (f ∘ π) ∈ fromCoordinate P K π := ⟨f,rfl⟩

theorem pullback_mono (π : Sample I → X) (φ : X → Y) :
    fromCoordinate P K (φ ∘ π) ≤ fromCoordinate P K π := by
  rintro _ ⟨f,rfl⟩
  exact ⟨f ∘ φ,rfl⟩

theorem read_surjective (P : Ultrafilter (Sample I)) :
    Function.Surjective (read P : (Sample I → K) →+* Fiber P K) := by
  intro x
  refine Germ.inductionOn x (fun f => ?_)
  exact ⟨f,rfl⟩

theorem face_le [Subsingleton I] (P : Ultrafilter (Sample I)) (K : Type) [Field K] :
    fieldOfFaces P K ≤ fromCoordinate P K Prod.fst := by
  apply Subfield.closure_le.mpr
  rintro _ ⟨j,f,hf,rfl⟩
  refine ⟨fun n => f (n,0),read_eq.mpr (Eventually.of_forall ?_)⟩
  rintro ⟨n,x⟩
  exact hf n 0 x (fun i hi => (hi (Subsingleton.elim i j)).elim)

end Pythagorean.Faces

