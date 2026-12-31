import Pythagorean.AlgebraicTransfer
import Pythagorean.SignedDiffuse

/-!
# A counterexample consists of finitely many face functions on one dense event
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter PrimeScale

variable {I K X : Type} [Field K] [Fintype I] {η : D →* Kˣ}

structure Presentation (I K : Type) [Fintype I] [Field K] (η : D →* Kˣ) where
  C : ℕ
  E : Set (Sample I)
  large : ¬ Thin C E
  S : Set (Sample I → K)
  finite : S.Finite
  faces : ∀ f ∈ S, ∃ i, Omits i f
  law : Determination E S (sumValue η)

omit [Fintype I] in
theorem generated_faces (P : Ultrafilter (Sample I)) :
    fieldOfFaces P K = Generated P {f : Sample I → K | ∃ i, Omits i f} := by
  apply congrArg Subfield.closure
  ext z
  constructor
  · rintro ⟨j,f,hf,rfl⟩
    exact ⟨f,⟨j,hf⟩,rfl⟩
  rintro ⟨f,⟨j,hf⟩,rfl⟩
  exact ⟨j,f,hf,rfl⟩

theorem has_presentation {C : ℕ} {P : Ultrafilter (Sample I)}
    (hp : (P : Filter (Sample I)) ≤ typical I C)
    (he : IsAlgebraic (fieldOfFaces P K) (read P (sumValue η))) :
    Nonempty (Presentation I K η) := by
  rw [generated_faces] at he
  obtain ⟨E,hE,T,hT,hs,ht⟩ := finite_determination (f := sumValue η) he
  refine ⟨⟨C,E,?_,T,hT,fun _ h => hs h,ht⟩⟩
  intro hn
  have hm : Eᶜ ∈ typical I C := by
    change Thin C Eᶜᶜ
    rwa [compl_compl]
  exact (Ultrafilter.compl_mem_iff_notMem.mp (hp hm)) hE

theorem Determination.restrict {E F : Set X} {S : Set (X → K)} {g : X → K}
    (h : Determination E S g) (hs : F ⊆ E) : Determination F S g :=
  fun Q π hE H hH => h Q π (hE.mono fun _ ht => hs ht) H hH

theorem Presentation.impossible_one [Unique I] (w : Presentation I K η) (hd : Diffuse η) :
    False := by
  obtain ⟨P,hp,h⟩ := generic_sample w.large
  apply one_axis hp hd
  refine w.law P id h _ ?_
  intro f hf
  obtain ⟨j,hj⟩ := w.faces f hf
  exact face_mem P hj

end Pythagorean.Faces

