import Mathlib

/-!
# Algebra of a rectangle of four contractions

Two independent copies over the centre will give the commutation
identity. Two copies over the two opposite parameters will give
the link between products in the different directions.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {A B E H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def rel (F L : B →L[ℂ] A) := F ∘L (L†)

@[simp] theorem rel_apply (F L : B →L[ℂ] A) (v : A) : rel F L v = F ((L†) v) := rfl

@[simp] theorem rel_adjoint (F L : B →L[ℂ] A) : (rel F L)† = rel L F := by
  rw [rel,adjoint_comp,adjoint_adjoint]; rfl

structure Tile (F : B →L[ℂ] A) (G : H →L[ℂ] E) (K : E →L[ℂ] A) (N : H →L[ℂ] B) :
    Prop where
  main : ∀ v, F (N v) = K (G v)
  dual : ∀ v, (F†) (K v) = N ((G†) v)

namespace Tile

variable {F L : B →L[ℂ] A} {G R : H →L[ℂ] E} {K C : E →L[ℂ] A} {N D : H →L[ℂ] B}

theorem back (t : Tile F G K N) (v : B) : (K†) (F v) = G ((N†) v) := by
  have he : (F†) ∘L K = N ∘L (G†) := ContinuousLinearMap.ext t.dual
  have h := congrArg (fun z => z†) he
  simp only [adjoint_comp,adjoint_adjoint] at h
  exact DFunLike.congr_fun h v

theorem opposite (t : Tile F G K N) (v : A) : (N†) ((F†) v) = (G†) ((K†) v) := by
  have he : F ∘L N = K ∘L G := ContinuousLinearMap.ext t.main
  have h := congrArg (fun z => z†) he
  simp only [adjoint_comp] at h
  exact DFunLike.congr_fun h v

theorem transpose (t : Tile F G K N) : Tile K N F G :=
  ⟨fun v => (t.main v).symm,t.back⟩

theorem reverse (t : Tile F G K N) : Tile (F†) (G†) N K := by
  refine ⟨t.dual,?_⟩
  simp only [adjoint_adjoint]
  exact t.main

theorem flip (t : Tile F G K N) : Tile G F (K†) (N†) := t.transpose.reverse.transpose

theorem square (t : Tile F G K N) (v : E) : rel F F (K v) = K (rel G G v) := by
  rw [rel_apply,rel_apply,t.dual,t.main]

theorem transport (t : Tile F G K N) (t' : Tile L R K N) (v : E) :
    rel F L (K v) = K (rel G R v) := by
  rw [rel_apply,rel_apply,t'.dual,t.main]

theorem transport_back (t : Tile F G K N) (t' : Tile L R K N) (v : A) :
    rel G R ((K†) v) = (K†) (rel F L v) := t.flip.transport t'.flip v

theorem commute (t : Tile F G K N) (t' : Tile L R K N)
    (u : Tile F G C D) (u' : Tile L R C D) :
    Commute (rel F L) (rel K C) := by
  apply ContinuousLinearMap.ext
  intro v
  change rel F L (K ((C†) v)) = K ((C†) (rel F L v))
  rw [t.transport t',u.transport_back u']

theorem link (t : Tile F G K N) (t' : Tile L G C N) :
    rel F L * rel C C = rel F F * rel K C := by
  apply ContinuousLinearMap.ext
  intro v
  change F ((L†) (C ((C†) v))) = F ((F†) (K ((C†) v)))
  rw [t'.dual,t.dual]

end Tile
end Pythagorean.Cross

