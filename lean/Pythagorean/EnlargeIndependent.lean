import Pythagorean.MixedFields
import Pythagorean.SeparableDescent

/-!
# Stability of minimal polynomials on enlarging the first field

An independent extension of an algebraically closed first field remains
linearly disjoint from the algebraic closure of the old compositum.
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {k E I : Type} [Field k] [Field E] [Algebra k E]
    {B H : IntermediateField k E} {A : Subfield E}

theorem independent_over_hull (hd : B.LinearDisjoint H)
    (hk : ∀ a : k, algebraMap k E a ∈ A) (ha : A ≤ B.toSubfield)
    {x : I → E} (hx : ∀ i, x i ∈ B) (hi : AlgebraicIndependent A x) :
    AlgebraicIndependent (hull A (H : Set E)) x := by
  let L := hull A (H : Set E)
  refine algebraicIndependent_of_finite_type' (algebraMap L E).injective ?_
  intro t _ _ i hit h
  have he : IsAlgebraic (hull L (x '' t)) (x i) :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr h
  have hh : hull L (x '' t) = hull (hull A (x '' t)) (H : Set E) := by
    rw [show L = hull A (H : Set E) from rfl,hull_comp,hull_comp,union_comm]
  rw [hh] at he
  obtain ⟨f,hf,he⟩ := he
  have hb : Bounded (hull (hull A (x '' t)) (H : Set E)) (x i) f.natDegree :=
    ⟨f,hf,le_rfl,he⟩
  have hl : hull A (x '' t) ≤ B.toSubfield := by
    apply hull_le ha
    rintro _ ⟨j,_,rfl⟩
    exact hx j
  apply hi.transcendental_adjoin hit
  exact IntermediateField.isAlgebraic_adjoin_iff.mp
    (degree_descent hd (fun a => base_le_hull (hk a)) hl (hx i) hb).algebraic

theorem enlarge_disjoint [IsAlgClosed A] (hd : B.LinearDisjoint H)
    (hk : ∀ a : k, algebraMap k E a ∈ A) (ha : A ≤ B.toSubfield) :
    (Subfield.extendScalars ha).LinearDisjoint
      (Subfield.extendScalars (show A ≤ constants (hull A (H : Set E)) from
        base_le_hull.trans le_constants)) := by
  apply Directions.disjoint
  intro n x hx hi
  exact (independent_over_hull hd hk ha hx hi).algebraicClosure

set_option maxHeartbeats 1200000 in
theorem stable_coeffs [IsAlgClosed A] (hd : B.LinearDisjoint H)
    (hk : ∀ a : k, algebraMap k E a ∈ A) (ha : A ≤ B.toSubfield)
    {x : E} (hx : x ∈ constants (hull A (H : Set E))) :
    minCoeffs (hull B.toSubfield (H : Set E)) x = minCoeffs (hull A (H : Set E)) x := by
  let L := hull A (H : Set E)
  have he : hull B.toSubfield (H : Set E) = hull L (B : Set E) :=
    le_antisymm
      (hull_le (fun _ h => subset_hull h) fun _ h => base_le_hull (subset_hull h))
      (hull_le (hull_mono ha Subset.rfl) fun _ h => base_le_hull h)
  rw [he]
  have hi : IsIntegral (hull L (B : Set E)) x :=
    (algebraic_mono base_le_hull (mem_constants.mp hx)).isIntegral
  have hq : A ≤ constants L := base_le_hull.trans le_constants
  have hr : (Subfield.extendScalars hq).LinearDisjoint (Subfield.extendScalars ha) :=
    (enlarge_disjoint hd hk ha).symm
  have hc : L ≤ (Subfield.extendScalars hq).toSubfield := le_constants
  have hs := minpoly_descent (k := ↥A) (L := L) (A := Subfield.extendScalars hq)
    (H := Subfield.extendScalars ha) hr (fun a : A => base_le_hull a.property) hc hx hi
  exact minCoeffs_stable base_le_hull hs

end Pythagorean.Faces

