import Pythagorean.ExtendIndependence

/-!
# Projections linear over a compositum
-/

noncomputable section

namespace Pythagorean.Faces

open Module

variable {k E : Type} [Field k] [Field E] [Algebra k E]
    {A H : IntermediateField k E} {L : Subfield E}

theorem relative_disjoint (hd : A.LinearDisjoint H) (hk : ∀ a : k, algebraMap k E a ∈ L)
    (hl : L ≤ A.toSubfield) :
    (Subfield.extendScalars hl).LinearDisjoint (IntermediateField.adjoin L (H : Set E)) := by
  let M := Subfield.extendScalars hl
  let b := Module.Free.chooseBasis L M
  apply IntermediateField.LinearDisjoint.of_basis_left b
  have hb : LinearIndependent L (M.val ∘ b) :=
    b.linearIndependent.map' M.val.toLinearMap (LinearMap.ker_eq_bot.mpr M.val.injective)
  exact independent_after_adjoining hd hk hl (fun j => (b j).property) hb

theorem relative_projection (hd : A.LinearDisjoint H)
    (hk : ∀ a : k, algebraMap k E a ∈ L) (hl : L ≤ A.toSubfield)
    {x : E} (hx : x ≠ 0) :
    ∃ φ : E →+ E, φ x ≠ 0 ∧
      (∀ a ∈ hull L (H : Set E), ∀ t, φ (a*t) = a*φ t) ∧ ∀ y ∈ A, φ y ∈ L :=
  projection (relative_disjoint hd hk hl).symm (fun a => a.property) hx

end Pythagorean.Faces

