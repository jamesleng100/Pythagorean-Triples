import Pythagorean.SeparableHull
import Pythagorean.DegreeDescent
import Pythagorean.DegreeFrobenius

/-!
# Adding an independent auxiliary field preserves minimal polynomials
-/

noncomputable section

namespace Pythagorean.Faces

open Polynomial Set

variable {k E : Type} [Field k] [Field E] [Algebra k E]
  {A H : IntermediateField k E} {L : Subfield E} {x : E}

theorem minpoly_descent (hd : A.LinearDisjoint H) (hk : ∀ a : k, algebraMap k E a ∈ L)
    (hl : L ≤ A.toSubfield) (hx : x ∈ A)
    (hi : IsIntegral (hull L (H : Set E)) x) :
    (minpoly L x).map (Subfield.inclusion (base_le_hull (S := (H : Set E)))) =
      minpoly (hull L (H : Set E)) x := by
  let B := hull L (H : Set E)
  have hb : Bounded B x (minpoly B x).natDegree :=
    ⟨_,minpoly.ne_zero hi,le_rfl,minpoly.aeval B x⟩
  have hh := degree_descent hd hk hl hx hb
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
    ((minpoly.monic hh.algebraic.isIntegral).map _) (minpoly_dvd_large base_le_hull x) ?_
  exact natDegree_map_le.trans hh.minimal

theorem sep_descent (hd : A.LinearDisjoint H) (hk : ∀ a : k, algebraMap k E a ∈ L)
    (hl : L ≤ A.toSubfield) (hx : x ∈ A) (hs : x ∈ sep (hull L (H : Set E))) :
    x ∈ sep L := by
  have hu := mem_sep.mp hs
  have ht := minpoly_descent hd hk hl hx hu.isIntegral
  apply mem_sep.mpr
  apply (separable_map (Subfield.inclusion (base_le_hull (B := L) (S := (H : Set E))))).mp
  rw [ht]
  exact hu

end Pythagorean.Faces

