import Pythagorean.MixedFields

/-!
# Separable closures of composita
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E : Type} [Field E] {A B C : Subfield E}

def sc (A B : Subfield E) := sep (hull A (B : Set E))

theorem sc_closed (A B : Subfield E) : sep (sc A B) = sc A B := sep_sep _

theorem sc_left : A ≤ sc A B := base_le_hull.trans (le_sep _)

theorem sc_right : B ≤ sc A B := fun _ h => le_sep _ (subset_hull h)

theorem sc_le (h : sep C = C) (ha : A ≤ C) (hb : B ≤ C) : sc A B ≤ C :=
  (sep_mono (hull_le ha (fun _ h => hb h))).trans_eq h

theorem sc_mono {D : Subfield E} (ha : A ≤ C) (hb : B ≤ D) : sc A B ≤ sc C D :=
  sc_le (sc_closed _ _) (ha.trans sc_left) (hb.trans sc_right)

theorem sc_idem (h : sep A = A) : sc A A = A :=
  le_antisymm (sc_le h le_rfl le_rfl) sc_left

theorem sc_comm (A B : Subfield E) : sc A B = sc B A := by
  unfold sc
  rw [hull_comm]

theorem sc_assoc (A B C : Subfield E) : sc (sc A B) C = sc A (sc B C) :=
  le_antisymm
    (sc_le (sc_closed _ _) (sc_le (sc_closed _ _) sc_left (sc_left.trans sc_right))
      (sc_right.trans sc_right))
    (sc_le (sc_closed _ _) (sc_left.trans sc_left)
      (sc_le (sc_closed _ _) (sc_right.trans sc_left) sc_right))

theorem constant_trans (h : A ≤ constants B) : constants A ≤ constants B := by
  have he : hull B (∅ : Set E) = B :=
    le_antisymm (hull_le le_rfl (empty_subset _)) base_le_hull
  intro x hx
  have ht : x ∈ acl B ∅ := acl_of_algebraic_entries (mem_constants.mp hx)
    fun _ hy => in_acl_of_algebraic (mem_constants.mp (h hy))
  apply mem_constants.mpr
  exact algebraic_mono he.le (mem_acl.mp ht)

theorem constants_idem (A : Subfield E) : constants (constants A) = constants A :=
  le_antisymm (constant_trans le_rfl) le_constants

theorem sep_constants (A : Subfield E) : sep (constants A) = constants A :=
  le_antisymm ((sep_le_constants _).trans_eq (constants_idem A)) (le_sep _)

theorem constants_mono (h : A ≤ B) : constants A ≤ constants B :=
  constant_trans (h.trans le_constants)

theorem constants_sep (A : Subfield E) : constants (sep A) = constants A :=
  le_antisymm (constant_trans (sep_le_constants _)) (constants_mono (le_sep _))

end Pythagorean.Faces

