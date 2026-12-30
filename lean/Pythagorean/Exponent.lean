import Mathlib

/-!
# Finite subgroups in a group of bounded exponent
-/

namespace Pythagorean.Recovery

open Set

variable {H : Type} [CommGroup H]

def BoundedExponent (H : Type) [Group H] : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x : H, x^n = 1

theorem BoundedExponent.finite (h : BoundedExponent H) (s : Finset H) :
    Finite (Subgroup.closure (s : Set H)) := by
  obtain ⟨n,hn,he⟩ := h
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext (he x.val)⟩

end Pythagorean.Recovery
