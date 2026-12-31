import Pythagorean.SeparableJoin
import Pythagorean.PowerDelay

/-!
# Algebraic closures attached to sets in the ambient field
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E : Type} [Field E] {k A B P Q : Subfield E} {S T : Set E} {x : E}

def closureOver (k : Subfield E) (S : Set E) : IntermediateField k E :=
  Subfield.extendScalars
    (show k ≤ constants (hull k S) from base_le_hull.trans le_constants)

theorem closureOver_mem : x ∈ closureOver k S ↔ x ∈ acl k S := mem_aclField

theorem closureOver_ac [IsAlgClosed E] (k : Subfield E) (S : Set E) :
    IsAlgClosed (closureOver k S) := constants_closed _

theorem closure_disjoint [IsAlgClosed k] (hs : S.Finite) (ht : T.Finite)
    (hr : (geom k).eRk S + (geom k).eRk T ≤ (geom k).eRk (S ∪ T)) :
    (closureOver k S).LinearDisjoint (closureOver k T) := by
  apply Directions.disjoint
  intro n x hx hi
  exact move_independence (H := (closureOver k T).toSubfield) hs ht hr le_rfl
    (fun _ h => closureOver_mem.mp h) (fun i => closureOver_mem.mp (hx i)) hi

theorem closure_le (h : S ⊆ acl k T) : closureOver k S ≤ closureOver k T :=
  fun _ hx => closureOver_mem.mpr (acl_trans h (closureOver_mem.mp hx))

theorem closure_mono (h : S ⊆ T) : closureOver k S ≤ closureOver k T :=
  closure_le (h.trans subset_acl)

theorem base_closure (k : Subfield E) (S : Set E) : k ≤ (closureOver k S).toSubfield :=
  base_le_hull.trans le_constants

theorem closure_subset : S ⊆ closureOver k S :=
  fun _ h => closureOver_mem.mpr (subset_acl h)

theorem abs_closed (k : Subfield E) (S : Set E) :
    constants (closureOver k S).toSubfield = (closureOver k S).toSubfield :=
  constants_idem _

theorem rel_closed (k : Subfield E) (S : Set E) :
    sep (closureOver k S).toSubfield = (closureOver k S).toSubfield :=
  sep_constants _

variable {p : ℕ} [Fact p.Prime] [CharP E p]

theorem algebraic_of_power (h : ∃ n : ℕ, x^(p^n) ∈ A) : IsAlgebraic A x := by
  obtain ⟨n,hn⟩ := h
  have hd : (minpoly A x).natSepDegree = 1 :=
    (minpoly.natSepDegree_eq_one_iff_pow_mem p).mpr ⟨n,⟨_,hn⟩,rfl⟩
  by_contra hh
  have hni : ¬ IsIntegral A x := fun h => hh h.isAlgebraic
  simp only [minpoly.eq_zero hni,Polynomial.natSepDegree_zero,zero_ne_one] at hd

theorem Pure.constants_le (h : Pure p P S) : S ⊆ constants P :=
  fun _ hx => mem_constants.mpr (algebraic_of_power (h _ hx))

theorem pure_sc (hp : Pure p P (closureOver k S)) (hq : Pure p Q (closureOver k T))
    (hk : k ≤ P) : Pure p (sc P Q) (closureOver k (S ∪ T)) := by
  have hb : constants P ≤ constants (hull P (Q : Set E)) := constants_mono base_le_hull
  have hc : constants Q ≤ constants (hull P (Q : Set E)) :=
    constants_mono fun _ h => subset_hull h
  have hh : (closureOver k (S ∪ T)).toSubfield ≤ constants (hull P (Q : Set E)) :=
    constant_trans (hull_le (hk.trans (base_le_hull.trans le_constants))
      (union_subset (fun _ h => hb (hp.constants_le (closure_subset h)))
        fun _ h => hc (hq.constants_le (closure_subset h))))
  exact fun _ h => constants_pure p _ _ (hh h)

end Pythagorean.Faces

