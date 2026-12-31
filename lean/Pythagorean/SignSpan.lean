import Pythagorean.RankReversal

/-!
# Removing the auxiliary direction in the sign argument

Submodularity alone suffices once all objects are evaluated in
one common sampled field.
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {K : Type} [Field K] {B : Subfield K} {r : ℕ}
  {A Y Z V W : Set K}

theorem acl_inter (ha : A.Finite) (hr : (geom B).eRk A = r)
    (hy : (geom B).eRk Y ≤ r) (hz : (geom B).eRk Z ≤ r)
    (hh : (r : ℕ∞) + r + r ≤ (geom B).eRk (A ∪ Y ∪ Z)) :
    acl B (A ∪ Y) ∩ acl B (A ∪ Z) ⊆ acl B A := by
  let D := acl B (A ∪ Y) ∩ acl B (A ∪ Z)
  have hs : A ⊆ D := subset_inter (subset_union_left.trans subset_acl)
    (subset_union_left.trans subset_acl)
  refine reverse_span ha (hs.trans subset_acl) ?_
  have ht := (geom B).eRk_inter_add_eRk_union_le (acl B (A ∪ Y)) (acl B (A ∪ Z))
  unfold acl at ht
  rw [Matroid.eRk_union_closure_left_eq,Matroid.eRk_union_closure_right_eq,
    Matroid.eRk_closure_eq,Matroid.eRk_closure_eq] at ht
  have he : (A ∪ Y) ∪ (A ∪ Z) = A ∪ Y ∪ Z := by grind
  rw [he] at ht
  rw [hr]
  apply (ENat.add_le_add_iff_right (k := (r:ℕ∞) + r + r) (by simp)).mp
  refine (add_le_add le_rfl hh).trans (ht.trans ?_)
  exact (add_le_add (((geom B).eRk_union_le_eRk_add_eRk A Y).trans (add_le_add hr.le hy))
    (((geom B).eRk_union_le_eRk_add_eRk A Z).trans (add_le_add hr.le hz))).trans_eq (by ac_rfl)

theorem sign_span (hy : Y.Finite) (hw : W.Finite)
    (hv : (geom B).eRk V ≤ r) (hs : (geom B).eRk W ≤ r)
    (hr : (r : ℕ∞) + r ≤ (geom B).eRk (Y ∪ W))
    (ha : W ⊆ acl B (A ∪ Y)) (hb : Y ⊆ acl B (V ∪ W)) :
    V ⊆ acl B (A ∪ Y) := by
  have hx : Y ∪ W ⊆ acl B (V ∪ W) :=
    union_subset hb (subset_union_right.trans subset_acl)
  have he := reverse_span (hy.union hw) hx
    (((geom B).eRk_union_le_eRk_add_eRk V W).trans ((add_le_add hv hs).trans hr))
  exact subset_union_left.trans (he.trans (acl_trans
    (union_subset (subset_union_right.trans subset_acl) ha)))

theorem recover_sign (ha : A.Finite) (hr : (geom B).eRk A = r)
    (hy : (geom B).eRk Y ≤ r) (hz : (geom B).eRk Z ≤ r)
    (hh : (r : ℕ∞) + r + r ≤ (geom B).eRk (A ∪ Y ∪ Z))
    (h₁ : V ⊆ acl B (A ∪ Y)) (h₂ : V ⊆ acl B (A ∪ Z)) :
    V ⊆ acl B A :=
  (subset_inter h₁ h₂).trans (acl_inter ha hr hy hz hh)

end Pythagorean.Faces

